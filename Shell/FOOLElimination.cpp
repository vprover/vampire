/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */
/**
 * @file FOOLElimination.cpp
 * Implements the FOOL-to-FOL translation procedure, described in "A First
 * Class Boolean Sort in First-Order Theorem Proving and TPTP" [1] by
 * Kotelnikov, Kovacs and Voronkov.
 *
 * [1] http://arxiv.org/abs/1505.01682
 */

#include "Lib/Environment.hpp"

#include "Kernel/Clause.hpp"
#include "Kernel/FormulaUnit.hpp"
#include "Kernel/HOL/HOL.hpp"
#include "Kernel/Inference.hpp"
#include "Kernel/Problem.hpp"
#include "Kernel/Signature.hpp"
#include "Kernel/SortHelper.hpp"
#include "Kernel/SubformulaIterator.hpp"
#include "Kernel/FormulaVarIterator.hpp"
#include "Kernel/InferenceStore.hpp"

#include "Shell/Options.hpp"
#include "Shell/FunctionDefinition.hpp"
#include "Shell/SymbolOccurrenceReplacement.hpp"

#include "Rectify.hpp"

#include "FOOLElimination.hpp"

using namespace std;
using namespace Lib;
using namespace Kernel;
using namespace Shell;

// Prefixes for fresh symbols
const char* FOOLElimination::ITE_PREFIX  = "iG";
const char* FOOLElimination::LET_PREFIX  = "lG";
const char* FOOLElimination::BOOL_PREFIX = "bG";
const char* FOOLElimination::MATCH_PREFIX  = "mG";

FOOLElimination::FOOLElimination() : _defs(0), _currentDefs(0), _higherOrder(0), _polymorphic(0) {}

bool FOOLElimination::needsElimination(FormulaUnit* unit)
{
  if (env.higherOrder()) {
    switch(env.options->cnfOnTheFly()){
      case Options::CNFOnTheFly::EAGER:
        break;
      case Options::CNFOnTheFly::CONJ_EAGER:
        if (unit->goalAffinity() < GoalAffinity::CONJECTURE) {
          return true;
        }
        break;
      default:
        return true;
    }
  }

  /**
   * Be careful with the difference between FOOLElimination::needsElimination
   * and Property::_hasFOOL!
   *
   * The former checks that the formula has subterms that are not syntactically
   * first-order. That only includes boolean variables, used as formulas,
   * formulas, used as terms, $let and $ite. This check is needed to decide
   * whether any of the transformations from FOOLElimination are yet to be
   * applied.
   *
   * The latter checks if there is an occurrence of any boolean term. This is
   * needed to identify if boolean theory axioms must be added to the search
   * space.
   *
   * For an example, consider the following falsum:
   * tff(1, conjecture, ![X : $o, Y : $o]: (X = Y)).
   *
   * $o will be parsed as $bool, and the equality will be parsed simply as
   * equality between $bool. No transformations from FOOLElimination are needed
   * to be applied here, however, theory axioms are needed to be added. Thus,
   * FOOLElimination::needsElimination should return false for this input,
   * whereas Property::_hasFOOL must be set to true.
   */

  SubformulaIterator sfi(unit->formula());
  while(sfi.hasNext()) {
    Formula* formula = sfi.next();
    switch (formula->connective()) {
      case LITERAL:
        if (!formula->literal()->shared()) {
          return true;
        }
        break;
      case BOOL_TERM:
        return true;
      default:
        break;
    }
  }
  return false;
}

void FOOLElimination::apply(Problem& prb)  {
  _higherOrder = prb.hasApp();
  _polymorphic = prb.hasPolymorphicSym();
  apply(prb.units());
  prb.reportFOOLEliminated();
  prb.invalidateProperty();
}

void FOOLElimination::apply(UnitList*& units) {
  UnitList::DelIterator us(units);
  while(us.hasNext()) {
    Unit* unit = us.next();
    if(unit->isClause()) {
      Clause* clause = static_cast<Clause*>(unit);
      for (unsigned i = 0; i < clause->length(); i++) {
        // we do not allow special terms in clauses so we check that all clause literals
        // are shared (special terms can not be shared)
        if(!(*clause)[i]->shared()){
          USER_ERROR("Input clauses (cnf) cannot use $ite, $let or $o terms. Error in "+clause->literalsOnlyToString());
        }
      }
      continue;
    }
    Unit* processedUnit = apply(static_cast<FormulaUnit*>(unit));
    if (processedUnit != unit) {
      us.replace(processedUnit);
    }
  }

  // Note that the "$true != $false" axiom is treated as a theory axiom and
  // added in TheoryAxiom.cpp

  units = UnitList::concat(_defs, units);
  _defs = 0;
}

FormulaUnit* FOOLElimination::apply(FormulaUnit* unit) {
  if (!needsElimination(unit)) {
    return unit;
  }

  FormulaUnit* rectifiedUnit = Rectify::rectify(unit);

  Formula* formula = rectifiedUnit->formula();

  _unit = rectifiedUnit;
  _varSorts.reset();

  SortHelper::collectVariableSorts(formula, _varSorts);

  bool isConjecture = unit->goalAffinity() >= GoalAffinity::CONJECTURE;

  // The old implementation (combinator implementation) had a check !_polymorphic
  // I've removed it here, but if we start seeing issues on polymorphic problems, that
  // is one place to check immediately
  bool proxify = env.higherOrder() &&
    env.options->cnfOnTheFly() != Options::CNFOnTheFly::EAGER &&
    env.options->cnfOnTheFly() != Options::CNFOnTheFly::OFF   &&
   (env.options->cnfOnTheFly() != Options::CNFOnTheFly::CONJ_EAGER || !isConjecture);

  // proxification fails in HOL::convert::toNameless for formulas that contain
  // non-prenex type quantifiers, so we simply override this decision for them
  if (env.higherOrder() && proxify) {
    auto qf = Formula::removeUniversalTypePrenex(formula);
    if (iterTraits(vi(new SubformulaIterator(qf))).any([](Formula* f) {
      // quantified formulas with any type variable
      // TODO remove leading forall block as in HOL::convert::toNameless
      return (f->connective() == FORALL || f->connective() == EXISTS) &&
        iterTraits(Kernel::VSList::Iterator(f->vars())).any([](auto kv) {
          return kv.second == AtomicSort::superSort();
        });
    })) {
      proxify = false;
    }
  }

  Formula* processedFormula;
  if (proxify) {
    processedFormula = convertToProxified(formula);
  } else if (env.options->holFoDefinitions() && env.getMainProblem()->isHigherOrder()) {
    // not on the proxified path: there, the equality of a definition is kept unproxified
    // (see convertToProxified), which an expanded definition would lose
    processedFormula = process(expandLambdaDefinition(formula));
  } else {
    processedFormula = process(formula);
  }
  if (formula == processedFormula) {
    return rectifiedUnit;
  }

  // add the master premise to the definitions and pass them to the inference object
  UnitList::push(rectifiedUnit,_currentDefs);
  FormulaUnit* processedUnit = new FormulaUnit(processedFormula,
      NonspecificInferenceMany(InferenceRule::FOOL_ELIMINATION, _currentDefs));
  _currentDefs = UnitList::empty();

  if (env.options->showPreprocessing()) {
    std::cout << "[PP] " << unit->toString() << endl;
    std::cout << "[PP] " << processedUnit->toString()  << endl;
  }

  return processedUnit;
}

Formula* FOOLElimination::convertToProxified(Formula* formula) {
  Formula* processedFormula;
  if (formula->connective() == LITERAL) {
    // don't proxify the equality itself, as this blocks
    // definition rewriting which really harms performance
    auto literal = formula->literal();
    auto [lhs, rhs] = literal->eqArgs();
    lhs = HOL::convert::toNameless(lhs);
    rhs = HOL::convert::toNameless(rhs);
    processedFormula = new AtomicFormula(
      Literal::createEquality(literal->polarity(), lhs, rhs, SortHelper::getEqualityArgumentSort(literal)));
  } else {
    TermList proxifiedFormula = HOL::convert::toNameless(formula);
    processedFormula = toEquality(proxifiedFormula);
  }

  if (env.options->showPreprocessing()) {
    reportProcessed(formula->toString(), processedFormula->toString());
  }

  return processedFormula;
}

Formula* FOOLElimination::process(Formula* formula) {
  switch (formula->connective()) {
    case LITERAL: {
      Literal* literal = formula->literal();

      /**
       * Processing of a literal simply propagates processing to its arguments,
       * except for a case when it is an equality and one of the arguments is a
       * formula-as-term. In that case we build an equivalence between both
       * arguments, processed as formulas.
       *
       * For example, assume a and b are formulas and X is a boolean variable.
       * Then, a = b will be translated to a' <=> b', where a' and b' are
       * processed a and b, respectively. a = X will be translated as
       * a' <=> (X = true).
       *
       * The semantics of FOOL does not distinguish between equality and equivalence
       * between boolean terms and this special case implements a more natural way of
       * expressing an equality between formulas in FOL. It is not, however, strictly
       * needed - without it the equality would be processed simply as equality
       * between FOOL boolean terms.
       */

      if (literal->isEquality() && (!env.getMainProblem()->isHigherOrder() || env.options->equalityToEquivalence())) {
        ASS_EQ(literal->arity(), 2);
        TermList lhs = *literal->nthArgument(0);
        TermList rhs = *literal->nthArgument(1);

        bool lhsIsFormula = lhs.isTerm() && lhs.term()->isBoolean();
        bool rhsIsFormula = rhs.isTerm() && rhs.term()->isBoolean();

        if (rhsIsFormula || lhsIsFormula) {
          Formula* lhsFormula = processAsFormula(lhs);
          Formula* rhsFormula = processAsFormula(rhs);

          Connective connective = literal->polarity() ? IFF : XOR;
          Formula* processedFormula = new BinaryFormula(connective, lhsFormula, rhsFormula);

          if (env.options->showPreprocessing()) {
            reportProcessed(formula->toString(), processedFormula->toString());
          }

          return processedFormula;
        }
      }

      Stack<TermList> arguments;
      Term::Iterator lit(literal);
      while (lit.hasNext()) {
        arguments.push(process(lit.next()));
      }

      Formula* processedFormula = new AtomicFormula(Literal::create(literal, arguments.begin()));

      if (env.options->showPreprocessing()) {
        reportProcessed(formula->toString(), processedFormula->toString());
      }

      return processedFormula;
    }

    case IFF:
    case XOR: {
      /**
       * Processing of a binary formula simply propagates processing to its
       * arguments, except for a case when it is an equivalence between two
       * boolean terms. In that case we build an equality between processed
       * underlying boolean terms.
       *
       * The semantics of FOOL does not distinguish between equality and
       * equivalence between boolean terms and this special case implements
       * a more natural way of expressing an equality between formulas in FOL.
       * It is not, however, strictly needed - without it the equality would be
       * processed simply as equality between FOOL boolean terms.
       */
      Formula* lhs = formula->left();
      Formula* rhs = formula->right();
      if (lhs->connective() == BOOL_TERM && rhs->connective() == BOOL_TERM) {
        TermList lhsTerm = lhs->getBooleanTerm();
        TermList rhsTerm = rhs->getBooleanTerm();

        bool polarity = formula->connective() == IFF;

        Literal* equality = Literal::createEquality(polarity, process(lhsTerm), process(rhsTerm), AtomicSort::boolSort());
        Formula* processedFormula = new AtomicFormula(equality);

        if (env.options->showPreprocessing()) {
          reportProcessed(formula->toString(), processedFormula->toString());
        }

        return processedFormula;
      }
      // deliberately no break here so that we would jump to the IMP case
    }

    case IMP:
      return new BinaryFormula(formula->connective(), process(formula->left()), process(formula->right()));

    case AND:
    case OR:
      return new JunctionFormula(formula->connective(), process(formula->args()));

    case NOT:
      return new NegatedFormula(process(formula->uarg()));

    case FORALL:
    case EXISTS:
      return new QuantifiedFormula(formula->connective(), formula->vars(), process(formula->qarg()));

    case BOOL_TERM: {
      Formula* processedFormula = processAsFormula(formula->getBooleanTerm());

      if (env.options->showPreprocessing()) {
        reportProcessed(formula->toString(), processedFormula->toString());
      }

      return processedFormula;
    }

    case TRUE:
    case FALSE:
      return formula;

    case NAME:
    case NOCONN:
      ASSERTION_VIOLATION;
  }
  ASSERTION_VIOLATION;
}

/**
 * For hol_fo_definitions: if @b formula is, under its universal prefix, a positive equality
 * between a constant c (possibly with type arguments) and a lambda, c = ^[X1,...,Xn]: t (either
 * side order), return the formula with that equality replaced by ![X1,...,Xn]: c @ X1 @ ... @ Xn = t;
 * otherwise return @b formula. If t is itself a lambda, its variables are added to the same
 * quantifier and its body takes the place of t, and so on until the body is not a lambda.
 * Equivalent under extensionality.
 * The lambdas' variables are reused for the quantifier, which is safe as the unit has been rectified.
 *
 * Sledgehammer's TH0 exports eta-reduce universally quantified equations this way
 * (mult.commute: times = ^[A,B]: times @ B @ A), while the first-order exports keep them as
 * ![A,B]: times(A,B) = times(B,A). As c occurs in t, such an equation is not a definition for
 * function_definition_elimination (fde) and is the main target here. Genuine definitions of the
 * same shape (c not in t) are expanded as well. This runs before fde, which currently does not recognise
 * the expanded form c @ X1 @ ... @ Xn = t, so with hfd on, fde neither inlines nor removes them.
 * Negated conjectures, and lambda-equations nested in other connectives, are left alone.
 */
/**
 * TEMPORARY (experiment): true if function_definition_elimination is on and would take
 * @b constant = @b lambda as a definition. hol_fo_definitions then leaves the unit alone, since fde
 * does not recognise the expanded form. Checked on the nameless form of the lambda, which is what
 * fde sees later (a named lambda is not shared, and fde accepts only shared literals).
 */
bool FOOLElimination::fdeRecognises(TermList constant, TermList lambda)
{
  if (env.options->functionDefinitionElimination() == Options::FunctionDefinitionElimination::NONE) {
    return false;
  }
  TermList sort = SortHelper::getResultSort(constant.term());
  Literal* eq = Literal::createEquality(true, constant, HOL::convert::toNameless(lambda), sort);
  FunctionDefinition::Def* def = FunctionDefinition::isFunctionDefinition(eq);
  if (!def) {
    return false;
  }
  FunctionDefinition::deleteDef(def);
  return true;
}

Formula* FOOLElimination::expandLambdaDefinition(Formula* formula)
{
  if (formula->connective() == FORALL) {
    Formula* body = expandLambdaDefinition(formula->qarg());
    return body == formula->qarg() ? formula : new QuantifiedFormula(FORALL, formula->vars(), body);
  }
  if (formula->connective() != LITERAL) {
    return formula;
  }
  Literal* literal = formula->literal();
  if (!literal->isEquality() || !literal->polarity()) {
    return formula;
  }
  auto [lhs, rhs] = literal->eqArgs();
  auto isLambda = [](TermList t) { return t.isTerm() && t.term()->isSpecial() && t.term()->isLambda(); };
  auto isConstant = [](TermList t) { return t.isTerm() && !t.term()->isSpecial() && t.term()->numTermArguments() == 0; };
  if (isLambda(lhs) && isConstant(rhs)) {
    std::swap(lhs, rhs);
  }
  if (!isConstant(lhs) || !isLambda(rhs)) {
    return formula;
  }
  if (fdeRecognises(lhs, rhs)) {
    return formula;
  }

  TermList applied = lhs;
  TermList body = rhs;
  VSList* vars = VSList::empty();
  while (isLambda(body)) {
    const Term::SpecialTermData* lambda = body.term()->getSpecialData();
    TermList sort = lambda->getSort();
    for (auto [var, varSort] : iterTraits(VSList::Iterator(lambda->getLambdaVars()))) {
      ASS_EQ(sort.domain(), varSort);
      applied = HOL::create::app(sort, applied, TermList(var, false));
      sort = sort.result();
      vars = VSList::addLast(vars, std::make_pair(var, varSort));
      _varSorts.insert(var, varSort);
    }
    ASS_EQ(sort, lambda->getLambdaExpSort());
    body = lambda->getLambdaExp();
  }
  TermList bodySort = SortHelper::getResultSort(applied.term());

  Formula* res = new QuantifiedFormula(FORALL, vars,
      new AtomicFormula(Literal::createEquality(true, applied, body, bodySort)));
  if (env.options->showPreprocessing()) {
    reportProcessed(formula->toString(), res->toString());
  }
  return res;
}

FormulaList* FOOLElimination::process(FormulaList* formulas) {
  FormulaList*  res = FormulaList::empty();
  FormulaList** ipt = &res;

  while (!FormulaList::isEmpty(formulas)) {
    Formula* processed = process(formulas->head());
    *ipt = new FormulaList(processed,FormulaList::empty());
    ipt = (*ipt)->tailPtr();
    formulas = formulas->tail();
  }

  return res;

  // return FormulaList::isEmpty(formulas) ? formulas : new FormulaList(process(formulas->head()), process(formulas->tail()));
}

/**
 * Processes a list of terms.
 *
 * Takes a context argument (whose value is either TERM_CONTEXT or
 * FORMULA_CONTEXT) and rather than returning the result of processing, writes
 * it to termResult (when context is TERM_CONTEXT) or formulaResult (when
 * context is FORMULA_CONTEXT). In other words, the result of processing is
 * either a term or a formula, depending on the context.
 *
 * The meaning of the context is the following. Rather than having two versions
 * of e.g. $ite-expressions (term-level and formula-level), this implementation
 * considers only the term-level case, the formula case is encoded using the
 * formula-inside-term special case of term. That is, the formula $ite(C, A, B),
 * where A, B and C are all formulas, is stored as $formula{$ite(C, $term{A}, $term{B})}.
 * The processing of an $ite-term should be different, depending on whether or
 * not it occurs directly under $formula. In the former case, we should unpack
 * A and B from $term and introduce a fresh predicate symbol, whereas in the
 * latter case we should introduce a fresh function symbol. So, the context
 * argument tells the process function if the term is inside of a $formula.
 *
 * A similar reasoning is applied to the way $let-terms are stored.
 *
 * An alternative and slightly simpler implementation would have been to always
 * go for the TERM_CONTEXT case. That way, instead of introducing a fresh
 * predicate symbol when inside $formula, we would introduce a fresh function
 * symbol of the sort SRT_BOOL. That would result, however, in more
 * definitions with more boilerplate. In particular, instead of predicate
 * applications we would have equalities of function symbol applications to
 * FOOL_TRUE all over the place.
 */
void FOOLElimination::process(TermList ts, Context context, TermList& termResult, Formula*& formulaResult) {
#if VDEBUG
  // A term can only be processed in a formula context if it has boolean sort
  // The opposite does not hold - a boolean term can stand in a term context
  TermList sort = SortHelper::getResultSort(ts, _varSorts);
  if (context == FORMULA_CONTEXT) {
    ASS_REP(sort == AtomicSort::boolSort(), ts.toString());
  }
#endif

  if (!ts.isTerm()) {
    if (context == TERM_CONTEXT) {
      termResult = ts;
    } else {
      formulaResult = toEquality(ts);
    }
    return;
  }

  process(ts.term(), context, termResult, formulaResult);

  if (context == FORMULA_CONTEXT) {
    return;
  }
  // preprocessing of the term does not affect the sort
  //ASS_EQ(sort, SortHelper::getResultSort(termResult, _varSorts));
  //TODO assert that it is a variant
}

/**
 * A shortcut of process(TermList, context) for TERM_CONTEXT.
 */
TermList FOOLElimination::process(TermList terms) {
  TermList ts;
  Formula* dummy;
  process(terms, TERM_CONTEXT, ts, dummy);
  return ts;
}

/**
 * A shortcut of process(TermList, context) for FORMULA_CONTEXT.
 */
Formula* FOOLElimination::processAsFormula(TermList terms) {
  Formula* formula = nullptr;
  TermList dummy;
  process(terms, FORMULA_CONTEXT, dummy, formula);
  return formula;
}

/**
 * Process a given term. The actual work is done if the term is special.
 *
 * Similarly to process(TermList, context, ...) takes a context as an argument
 * and depending on its value (TERM_CONTEXT or FORMULA_CONTEXT) writes the
 * result to termResult or formulaResult, respectively.
 *
 * Returns TermList rather than Term* to cover the situation when $let-term
 * with a variable body is processed. That way, the result would be just the
 * variable, and we cannot put it inside Term*.
 *
 * Note that process() is called recursively on all the subterms of the given
 * term. That way, every definition that is put into _defs doesn't have FOOL
 * subterms and we don't have to further process it.
 */
void FOOLElimination::process(Term* term, Context context, TermList& termResult, Formula*& formulaResult) {
  // collect free variables of the term and their sorts
  // WARNING, this list is leaked in all cases. Sometimes,
  // it becomes the quantified variables of a formula,
  // and leaks with the formula. In other situations, it leaks
  // form this function.
  VList* freeVars = freeVariables(term);
  TermStack termVarSorts;
  TermStack termVars;
  TermStack typeVars;
  TermStack allVars;

  /**
   * Note that we collected free variables before processing subterms. That
   * assumes that process() preserves free variables. This assumption relies
   * on the fact that $ite and formula terms are rewritten into an fresh symbol
   * applied to free variables, and the processing of $let-terms itself doesn't
   * remove occurrences of variables. An assertion at the end of this method
   * checks that free variables of the input and the result coincide.
   */

  if (!term->isSpecial()) {
    /**
     * If term is not special, simply propagate processing to its arguments.
     */

    Stack<TermList> arguments;
    Term::Iterator ait(term);
    while (ait.hasNext()) {
      arguments.push(process(ait.next()));
    }

    TermList processedTerm;
    if(term->isSort()){
      processedTerm = TermList(AtomicSort::create(static_cast<AtomicSort*>(term), arguments.begin()));
    } else {
      processedTerm = TermList(Term::create(term, arguments.begin()));
    }

    if (context == FORMULA_CONTEXT) {
      formulaResult = toEquality(processedTerm);
    } else {
      termResult = processedTerm;
    }
  } else {
    /**
     * In order to process a special term (that is, a term that is syntactically
     * valid in FOOL but not in FOL), we will replace the whole term or some of
     * its parts with an application of a fresh function symbol and add one or
     * more definitions of this symbol to _defs.
     *
     * To prevent variables from escaping their lexical scope, we collect those
     * of them, that have free occurrences in the term and make the applications
     * of the fresh symbol take them as arguments.
     *
     * Note that we don't have to treat in a similar way occurrences of function
     * symbols, defined in $let-expressions, because the parser already made sure
     * to resolve scope issues, made them global (by renaming) and added them to
     * the signature. The only thing to be cautious about is that processing of
     * the contents of the $let-term should be done after the occurrences of the
     * defined symbol in it are replaced with the fresh one.
     */

    Term::SpecialTermData* sd = term->getSpecialData();

    switch (term->specialFunctor()) {
      case SpecialFunctor::ITE: {
        /**
         * Having a term of the form $ite(f, s, t) and the list Y1, ..., Ym,
         * X1, ..., Xn of its free type and term variables (it is the union of
         * free variables of f, s and t) we will do the following:
         *  1) Create a fresh function symbol g of arity m + n that spans over sorts
         *     of X1, ..., Xn and the return sort of the term
         *  2) Add a bi-definition:
         *    ![X1, ..., Xn]: ( f => g(Y1,...,Ym,X1, ..., Xn) = s)
         *      &
         *    ![X1, ..., Xn]: (~f => g(Y1,...,Ym,X1, ..., Xn) = t)
         *  3) Replace the term with g(Y1,...,Ym,X1, ..., Xn)
         */

        Formula* condition = process(sd->getITECondition());

        TermList thenBranch;
        Formula* thenBranchFormula {};
        process(*term->nthArgument(0), context, thenBranch, thenBranchFormula);

        TermList elseBranch;
        Formula* elseBranchFormula {};
        process(*term->nthArgument(1), context, elseBranch, elseBranchFormula);

        // the sort of the term is the sort of the then branch
        TermList resultSort = AtomicSort::defaultSort();
        if (context == TERM_CONTEXT) {
          resultSort = SortHelper::getResultSort(thenBranch, _varSorts);
          ASS_EQ(resultSort, SortHelper::getResultSort(elseBranch, _varSorts));
        }

        collectSorts(freeVars, typeVars, termVars, allVars, termVarSorts);
        SortHelper::normaliseSort(typeVars, resultSort);
        // create a fresh symbol g
        unsigned freshSymbol = introduceFreshSymbol(context, ITE_PREFIX, termVarSorts, resultSort, typeVars.size());

        // build g(Y1,...,Ym,X1, ..., Xn)
        TermList freshFunctionApplication;
        Formula* freshPredicateApplication = nullptr;
        buildApplication(freshSymbol, context, allVars, freshFunctionApplication, freshPredicateApplication);

        // build g(Y1, ..., Ym,X1, ..., Xn) == s
        Formula* thenEq = buildEq(context, freshPredicateApplication, thenBranchFormula,
                                           freshFunctionApplication, thenBranch, resultSort);

        // build (f => g(Y1, ..., Ym,X1, ..., Xn) == s)
        Formula* thenImplication = new BinaryFormula(IMP, condition, thenEq);

        // build ![X1, ..., Xn]: (f => g(Y1, ..., Ym,X1, ..., Xn) == s)
        if (VList::length(freeVars) > 0) {
          VSList::FIFO vsfifo;
          VList::Iterator vit(freeVars);
          while (vit.hasNext()) {
            unsigned v = vit.next();
            TermList s = _varSorts.get(v, AtomicSort::defaultSort());
            vsfifo.pushBack({v, s});
          }
          thenImplication = new QuantifiedFormula(FORALL, vsfifo.list(), thenImplication);
        }

        // build g(Y1, ..., Ym, X1, ..., Xn) == t
        Formula* elseEq = buildEq(context, freshPredicateApplication, elseBranchFormula,
                                           freshFunctionApplication, elseBranch, resultSort);

        // build ~f => g(Y1, ..., Ym,X1, ..., Xn) == t
        Formula* elseImplication = new BinaryFormula(IMP, new NegatedFormula(condition), elseEq);

        // build ![X1, ..., Xn]: (~f => g(Y1,...,Ym,X1, ..., Xn) == t)
        if (VList::length(freeVars) > 0) {
          VSList::FIFO vsfifo;
          VList::Iterator vit(freeVars);
          while (vit.hasNext()) {
            unsigned v = vit.next();
            TermList s = _varSorts.get(v, AtomicSort::defaultSort());
            vsfifo.pushBack({v, s});
          }
          elseImplication = new QuantifiedFormula(FORALL, vsfifo.list(), elseImplication);
        }

        // conjoin both definitions for Geoff:
        Formula* jointDef = new JunctionFormula(AND, FormulaList::cons(thenImplication, FormulaList::singleton(elseImplication)));

        // add the joint definitions
        FormulaUnit* defUnit = new FormulaUnit(jointDef,NonspecificInference0(_unit->goalAffinity(),InferenceRule::FOOL_ITE_DEFINITION));
        addDefinition(defUnit);
        InferenceStore::instance()->recordIntroducedSymbol(defUnit, context == FORMULA_CONTEXT ? env.signature->getPredicate(freshSymbol) : env.signature->getFunction(freshSymbol));

        if (context == FORMULA_CONTEXT) {
          formulaResult = freshPredicateApplication;
        } else {
          termResult = freshFunctionApplication;
        }
        break;
      }

      case SpecialFunctor::LET: {
        /**
         * Having a term of the form $let(f(B1,...Bj,Y1, ..., Yk) := s, t), where f is a
         * function or predicate symbol and the list A1,...,Am,X1, ..., Xn of free
         * variables of the binding of f (it is the set of free variables of s minus
         * A1,...Am,Y1, ..., Yk) we will do the following:
         *  1) Create a fresh function or predicate symbol g (depending on which
         *     one is f) of arity m + j + n + k that spans over sorts of
         *     X1, ..., Xn, Y1, ..., Yk
         *  2) If f is a predicate symbol, add the following definition:
         *       ![X1, ..., Xn, Y1, ..., Yk]:
         *        g(A1,...Am, B1,...Bj,X1, ..., Xn, Y1, ..., Yk) <=> s
         *     Otherwise, add
         *       ![X1, ..., Xn, Y1, ..., Yk]:
         *        g(A1,...Am, B1,...Bj,X1, ..., Xn, Y1, ..., Yk) = s
         *  3) Build a term t' by replacing all of its subterms of the form
         *     f(s1, ..., sj,t1, ..., tk) by
               g(A1, ..., Am, s1, ..., sj,X1, ..., Xn, t1, ..., tk)
         *  4) Replace the term with t'
         */

        Formula* binding = sd->getLetBinding(); // deliberately unprocessed here

        // collect variables A1,...Am,Y1, ..., Yk
        if (binding->connective() == Connective::FORALL) {
          binding = binding->qarg();
        }
        ASS_EQ(binding->connective(), Connective::LITERAL);
        auto blit = binding->literal();
        ASS(env.signature->isDefPred(blit->functor()));
        ASS(blit->termArg(0).isTerm());

        auto bindingLhs = blit->termArg(0).term();
        auto bindingRhs = blit->termArg(1);

        if (Theory::isTupleConstructor(bindingLhs)) {
          /**
           * A tuple binding $let([c1,...,cn] := s, t) is reduced to a nest of
           * ordinary, single-symbol $let-expressions, which are then processed
           * by the code below (via the recursive call at the end of this block):
           *
           *  - if s is a tuple [s1,...,sn], to
           *      $let(c1 := s1, ... $let(cn := sn, t) ... )
           *  - otherwise, to
           *      $let(g := s, $let(c1 := proj_1(g), ... $let(cn := proj_n(g), t) ... ))
           *    where g is a fresh symbol of the tuple sort, and proj_i are the
           *    projections, i.e. the destructors of the tuple term algebra.
           *
           * Turning simultaneous definitions into a nest of definitions is
           * sound here because c1,...,cn cannot occur in s: they only become
           * visible to the parser (in TPTP::endDefinition) once the whole
           * definition group has been read, so an occurrence of their name in s
           * refers to a symbol from an enclosing scope instead.
           *
           * Note that a Boolean component ci is a nullary predicate (wrapped as
           * a formula-inside-term) and the corresponding right hand side is a
           * $o-sorted term; process() turns the latter into a formula, so the
           * single-symbol machinery below needs no special case for it.
           */
          unsigned tupleArity = bindingLhs->numTermArguments();

          TermList letSort = sd->getSort();
          TermList letBody = term->termArg(0); // deliberately unprocessed here

          TermStack componentBindings; // the right hand sides for c1,...,cn
          Term* tupleName = nullptr;   // the fresh g, in the second case below

          if (bindingRhs.isTerm() && Theory::isTupleConstructor(bindingRhs.term())) {
            ASS_EQ(bindingRhs.term()->numTermArguments(), tupleArity);
            componentBindings.loadFromIterator(termArgIter(bindingRhs.term()));
          } else {
            TermList tupleSort = SortHelper::getResultSort(bindingLhs);

            // g is declared over exactly the type variables of the tuple sort
            // (typically none), so that its arguments are always variables
            TermStack tupleTypeArgs;
            for (auto var : iterTraits(VariableIterator(tupleSort))) {
              if (!tupleTypeArgs.find(var)) {
                tupleTypeArgs.push(var);
              }
            }
            TermList tupleResultSort = tupleSort;
            SortHelper::normaliseSort(tupleTypeArgs, tupleResultSort);

            unsigned tupleSymbol = env.signature->addFreshFunction(OperatorType::getConstantsType(tupleResultSort, tupleTypeArgs.size()), LET_PREFIX)->number();
            TermList tupleTerm = TermList(Term::create(tupleSymbol, tupleTypeArgs));

            // the projections take the tuple's type arguments and the tuple
            TermStack projArgs = TermStack::fromIterator(typeArgIter(bindingLhs));
            projArgs.push(tupleTerm);

            for (unsigned i = 0; i < tupleArity; i++) {
              componentBindings.push(TermList(
                  Term::create(Theory::getTupleProjectionFunctor(tupleArity, i), projArgs)));
            }

            tupleName = tupleTerm.term();
          }

          // build the nest inside out, so that c1 ends up outermost
          for (int i = tupleArity - 1; i >= 0; i--) {
            TermList component = bindingLhs->termArg(i);
            ASS(component.isTerm());
            letBody = TermList(Term::createLet(
                Formula::createDefinition(component.term(), componentBindings[i]), letBody, letSort));
          }

          // g must be bound outside of c1,...,cn, whose bindings mention it
          if (tupleName) {
            letBody = TermList(Term::createLet(
                Formula::createDefinition(tupleName, bindingRhs), letBody, letSort));
          }

          if (env.options->showPreprocessing()) {
            std::cout << "[PP] FOOL detuplify in:  " << term->toString() << endl;
            std::cout << "[PP] FOOL detuplify out: " << letBody.toString() << endl;
          }

          process(letBody, context, termResult, formulaResult);
          break;
        }

        // The let binder bindingLhs can contain free variables in potentially
        // arbitrary places if it has implicit type arguments.
        auto argumentVars = VList::empty();
        iterTraits(FormulaVarIterator(bindingLhs))
          .forEach([&](unsigned var) {
            VList::push(var, argumentVars);
          });

        // collect variables B1,...,Bj,X1, ..., Xn
        auto bodyFreeVars = VList::empty();
        iterTraits(FormulaVarIterator(bindingRhs))
          .forEach([&](unsigned var) {
            if (!VList::member(var, argumentVars)) {
              VList::push(var, bodyFreeVars);
            }
          });

        // build the list all of variables and collect their sorts
        auto vars = VList::append(bodyFreeVars, argumentVars);
        collectSorts(vars, typeVars, termVars, allVars, termVarSorts);

        // this is ugly, but otherwise := would have to be special
        if (bindingLhs->isBoolean()) {
          ASS(bindingLhs->isFormula());
          auto inner = bindingLhs->getSpecialData()->getFormula();
          ASS_EQ(inner->connective(), Connective::LITERAL);
          bindingLhs = inner->literal();
        }

        // take the defined function symbol and its result sort
        unsigned symbol = bindingLhs->functor();
        TermList bindingSort = bindingLhs->isLiteral() ? AtomicSort::boolSort() : SortHelper::getResultSort(bindingLhs);

        SortHelper::normaliseSort(typeVars, bindingSort);

        /**
         * Here we can take a simple shortcut. If the there are no free variables,
         * f and g would have the same type, but g would have an ugly generated name.
         * So, in this case, instead of creating a new symbol, we will just
         * reuse f and leave the t term as it is.
         */
        bool renameSymbol = VList::isNonEmpty(bodyFreeVars);

        /**
         * $let-expressions are used for binding both function and predicate symbols.
         * The body of the binding, however, is always stored as a term. When f is a
         * predicate, the body is a formula, wrapped in a term. So, this is how we
         * check that it is a predicate binding and the body of the function stands in
         * the formula context
         */
        Context bindingContext = (bindingSort == AtomicSort::boolSort()) ? FORMULA_CONTEXT : TERM_CONTEXT;

        /**
         * If the symbol is not marked as introduced then this means it was used
         * in the input after introduction, therefore it should be renamed here
         */
        if(bindingContext == TERM_CONTEXT && !env.signature->getFunction(symbol)->introduced()) renameSymbol = true;
        if(bindingContext == FORMULA_CONTEXT && !env.signature->getPredicate(symbol)->introduced()) renameSymbol = true;

        // create a fresh function or predicate symbol g
        unsigned freshSymbol = renameSymbol ? introduceFreshSymbol(bindingContext, LET_PREFIX, termVarSorts, bindingSort, typeVars.size()) : symbol;

        // process the body of the function
        TermList processedBody;
        Formula* processedBodyFormula = nullptr;
        process(bindingRhs, bindingContext, processedBody, processedBodyFormula);

        // g(A1, ..., Am, B1, ..., Bj,X1, ..., Xn, Y1, ..., Yk)
        TermList freshFunctionApplication;
        Formula* freshPredicateApplication = nullptr;

        TermStack args;
        if (renameSymbol) {
          // If symbol is renamed, we just take the list of all variables
          args = allVars;
        } else {
          // Otherwise we take the original args to get a well-formed type
          args.loadFromIterator(anyArgIter(bindingLhs));
        }

        buildApplication(freshSymbol, bindingContext, args, freshFunctionApplication, freshPredicateApplication);

        Term* freshApplication = bindingContext == FORMULA_CONTEXT ? freshPredicateApplication->literal() :
                                                                     freshFunctionApplication.term();

        // build g(A1, ..., Am, B1, ..., Bj,X1, ..., Xn, Y1, ..., Yk) == s
        Formula* freshSymbolDefinition = buildEq(bindingContext, freshPredicateApplication, processedBodyFormula,
                                                                 freshFunctionApplication, processedBody, bindingSort);

        // build ![X1, ..., Xn, Y1, ..., Yk]: g(A1, ..., Am, B1, ..., Bj,X1, ..., Xn, Y1, ..., Yk) == s
        if (VList::length(vars) > 0) {
          VSList::FIFO vsfifo;
          VList::Iterator vit(vars);
          while (vit.hasNext()) {
            unsigned v = vit.next();
            TermList s = _varSorts.get(v, AtomicSort::defaultSort());
            vsfifo.pushBack({v, s});
          }
          freshSymbolDefinition = new QuantifiedFormula(FORALL, vsfifo.list(), freshSymbolDefinition);
        }

        // add the introduced definition
        FormulaUnit* defUnit = new FormulaUnit(freshSymbolDefinition,
            NonspecificInference0(_unit->goalAffinity(),InferenceRule::FOOL_LET_DEFINITION));
        addDefinition(defUnit);

        TermList contents = *term->nthArgument(0); // deliberately unprocessed here

        // replace occurrences of f(s1, ..., sj,t1, ..., tk) by
        // g(A1, ..., Am, s1, ..., sj,X1, ..., Xn, t1, ..., tk)
        if (renameSymbol) {
          InferenceStore::instance()->recordIntroducedSymbol(defUnit, bindingContext == FORMULA_CONTEXT ? env.signature->getPredicate(freshSymbol) : env.signature->getFunction(freshSymbol));

          if (env.options->showPreprocessing()) {
            std::cout << "[PP] FOOL replace in: " << contents.toString() << endl;
          }

          SymbolOccurrenceReplacement replacement(bindingLhs, freshApplication);

          contents = replacement.process(contents);

          if (env.options->showPreprocessing()) {
            std::cout << "[PP] FOOL replace out: " << contents.toString() << endl;
          }
        }

        process(contents, context, termResult, formulaResult);

        break;
      }
      case SpecialFunctor::FORMULA: {
        if (context == FORMULA_CONTEXT) {
          formulaResult = process(sd->getFormula());
          break;
        }

        Connective connective = sd->getFormula()->connective();

        if (connective == TRUE) {
          termResult = HOL::create::top();
          break;
        }

        if (connective == FALSE) {
          termResult = HOL::create::bottom();
          break;
        }

        /**
         * Having a formula in a term context and the list Y1,...,Ym, X1, ..., Xn of its
         * free type and term variables we will do the following:
         *  1) Create a fresh function symbol g of arity m + n that
         *     has type !>[Y1,...,Ym]:(sort(X1) x ... x sort(Xn) > $o)
         *  2) Add the definition: ![Y1, ..., Ym, X1, ..., Xn]: (f <=> g(Y1, ..., Ym, X1, ..., Xn) = true),
         *     where true is FOOL constant
         *  3) Replace the term with g(Y1, ..., Ym, X1, ..., Xn)
         */
        if (_higherOrder) {
          termResult = HOL::convert::toNameless(term);
        }
        else {
          Formula *formula = process(sd->getFormula());

          collectSorts(freeVars, typeVars, termVars, allVars, termVarSorts);

          // create a fresh symbol g and build g(Y1, ..., Ym, X1, ..., Xn)
          unsigned freshSymbol = introduceFreshSymbol(context, BOOL_PREFIX, termVarSorts, AtomicSort::boolSort(), typeVars.size());
          TermList freshSymbolApplication = TermList(Term::create(freshSymbol, allVars.size(), allVars.begin()));

          // build f <=> g(X1, ..., Xn) = true
          Formula* freshSymbolDefinition = new BinaryFormula(IFF, formula, toEquality(freshSymbolApplication));

          // build ![X1, ..., Xn]: (f <=> g(Y1, ..., Ym, X1, ..., Xn) = true)
          if (VList::length(freeVars) > 0) {
            VSList::FIFO vsfifo;
            VList::Iterator vit(freeVars);
            while (vit.hasNext()) {
              unsigned v = vit.next();
              TermList s = _varSorts.get(v, AtomicSort::defaultSort());
              vsfifo.pushBack({v, s});
            }
            freshSymbolDefinition = new QuantifiedFormula(FORALL, vsfifo.list(), freshSymbolDefinition);
          }

          // add the introduced definition
          FormulaUnit* defUnit = new FormulaUnit(freshSymbolDefinition,
            NonspecificInference0(_unit->goalAffinity(),InferenceRule::FOOL_FORMULA_DEFINITION));
          addDefinition(defUnit);

          InferenceStore::instance()->recordIntroducedSymbol(defUnit, env.signature->getFunction(freshSymbol));

          termResult = freshSymbolApplication;
        }
        break;
      }
      case SpecialFunctor::LAMBDA: {
        // Lambda terms using named representation are converted to nameless De Bruijn representation
        termResult = HOL::convert::toNameless(term);
        break;
      }

      case SpecialFunctor::MATCH: {
        /**
         * Having a term of the form $match(v, p1, b1, ..., pm, bm) and the list
         * X1, ..., Xn of its free variables (it is the union of free variables
         * of f, s and t) we do the following:
         *  1) Create a fresh function symbol g of arity n that spans over sorts
         *     of X1, ..., Xn and the returns sort of the term
         *  2) Add m definitions:
         *     * ![X1, ..., Xn]: (v = p1 => g(X1, ..., Xn) = b1)
         *       ...
         *     * ![X1, ..., Xn]: (v = pm => g(X1, ..., Xn) = bm)
         *  3) Replace the term with g(X1, ..., Xn)
         */

        TermList matchedTerm;
        Formula *matchedFormula = nullptr;
        Context matchedContext = term->nthArgument(0)->isTerm() && term->nthArgument(0)->term()->isBoolean() ? FORMULA_CONTEXT : TERM_CONTEXT;
        process(*term->nthArgument(0), matchedContext, matchedTerm, matchedFormula);

        TermList resultSort = AtomicSort::defaultSort();
        if (context == TERM_CONTEXT) {
          resultSort = sd->getSort();
        }

        collectSorts(freeVars, typeVars, termVars, allVars, termVarSorts);
        SortHelper::normaliseSort(typeVars, resultSort);
        // create a fresh symbol g
        unsigned freshSymbol = introduceFreshSymbol(context, MATCH_PREFIX, termVarSorts, resultSort, typeVars.size());

        // build g(X1, ..., Xn)
        TermList freshFunctionApplication;
        Formula *freshPredicateApplication = nullptr;
        buildApplication(freshSymbol, context, allVars, freshFunctionApplication, freshPredicateApplication);

        for (unsigned int i = 1; i < term->arity(); i += 2) {
          TermList patternTerm;
          Formula *patternFormula = nullptr;
          process(*term->nthArgument(i), matchedContext, patternTerm, patternFormula);
          // build v = pi
          Formula *head = buildEq(matchedContext, matchedFormula, patternFormula,
                                  matchedTerm, patternTerm, sd->getMatchedSort());

          TermList bodyTerm;
          Formula *bodyFormula = nullptr;
          process(*term->nthArgument(i + 1), context, bodyTerm, bodyFormula);
          // build g(X1, ..., Xn) == bi
          Formula *body = buildEq(context, freshPredicateApplication, bodyFormula,
                                  freshFunctionApplication, bodyTerm, resultSort);
          // build (v = pi => g(X1, ..., Xn) == bi)
          Formula *impl = new BinaryFormula(IMP, head, body);

          // build ![X1, ..., Xn]: (f => g(X1, ..., Xn) == s)
          if (VList::length(freeVars) > 0) {
            VSList::FIFO vsfifo;
            VList::Iterator vit(freeVars);
            while (vit.hasNext()) {
              unsigned v = vit.next();
              TermList s = _varSorts.get(v, AtomicSort::defaultSort());
              vsfifo.pushBack({v, s});
            }
            impl = new QuantifiedFormula(FORALL, vsfifo.list(), impl);
          }
          FormulaUnit* defUnit = new FormulaUnit(impl,NonspecificInference0(_unit->goalAffinity(),InferenceRule::FOOL_MATCH_DEFINITION));
          addDefinition(defUnit);
          InferenceStore::instance()->recordIntroducedSymbol(defUnit,context == FORMULA_CONTEXT ? env.signature->getPredicate(freshSymbol) : env.signature->getFunction(freshSymbol));
        }

        if (context == FORMULA_CONTEXT) {
          formulaResult = freshPredicateApplication;
        }
        else {
          termResult = freshFunctionApplication;
        }
        break;
      }

    }

    if (env.options->showPreprocessing()) {
      reportProcessed(term->toString(), context == FORMULA_CONTEXT ? formulaResult->toString() : termResult.toString());
    }
  }

#if VDEBUG

  // free variables of the input and the result should coincide
  /*
  Formula::VarList* resultFreeVars;
  if (context == TERM_CONTEXT) {
    resultFreeVars = termResult.isVar() ? new List<int>(termResult.var()) : termResult.term()->freeVariables();
  } else {
    resultFreeVars = formulaResult->freeVariables();
  }

  Formula::VarList::Iterator ufv(freeVars);
  while (ufv.hasNext()) {
    unsigned var = (unsigned)ufv.next();
    ASS_REP(Formula::VarList::member(var, resultFreeVars), var);
  }
  Formula::VarList::Iterator pfv(resultFreeVars);
  while (pfv.hasNext()) {
    unsigned var = (unsigned)pfv.next();
    ASS_REP(Formula::VarList::member(var, freeVars), var);
  }
  */
  /* this seems too strict for, e.g.
  [PP] FOOL in:  $let(sLF0: $int, sLF0 := X1, $ite((X0 = $true), $true,$false))
  [PP] FOOL out: iG4(X0)
  where, since sLF0 does not occur in the body, X1 simply disappears
  */

  // special subterms should be eliminated
  if (context == TERM_CONTEXT) {
    ASS_REP(termResult.isSafe(), termResult);
  }
#endif
}

/**
 * A shortcut of process(Term*, context) for TERM_CONTEXT.
 */
TermList FOOLElimination::process(Term* term) {
  TermList termList;
  Formula* dummy;

  process(term, TERM_CONTEXT, termList, dummy);

  return termList;
}

/**
 * A shortcut of process(Term*, context) for FORMULA_CONTEXT.
 */
Formula* FOOLElimination::processAsFormula(Term* term) {
  Formula* formula = nullptr;
  TermList dummy;

  process(term, FORMULA_CONTEXT, dummy, formula);

  return formula;
}


/**
 * Builds an equivalence or an equality between provided pairs of expressions.
 * The context argument guides which pair is takes and which of the two eq's is built.
 */
Formula* FOOLElimination::buildEq(Context context, Formula* lhsFormula, Formula* rhsFormula,
                                                   TermList lhsTerm, TermList rhsTerm, TermList termSort) {
  if (context == FORMULA_CONTEXT) {
    // build equivalence
    return new BinaryFormula(IFF, lhsFormula, rhsFormula);
  } else {
    // build equality
    return new AtomicFormula(Literal::createEquality(true, lhsTerm, rhsTerm, termSort));
  }
}

/**
 * Given a symbol g of a given arity n and a stack of variables X1, ..., Xn
 * builds a term g(X1, ..., Xn). Depending on a context, g is assumed to be
 * a function or a predicate symbol. In the former case, the result in written
 * to functionApplication, otherwise to predicateApplication.
 */
void FOOLElimination::buildApplication(unsigned symbol, Context context, TermStack& vars,
                                       TermList& functionApplication, Formula*& predicateApplication) {
  if (context == FORMULA_CONTEXT) {
    predicateApplication = new AtomicFormula(Literal::create(symbol, vars.size(), true, vars.begin()));
  } else {
    functionApplication = TermList(Term::create(symbol, vars.size(), vars.begin()));
  }
}

/**
 * Creates a stack of sorts for the given variables, using the sorting context
 * of the current formula.
 */
void FOOLElimination::collectSorts(VList* vars, TermStack& typeVars,
                                   TermStack& termVars, TermStack& allVars, TermStack& termVarSorts)
{
  VList::Iterator fvi(vars);
  while (fvi.hasNext()) {
    unsigned var = fvi.next();
    ASS_REP(_varSorts.find(var), var);
    TermList sort = _varSorts.get(var, AtomicSort::defaultSort());
    if(sort == AtomicSort::superSort()){
      //variable is a type var
      allVars.push(TermList(var, false));
      typeVars.push(TermList(var, false));
    } else {
      termVarSorts.push(sort);
      termVars.push(TermList(var, false));
    }   
  }
  
  for(unsigned i = 0; i < termVars.size(); i++){
    allVars.push(termVars[i]);
  }

  SortHelper::normaliseArgSorts(typeVars, termVarSorts);
}

/**
 * Extends the list of definitions with a given unit, making sure that it
 * doesn't have FOOL subterms.
 */
void FOOLElimination::addDefinition(FormulaUnit* def) {
  ASS_REP(!needsElimination(def), def->toString());

  UnitList::push(def, _defs);
  UnitList::push(def, _currentDefs);

  if (env.options->showPreprocessing()) {
    std::cout << "[PP] FOOL added definition: " << def->toString() << endl;
  }
}

Formula* FOOLElimination::toEquality(TermList booleanTerm) {
  TermList truth(Term::foolTrue());
  Literal* equality = Literal::createEquality(true, booleanTerm, truth, AtomicSort::boolSort());
  return new AtomicFormula(equality);
}

unsigned FOOLElimination::introduceFreshSymbol(Context context, const char* prefix,
                                               TermStack sorts, TermList resultSort, unsigned typeArgsArity) {
  OperatorType* type;
  if (context == FORMULA_CONTEXT) {
    type = OperatorType::getPredicateType(sorts, typeArgsArity);
  } else {
    type = OperatorType::getFunctionType(sorts, resultSort, typeArgsArity);
  }

  unsigned symbol;
  if (context == FORMULA_CONTEXT) {
    symbol = env.signature->addFreshPredicate(type, prefix)->number();
  } else {
    symbol = env.signature->addFreshFunction(type, prefix)->number();
  }

  if (env.options->showPreprocessing()) {
    std::cout << "[PP] FOOL: introduced fresh ";
    if (context == FORMULA_CONTEXT) {
      std::cout << "predicate symbol " << env.signature->predicateName(symbol);
    } else {
      std::cout << "function symbol " << env.signature->functionName(symbol);
    }
    std::cout << " of the sort " << type->toString() << endl;
  }

  return symbol;
}

void FOOLElimination::reportProcessed(std::string inputRepr, std::string outputRepr) {
  if (inputRepr != outputRepr) {
    /**
     * If show_fool is set to off, the string representations of the input
     * and the output of process() may in some cases coincide, despite the
     * input and the output being different. Example: $term{$true} and
     * $true. In order to avoid misleading log messages with the input and
     * the output seeming the same, we will not log such processings at
     * all. Setting show_fool to on, however, will display everything.
     */
    std::cout << "[PP] FOOL in:  " << inputRepr  << endl;
    std::cout << "[PP] FOOL out: " << outputRepr << endl;
  }
}
