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
 * @file SubstHelper.hpp
 * Defines class SubstHelper.
 */

#ifndef __SubstHelper__
#define __SubstHelper__

#include "Lib/DArray.hpp"
#include "Lib/Recycled.hpp"

#include "Formula.hpp"
#include "Substitution.hpp"
#include "Term.hpp"
#include "TermIterators.hpp"
#include "Kernel/BottomUpEvaluation.hpp"

namespace Kernel {

using namespace Lib;

struct SubstApplicator {
  virtual ~SubstApplicator() = default;
  virtual TermList apply(unsigned v) const = 0;
};

/** Adapt one query/result side of an index substitution. Borrows subst. */
template<class Substitution>
struct ResultApplicator : SubstApplicator {
  /** Select the result side when result is true, otherwise the query side. */
  ResultApplicator(Substitution& subst, bool result)
    : subst(subst), result(result) {}
  TermList apply(unsigned variable) const override
  { return subst.apply(TermList::var(variable), result); }
private:
  Substitution& subst;
  bool result;
};

/** Adapt one bank of a Robinson substitution. Borrows subst. */
template<class Substitution>
struct BankApplicator : SubstApplicator {
  BankApplicator(const Substitution& subst, unsigned bank)
    : subst(subst), bank(bank) {}
  TermList apply(unsigned variable) const override
  { return subst.apply(TermList::var(variable), bank); }
private:
  const Substitution& subst;
  unsigned bank;
};

struct IdentityApplicator : SubstApplicator {
  TermList apply(unsigned variable) const override
  { return TermList::var(variable); }
};


/**
 * Term with a substitution applied to it lazily. This is used in the context of
 * evaluating some term in a top-down manner symbol by symbol without actually
 * creating the result of the substitution in the process. For example, we might
 * evaluate `f(x,y)` with substitution `\theta = { x -> a, y -> g(x) }` using the
 * following @b AppliedTerm instances:
 * - Construct @b AppliedTerm with `f(x,y)`, `\theta` and @b aboveVar=true
 *   (as we are "above" a variable position in `f(x,y)\theta`).
 *   We process the symbol `f` of the term.
 * - Construct @b AppliedTerm with `x`, `\theta` and @b aboveVar=true.
 *   Since @b aboveVar==true and `x` is a variable, the substitution is applied
 *   and we get an @b AppliedTerm with `a` and @b aboveVar=false, as we are
 *   now "at" (and not "above") a variable position. We process the symbol `a`.
 * - Construct @b AppliedTerm with `y`, `\theta` and @b aboveVar=true.
 *   Again, @b aboveVar==true and `y` is a variable, so we get an @b AppliedTerm
 *   with `g(x)` and @b aboveVar=false. We process the symbol `f`.
 * - Finally, construct @b AppliedTerm with `x`, `\theta` and @b aboveVar=false.
 *   Since we are now "below" a variable position with @b aboveVar==false,
 *   `\theta` is not applied again and we get `x`. We process `x`.
 */
struct AppliedTerm
{
  TermList term;
  bool aboveVar;
  const SubstApplicator* applicator;

  AppliedTerm(TermList t) : term(t), aboveVar(false), applicator(nullptr) {}
  /**
   * The substitution is only applied to the term @b t via @b applicator if @b t is a variable
   * and @b aboveVar is true (i.e. we are still above the substitution). @b applicator can be
   * null is @b aboveVar is false.
   */
  AppliedTerm(TermList t, const SubstApplicator* applicator, bool aboveVar)
    : term(aboveVar && t.isVar() ? applicator->apply(t.var()) : t),
      aboveVar(aboveVar && t.isVar() ? false : aboveVar), applicator(applicator) {}

  AppliedTerm(TermList t, AppliedTerm parent)
    : term(parent.aboveVar && t.isVar() ? parent.applicator->apply(t.var()) : t),
      aboveVar(parent.aboveVar && t.isVar() ? false : parent.aboveVar), applicator(parent.applicator) {}

  /**
   * Only allow comparisons if we can guarantee that the terms are the same.
   */
  bool operator==(AppliedTerm) const = delete;
  bool operator!=(AppliedTerm) const = delete;
  bool equalsShallow(AppliedTerm other) const {
    return ((!aboveVar && !other.aboveVar) || (term.ground() && other.term.ground()))
      && term==other.term;
  }

  bool containsVar(TermList var)
  {
    ASS(var.isVar());
    if (!aboveVar) {
      return term.containsSubterm(var);
    }
    if (term.isVar()) {
      return applicator->apply(term.var()).containsSubterm(var);
    }
    VariableIterator vit(term.term());
    while (vit.hasNext()) {
      auto v = vit.next();
      if (applicator->apply(v.var()).containsSubterm(var)) {
        return true;
      }
    }
    return false;
  }

  TermList apply() const;
};

class SubstHelper
{
public:
  /**
   * Apply a substitution to a term. The substitution is
   * specified by the applicator -- an object with method
   * TermList apply(unsigned var)
   *
   * The specified substitution must be an identity on variables
   * bound inside the formula.
   *
   * This function can handle special terms.
   */
  template<class Applicator>
  static TermList apply(TermList t, Applicator& applicator)
  {
    return applyImpl<false,Applicator>(t, applicator);
  }

  /**
   * Apply a substitution to a term. The substitution is
   * specified by the applicator -- an object with method
   * TermList apply(unsigned var)
   *
   * The specified substitution must be an identity on variables
   * bound inside the formula.
   *
   * This function can handle special terms.
   */
  template<class Applicator>
  static const Term* apply(const Term* t, Applicator& applicator)
  {
    return applyImpl<false,Applicator>(t, applicator);
  }

  /**
   * Apply a substitution to a literal. The substitution is
   * specified by the applicator -- an object with method
   * TermList apply(unsigned var)
   *
   * The specified substitution must be an identity on variables
   * bound inside the formula.
   *
   * This function can handle special terms.
   */
  template<class Applicator>
  static const Literal* apply(const Literal* lit, Applicator& applicator)
  {
    auto subbedLit = static_cast<const Literal*>(apply(static_cast<const Term*>(lit),applicator));
    if(subbedLit->isTwoVarEquality()){ //either nothing's changed or variant
      TermList sort = lit->twoVarEqSort();
      TermList newSort = apply(sort, applicator);
      if((sort != newSort)){
        subbedLit = Literal::createEquality(subbedLit->polarity(), *subbedLit->nthArgument(0), *subbedLit->nthArgument(1), newSort);
      }
    }
    return subbedLit;
  }

  /**
   * Apply a substitution to a literal. Substitution is
   * specified by the applicator -- an object with method
   * TermList apply(unsigned var)
   *
   * Variables bound inside the formula must be transformed into other
   * variables by the substitution. These variables will be transformed
   * as well.
   *
   * This function can handle special terms. Terms that have special
   * terms as subterms will not be shared.
   */
  template<class Applicator>
  static Formula* apply(Formula* f, Applicator& applicator)
  {
    return applyImpl<false>(f, applicator);
  }

  /**
   * Apply a substitution to a literal. The substitution is
   * specified by the applicator -- an object with methods
   * TermList apply(unsigned var) and
   * TermList applyToSpecVar(unsigned specVar).
   */
  template<class Applicator>
  static TermList applySV(TermList t, Applicator& applicator)
  {
    return applyImpl<true,Applicator>(t, applicator);
  }

private:
  template<bool ProcessSpecVars, class Applicator>
  static const Term* applyImpl(const Term* t, Applicator& applicator);
  template<bool ProcessSpecVars, class Applicator>
  static TermList applyImpl(TermList t, Applicator& applicator);
  template<bool ProcessSpecVars, class Applicator>
  static Formula* applyImpl(Formula* f, Applicator& applicator);
  template<bool ProcessSpecVars, class Applicator>
  static FormulaList* applyImpl(FormulaList* f, Applicator& applicator);

  /**
   * Return true iff the @b terms array does not contain any term that cannot be shared
   *
   * Non-shareable is a non-shared proper term or a special variable.
   */
  static bool canBeShared(TermList * terms, size_t len)
  {
    for(unsigned i=0;i<len;i++) {
      TermList trm=terms[i];
      if(trm.isSpecialVar()||(trm.isTerm()&&!trm.term()->shared())) {
	      return false;
      }
    }
    return true;
  }

};

namespace SubstHelper_Aux
{
template<bool ProcessSpecVars>
struct SpecVarHandler
{
};
template<>
struct SpecVarHandler<true>
{
  template<class Applicator>
  static TermList apply(Applicator& a, unsigned specVar) { return a.applyToSpecVar(specVar); }
};
template<>
struct SpecVarHandler<false>
{
  template<class Applicator>
  static TermList apply(Applicator& a, unsigned specVar) { return TermList(specVar, true); }
};
}

/**
 * Apply a substitution to a term. Substitution is
 * specified by the applicator -- an object with method
 * TermList apply(unsigned var) and, if ProcessSpecVars
 * is set to true, also TermList applyToSpecVar(unsigned specVar).
 *
 * If @b trm can be shared, all newly created terms will be
 * inserted into the sharing structure.
 *
 * The specified substitution must be an identity on variables
 * bound inside the formula.
 *
 * This function can handle special terms.
 */
template<bool ProcessSpecVars, class Applicator>
TermList SubstHelper::applyImpl(TermList trm, Applicator& applicator)
{
  using namespace SubstHelper_Aux;

  if(trm.isOrdinaryVar()) {
    return applicator.apply(trm.var());
  }
  else if(trm.isSpecialVar()) {
    return SpecVarHandler<ProcessSpecVars>::apply(applicator, trm.var());
  }
  else {
    ASS(trm.isTerm());
    return TermList(applyImpl<ProcessSpecVars>(trm.term(), applicator));
  }
}


/**
 * Apply a substitution to a term. Substitution is
 * specified by the applicator -- an object with method
 * TermList apply(unsigned var) and, if ProcessSpecVars
 * is set to true, also TermList applyToSpecVar(unsigned specVar).
 *
 * If @b trm can be shared, all newly created terms will be
 * inserted into the sharing structure.
 *
 * The specified substitution must be an identity on variables
 * bound inside the formula.
 *
 * This function can handle special terms.
 * This function can handle the substitution of sorts.
 */
template<bool ProcessSpecVars, class Applicator>
const Term* SubstHelper::applyImpl(const Term* trm, Applicator& applicator)
{
  using namespace SubstHelper_Aux;

  if(trm->isSpecial()) {
    auto sd = trm->getSpecialData();
    switch(trm->specialFunctor()) {
    case SpecialFunctor::ITE:
      return Term::createITE(
    applyImpl<ProcessSpecVars>(sd->getITECondition(), applicator),
    applyImpl<ProcessSpecVars>(*trm->nthArgument(0), applicator),
    applyImpl<ProcessSpecVars>(*trm->nthArgument(1), applicator),
    applyImpl<ProcessSpecVars>(sd->getSort(), applicator)
    );
    case SpecialFunctor::LET:
      // TODO what about sd->getSort()?
      return Term::createLet(
        applyImpl<ProcessSpecVars>(sd->getLetBinding(), applicator),
        applyImpl<ProcessSpecVars>(*trm->nthArgument(0), applicator),
        sd->getSort()
      );
    case SpecialFunctor::FORMULA:
      return Term::createFormula(
      applyImpl<ProcessSpecVars>(sd->getFormula(), applicator)
      );
    case SpecialFunctor::LAMBDA:
      // TODO in principle this should not be so difficult to handle
      ASSERTION_VIOLATION;
    case SpecialFunctor::MATCH: {
      DArray<TermList> terms(trm->arity());
      for (unsigned i = 0; i < trm->arity(); i++) {
        terms[i] = applyImpl<ProcessSpecVars>(*trm->nthArgument(i), applicator);
      }
      return Term::createMatch(sd->getSort(), sd->getMatchedSort(), trm->arity(), terms.begin());
    }
    }
    ASSERTION_VIOLATION;
  }

  Scratch<std::tuple<Stack<const TermList*>, Stack<const Term*>, Stack<bool>, Stack<TermList>>> stacks;
  auto& [toDo, terms, modified, args] = *stacks;

  modified.push(false);
  toDo.push(trm->args());

  for(;;) {
    auto tt=toDo.pop();
    if(tt->isEmpty()) {
      if(terms.isEmpty()) {
        //we're done, args stack contains modified arguments
        //of the topleve term/literal.
        ASS(toDo.isEmpty());
        break;
      }
      auto orig=terms.pop();
      if(!modified.pop()) {
        args.truncate(args.length() - orig->arity());
        args.push(TermList(orig));
        continue;
      }
      //here we assume, that stack is an array with
      //second topmost element as &top()-1, third at
      //&top()-2, etc...
      TermList* argLst = args.end() - orig->arity();

      const Term* newTrm;
      if(orig->isSort()){
        newTrm=AtomicSort::create(static_cast<const AtomicSort*>(orig), argLst);
      } else {
        newTrm=Term::create(orig,argLst);
      }
      args.truncate(args.length() - orig->arity());
      args.push(TermList(newTrm));

      modified.setTop(true);
      continue;
    }
    toDo.push(tt->next());

    TermList tl=*tt;
    if(tl.isOrdinaryVar()) {
      TermList tDest=applicator.apply(tl.var());
      args.push(tDest);
      if(tDest!=tl) {
        modified.setTop(true);
      }
      continue;
    }
    if(tl.isSpecialVar()) {
      TermList tDest=SpecVarHandler<ProcessSpecVars>::apply(applicator,tl.var());
      args.push(tDest);
      if(tDest!=tl) {
        modified.setTop(true);
      }
      continue;
    }
    ASS(tl.isTerm());
    if(tl.isVar() || (tl.term()->shared() && tl.term()->ground())) {
      args.push(tl);
      continue;
    }
    auto t = tl.term();
    if(t->isSpecial()) {
      //we handle specal terms at the top level of this function
      args.push(TermList(applyImpl<ProcessSpecVars>(t, applicator)));
      continue;
    }
    terms.push(t);
    modified.push(false);
    toDo.push(t->args());
  }
  ASS(toDo.isEmpty());
  ASS(terms.isEmpty());
  ASS_EQ(modified.length(),1);
  ASS_EQ(args.length(),trm->arity());

  const Term* result;
  if(!modified.pop()) {
    result=trm;
  }
  else {
    //here we assume, that stack is an array with
    //second topmost element as &top()-1, third at
    //&top()-2, etc...
    TermList* argLst = args.end() - trm->arity();
    ASS_EQ(args.size(), trm->arity());
    if(trm->isLiteral()) {
      result=Literal::create(static_cast<const Literal*>(trm),argLst);
    } else if(trm->isSort()){
      result=AtomicSort::create(static_cast<const AtomicSort*>(trm),argLst);
    } else {
      result=Term::create(trm,argLst);
    }
  }

  return result;
}

/**
 * Apply a substitution to a rectified formula. Substitution is
 * specified by the applicator -- an object with method
 * TermList apply(unsigned var) and, if ProcessSpecVars
 * is set to true, also TermList applyToSpecVar(unsigned specVar).
 *
 * If @b trm can be shared, all newly created terms will be
 * inserted into the sharing structure.
 *
 * The specified substitution must be an identity on variables
 * bound inside the formula.
 *
 * This function can handle special terms.
 * This function can handle the substitution of sorts. 
 */
template<bool ProcessSpecVars, class Applicator>
Formula* SubstHelper::applyImpl(Formula* f, Applicator& applicator)
{
  switch (f->connective()) {
  case LITERAL:
  {
    auto lit = static_cast<const Literal*>(applyImpl<ProcessSpecVars>(f->literal(), applicator));
    return lit == f->literal() ? f : new AtomicFormula(lit);
  }

  case AND:
  case OR:
  {
    FormulaList* newArgs = applyImpl<ProcessSpecVars>(f->args(), applicator);
    if (newArgs == f->args()) {
      return f;
    }
    return new JunctionFormula(f->connective(), newArgs);
  }

  case IMP:
  case IFF:
  case XOR:
  {
    Formula* l = applyImpl<ProcessSpecVars>(f->left(), applicator);
    Formula* r = applyImpl<ProcessSpecVars>(f->right(), applicator);
    if (l == f->left() && r == f->right()) {
      return f;
    }
    return new BinaryFormula(f->connective(), l, r);
  }

  case NOT:
  {
    Formula* arg = applyImpl<ProcessSpecVars>(f->uarg(), applicator);
    if (f->uarg() == arg) {
      return f;
    }
    return new NegatedFormula(arg);
  }

  case FORALL:
  case EXISTS:
  {
    bool varsModified = false;
    VSList* newVars = VSList::empty();
    VSList::Iterator vit(f->vars());
    while(vit.hasNext()) {
      auto [v, sort] = vit.next();
      TermList binding = applicator.apply(v);
      TermList newSort = TermList(applyImpl<ProcessSpecVars>(sort, applicator));
      ASS(binding.isVar());
      unsigned newVar = binding.var();
      VSList::push({newVar, newSort}, newVars);
      if(newVar!=v || newSort!=sort) {
        varsModified = true;
      }
    }

    Formula* arg = applyImpl<ProcessSpecVars>(f->qarg(), applicator);
    if (!varsModified && arg == f->qarg()) {
      VSList::destroy(newVars);
      return f;
    }
    return new QuantifiedFormula(f->connective(),newVars,arg);
  }

  case BOOL_TERM:
    return BoolTermFormula::create(applyImpl<ProcessSpecVars>(f->getBooleanTerm(), applicator));

  case TRUE:
  case FALSE:
    return f;
  default:
    ASSERTION_VIOLATION;
  }
}

/**
 * Apply a substitution to a rectified list of formulas. Substitution is
 * specified by the applicator -- an object with method
 * TermList apply(unsigned var) and, if ProcessSpecVars
 * is set to true, also TermList applyToSpecVar(unsigned specVar).
 *
 * If @b trm can be shared, all newly created terms will be
 * inserted into the sharing structure.
 *
 * The specified substitution must be an identity on variables
 * bound inside the formula.
 *
 * This function can handle special terms.
 */
template<bool ProcessSpecVars, class Applicator>
FormulaList* SubstHelper::applyImpl(FormulaList* fs, Applicator& applicator)
{
  if (FormulaList::isEmpty(fs)) {
    return fs;
  }

  Stack<FormulaList*> args;
  while (FormulaList::isNonEmpty(fs)) {
    args.push(fs);
    fs = fs->tail();
  }

  FormulaList* res = args.top()->tail();
  ASS(FormulaList::isEmpty(res));

  while (args.isNonEmpty()) {
    fs = args.pop();
    Formula* g = fs->head();
    FormulaList* gs = fs->tail();
    Formula* h = applyImpl<ProcessSpecVars>(g, applicator);
    FormulaList* hs = res; // = applyImpl<ProcessSpecVars>(gs, applicator);

    if (gs == hs && g == h) {
      res = fs;
    } else {
      res = new FormulaList(h,hs);
    }
  }

  return res;
} // SubstHelper::applyImpl

};

inline TermList AppliedTerm::apply() const {
  return aboveVar ? SubstHelper::apply(term, *applicator) 
                  : term;
}

#endif /* __SubstHelper__ */
