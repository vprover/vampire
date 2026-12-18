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
 * @file TheoryInstAndSimp.hpp
 * Defines class TheoryInstAndSimp
 *
 */

#ifndef __TheoryInstAndSimp__
#define __TheoryInstAndSimp__

#if VZ3

#include "Forwards.hpp"
#include "InferenceEngine.hpp"
#include "Kernel/Substitution.hpp"
#include "Shell/Options.hpp"
#include "SAT/Z3Interfacing.hpp"

namespace Saturation { class Splitter; }

namespace Inferences
{

using namespace Kernel;
using namespace Saturation;

struct Solution{
  explicit Solution(Substitution subst) : sat(true), subst(std::move(subst)) {}
  static Solution unsat() { return Solution(); }
  const bool sat;
  Substitution subst;
  friend std::ostream& operator<<(std::ostream& out, Solution const&);
private:
  Solution() : sat(false) {}
};


class TheoryInstAndSimp
: public SimplifyingGeneratingInference
{
public:
  using SortId = SAT::Z3Interfacing::SortId;
  TheoryInstAndSimp(SaturationAlgorithm& salg);
  TheoryInstAndSimp(TheoryInstAndSimp&&) = default;

  TheoryInstAndSimp(Splitter* splitter, const Options& opts);
  TheoryInstAndSimp(Splitter* splitter, Options::TheoryInstSimp mode, bool thiTautologyDeletion, bool showZ3, bool generalisation, std::string const& exportSmtlib, Options::ProblemExportSyntax problemExportSyntax);

  ClauseGenerationResult generateSimplify(Clause* premise) override;

  /**
   * Assuming cl is only built from theory material, this will use an SMT solver
   * to check whether the given clause cl is semantically valid (in its theory).
   *
   * The function sets couldNotCheck to true, if it found symbols that it didn't understand.
   * (In that case the answer is "true" even though we don't know.)
   *
   * The main use case for this function (for now) is a sanity check on PureTheoryDescendants.
  */
  static bool isTheoryLemma(Clause* cl, bool& couldNotCheck);
private:
  struct SkolemizedLiterals {
    Stack<SATLiteral> lits;
    Stack<unsigned> vars;
    Substitution subst;
  };
  template<class IterLits> SkolemizedLiterals skolemize(IterLits lits);
  VirtualIterator<Solution> getSolutions(LiteralStack const& theoryLiterals, LiteralStack const& guards, unsigned freshVar);

  Option<Substitution> instantiateWithModel(SkolemizedLiterals skolemized);
  Option<Substitution> instantiateGeneralised(SkolemizedLiterals skolemized, unsigned freshVar);

  LiteralStack selectTheoryLiterals(Clause* cl);

  void originalSelectTheoryLiterals(Clause* cl, LiteralStack& theoryLits,bool forZ3);

  LiteralStack applyFilters(LiteralStack theoryLits);
  void filterUninterpretedPartialFunctionDeep(LiteralStack& theoryLits, LiteralStack& filteredLits);
  
  /** returns the set of literals trivial in cl */
  LiteralStack selectTrivialLiterals(Clause* cl);
  bool isPure(const Literal* lit);

  /**
   Checks if left = right is of the form X = t where X does not occur in t.
   */
  static inline bool isXeqTerm(TermList left, TermList right);

  unsigned varOfXeqTerm(const Literal* lit,bool flip=false);

  /**
     Checks if models for sort can be mapped back to terms.
  */
  bool isSupportedSort(SortId sort);
  bool calcIsSupportedSort(SortId sort);
  bool isSupportedFunction(const Term* trm);
  bool isSupportedFunction(Theory::Interpretation trm);

  /**
     Checks if literal can be mapped back to terms. Works around
     Theory::interpretPredicate not reporting interpreted equality.
   */
  bool isSupportedLiteral(const Literal* lit);


  /** Checks if literal lit contains the variable v
   */
  bool literalContainsVar(const Literal* lit, unsigned v);

  class GeneralisationTree;
  class ConstantCache 
  {
    class SortedConstantCache {
      unsigned _used;
      Stack<const Term*> _constants;
    public:
      SortedConstantCache() : _used(0), _constants() {}
      void reset();
      const Term* freshConstant(const char* prefix, SortId sort);
    };

    const char* _prefix;
    Map<SortId, SortedConstantCache, TermListHash> _inner;

  public:
    ConstantCache(const char* prefix) : _prefix(prefix), _inner() {}

    void reset();

    const Term* freshConstant(SortId sort) ;
  };

  Splitter* _splitter;
  Options::TheoryInstSimp const _mode;
  bool const _thiTautologyDeletion;
  SAT2FO _naming;
  std::unique_ptr<Z3Interfacing> _solver;
  Map<SortId, bool, TermListHash> _supportedSorts;
  bool _generalisation;
  ConstantCache _instantiationConstants;
  ConstantCache _generalizationConstants;
  friend struct InstanceFn;
};

};

#endif

#endif /*__TheoryInstAndSimp__*/
