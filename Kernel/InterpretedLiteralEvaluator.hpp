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
 * @file InterpretedLiteralEvaluator.hpp
 * Defines class InterpretedLiteralEvaluator.
 */

#ifndef __InterpretedLiteralEvaluator__
#define __InterpretedLiteralEvaluator__

#include "Forwards.hpp"

#include "Lib/DArray.hpp"
#include "Lib/Stack.hpp"

#include "TermTransformer.hpp"
#include "Theory.hpp"

namespace Kernel {

class InterpretedLiteralEvaluator
  :  private BottomUpTermTransformer 
{
public:
  /**
   * @param cacheNormalForms lets this evaluator own Term::isEvalNormalForm(), i.e. mark
   *   the terms it leaves unchanged and skip them when it meets them again. Only the
   *   InterpretedEvaluation of a saturation run may do this (there is at most one, and
   *   its behaviour on subterms does not depend on @b doNormalize); every other user of
   *   this class must leave the flag alone, as its own notion of normal form might differ.
   */
  InterpretedLiteralEvaluator(bool doNormalize = true, bool cacheNormalForms = false);
  ~InterpretedLiteralEvaluator() override;

  bool evaluate(const Literal* lit, bool& isConstant, const Literal*& resLit, bool& resConst);
  TermList evaluate(TermList);
protected:
  class Evaluator;
  class EqualityEvaluator;
  class ConversionEvaluator;
  template<class T> class ACFunEvaluator;
  template<class T> class PolynomialNormalizer;
  template<class T> class InequalityNormalizer;
  template<class T> class TypedEvaluator;
  class IntEvaluator;
  class RatEvaluator;
  class RealEvaluator;

  typedef Stack<Evaluator*> EvalStack;
  TermList transformSubterm(TermList trm) override;
  bool alreadyTransformed(const Term* t) override;
  Evaluator* getFuncEvaluator(unsigned func);
  Evaluator* getPredEvaluator(unsigned pred);
  EvalStack _evals;
  DArray<Evaluator*> _funEvaluators;
  DArray<Evaluator*> _predEvaluators;

  bool balancable(const Literal* lit);
  bool balance(const Literal* lit,const Literal*& res);
  
  // take AplusB, A and C and let result=C-B, AplusB might actually be BplusA
  bool balancePlus(Interpretation plus, Interpretation unaryMinus, const Term* AplusB, TermList A, TermList C, TermList& result);

  // take AmultiplyB, A and C and let result=C/B if B!=0, AmultiplyB might actually be BmultiplyA
  // rat and real versions only
  // note when using this we might need to add a side condition that B is positive if this is under lesseq, or B is negative if we switch the polarity
  template<typename ConstantType>
  bool balanceMultiply(Interpretation divide,ConstantType zero,
                       const Term* AmultiplyB, TermList A, TermList C, TermList& result,
                       bool& swap);

  bool balanceIntegerMultiply(const Term* AmultiplyB, TermList A, TermList C, TermList& result, bool& swap);

  // take AoverB, A and C and let result=C*B, AoverB must be that way round
  // ignore the case of BoverA for now
  // rat and real versions only
  // like above, need to consider polairty of B
  bool balanceDivide(Interpretation multiply, const Term* AmultiplyB, TermList A, TermList C, TermList& result, bool& swap);
  
private:
  template<class Fn>
  Evaluator* getEvaluator(unsigned func, DArray<Evaluator*>& evaluators, Fn canEval);
  /** records in the terms themselves that we have nothing to do on them, @see the constructor */
  void rememberEvalNormalForm(const Term* t);
  const bool _normalize;
  const bool _cacheNormalForms;
};

}
#endif // __InterpretedLiteralEvaluator__
