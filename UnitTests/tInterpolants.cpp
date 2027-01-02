/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#include "Test/UnitTesting.hpp"
#include "Kernel/Clause.hpp"
#include "Kernel/Formula.hpp"
#include "Kernel/FormulaUnit.hpp"
#include "Kernel/Inference.hpp"
#include "Kernel/Signature.hpp"
#include "Lib/Environment.hpp"
#include "Shell/Interpolants.hpp"

using namespace Kernel;

namespace {

Clause* makeUnitPropClause(unsigned pred, bool polarity)
{
  return Clause::fromLiterals(
    { Literal::create(pred, polarity, {}) },
    FromInput(GoalAffinity::AXIOM)
  );
}

} // namespace

TEST_FUN(formulify_refutation_with_input_and_resolution)
{
  unsigned p = env.signature->addPredicate(
    "interp_p", OperatorType::getPredicateType({}))->number();

  Clause* left = makeUnitPropClause(p, true);
  left->setInheritedColor(COLOR_LEFT);
  Clause* right = makeUnitPropClause(p, false);
  right->setInheritedColor(COLOR_RIGHT);
  Clause* refutation = Clause::fromLiterals(
    {},
    GeneratingInference2(InferenceRule::RESOLUTION, left, right)
  );

  Unit* formulified = Shell::Interpolants::formulifyRefutation(refutation);
  ASS(formulified);
  ASS(!formulified->isClause());
  ASS(formulified->inference().rule() == InferenceRule::RESOLUTION);

  auto parents = formulified->getParents();
  ASS(parents.hasNext());
  Unit* p1 = parents.next();
  ASS(parents.hasNext());
  Unit* p2 = parents.next();
  ASS(!parents.hasNext());

  ASS(!p1->isClause());
  ASS(!p2->isClause());
  ASS(p1->inference().rule() == InferenceRule::INPUT);
  ASS(p2->inference().rule() == InferenceRule::INPUT);
  ASS_EQ(p1->inheritedColor(), COLOR_LEFT);
  ASS_EQ(p2->inheritedColor(), COLOR_RIGHT);

  p1->getFormula()->destroy();
  p2->getFormula()->destroy();
  formulified->getFormula()->destroy();
  p1->destroy();
  p2->destroy();
  formulified->destroy();
  refutation->destroy();
  left->destroy();
  right->destroy();
}

TEST_FUN(remove_theory_inferences_with_generating_rule)
{
  unsigned p = env.signature->addPredicate(
    "interp_theory_p", OperatorType::getPredicateType({}))->number();

  Clause* theoryPrem = Clause::fromLiterals(
    {},
    TheoryAxiom(InferenceRule::THA_COMMUTATIVITY)
  );
  theoryPrem->setInheritedColor(COLOR_TRANSPARENT);

  Clause* inputPrem = makeUnitPropClause(p, true);
  inputPrem->setInheritedColor(COLOR_LEFT);

  Clause* mixed = Clause::fromLiterals(
    {},
    GeneratingInference2(InferenceRule::RESOLUTION, theoryPrem, inputPrem)
  );

  Shell::Interpolants().removeTheoryInferences(mixed);

  ASS(mixed->inference().rule() == InferenceRule::RESOLUTION);
  auto parents = mixed->getParents();
  ASS(parents.hasNext());
  ASS_EQ(parents.next(), inputPrem);
  ASS(!parents.hasNext());

  mixed->destroy();
  inputPrem->destroy();
  theoryPrem->destroy();
}

TEST_FUN(remove_theory_inferences_preserves_single_owner_premise)
{
  Unit::onPreprocessingEnd();

  unsigned p = env.signature->addPredicate(
    "interp_sat_p", OperatorType::getPredicateType({}))->number();

  Clause* theoryPrem = Clause::fromLiterals(
    {},
    TheoryAxiom(InferenceRule::THA_COMMUTATIVITY)
  );
  theoryPrem->setInheritedColor(COLOR_TRANSPARENT);

  Clause* inputPrem = makeUnitPropClause(p, true);
  inputPrem->setInheritedColor(COLOR_LEFT);

  Clause* mixed = Clause::fromLiterals(
    {},
    GeneratingInference2(InferenceRule::RESOLUTION, theoryPrem, inputPrem)
  );

  Shell::Interpolants().removeTheoryInferences(mixed);

  ASS(mixed->inference().rule() == InferenceRule::RESOLUTION);
  auto parents = mixed->getParents();
  ASS(parents.hasNext());
  ASS_EQ(parents.next(), inputPrem);
  ASS(!parents.hasNext());

  // mixed owns the sole reference to inputPrem (!isFromPreprocessing(), _refCnt == 1),
  // so destroying mixed also destroys inputPrem cleanly.
  mixed->destroy();
  theoryPrem->destroy();
}
