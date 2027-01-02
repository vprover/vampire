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
#include "Kernel/Problem.hpp"
#include "Kernel/Signature.hpp"
#include "Kernel/SortHelper.hpp"
#include "Lib/Environment.hpp"
#include "Shell/Property.hpp"

using namespace Kernel;

TEST_FUN(addUnits_counts_only_incoming_units_when_property_cached)
{
  Problem problem;

  auto* c1 = Clause::fromLiterals({}, FromInput(GoalAffinity::AXIOM));
  auto* c2 = Clause::fromLiterals({}, FromInput(GoalAffinity::AXIOM));
  auto* c3 = Clause::fromLiterals({}, FromInput(GoalAffinity::AXIOM));
  auto* c4 = Clause::fromLiterals({}, FromInput(GoalAffinity::AXIOM));

  problem.addUnits(new UnitList(c1));
  ASS_EQ(problem.getProperty()->clauses(), 1u);

  // Adding while the Property cache is valid must only count the newly added units.
  problem.addUnits(new UnitList(c2));
  ASS_EQ(problem.getProperty()->clauses(), 2u);

  // Multi-unit addition with a valid Property cache must also count each incoming unit once.
  UnitList* batch = new UnitList(c3, new UnitList(c4));
  problem.addUnits(batch);
  ASS_EQ(problem.getProperty()->clauses(), 4u);

  unsigned actualUnits = 0;
  UnitList::Iterator uit(problem.units());
  while (uit.hasNext()) {
    uit.next();
    ++actualUnits;
  }
  ASS_EQ(actualUnits, 4u);

  // Incremental Property must match a fresh scan over the same unit list.
  problem.invalidateProperty();
  ASS_EQ(problem.getProperty()->clauses(), 4u);

  UnitList::destroy(problem.units());
  problem.units() = nullptr;
  c1->destroy();
  c2->destroy();
  c3->destroy();
  c4->destroy();
}

TEST_FUN(addUnits_preserves_essentially_bsr_monotonicity)
{
  auto pType = OperatorType::getPredicateType({ AtomicSort::defaultSort(), AtomicSort::defaultSort() });
  auto qType = OperatorType::getPredicateType({ AtomicSort::defaultSort() });
  unsigned p = env.signature->addPredicate("problem_bsr_p", pType)->number();
  unsigned q = env.signature->addPredicate("problem_bsr_q", qType)->number();

  // Non-BSR formula: ![X]: (q(X) | ?[Y]: p(X, Y)), with max function arity 0.
  auto makeNonBsrFormula = [&]() {
    return new QuantifiedFormula(
      FORALL,
      new VSList(std::make_pair(0u, AtomicSort::defaultSort())),
      new JunctionFormula(
        OR,
        new FormulaList(
          new AtomicFormula(Literal::create(q, true, { TermList::var(0) })),
          new FormulaList(
            new QuantifiedFormula(
              EXISTS,
              new VSList(std::make_pair(1u, AtomicSort::defaultSort())),
              new AtomicFormula(Literal::create(p, true, { TermList::var(0), TermList::var(1) }))
            )
          )
        )
      )
    );
  };

  // BSR formula: ?[X]: ![Y]: p(X, Y), with max function arity 0.
  auto makeBsrFormula = [&]() {
    return new QuantifiedFormula(
      EXISTS,
      new VSList(std::make_pair(0u, AtomicSort::defaultSort())),
      new QuantifiedFormula(
        FORALL,
        new VSList(std::make_pair(1u, AtomicSort::defaultSort())),
        new AtomicFormula(Literal::create(p, true, { TermList::var(0), TermList::var(1) }))
      )
    );
  };

  // Case 1: start non-BSR, then add a BSR formula -> must stay non-BSR.
  {
    Problem problem;
    auto* f1 = makeNonBsrFormula();
    auto* f2 = makeBsrFormula();
    auto* u1 = new FormulaUnit(f1, FromInput(GoalAffinity::AXIOM));
    auto* u2 = new FormulaUnit(f2, FromInput(GoalAffinity::AXIOM));

    problem.addUnits(new UnitList(u1));
    ASS(!problem.getProperty()->hasProp(Property::PR_ESSENTIALLY_BSR));

    problem.addUnits(new UnitList(u2));
    ASS(!problem.getProperty()->hasProp(Property::PR_ESSENTIALLY_BSR));

    UnitList::destroy(problem.units());
    problem.units() = nullptr;
    f1->destroy();
    f2->destroy();
    u1->destroy();
    u2->destroy();
  }

  // Case 2: start BSR, add a non-BSR formula (drops BSR), then add another BSR formula -> must stay non-BSR.
  {
    Problem problem;
    auto* f1 = makeBsrFormula();
    auto* f2 = makeNonBsrFormula();
    auto* f3 = makeBsrFormula();
    auto* u1 = new FormulaUnit(f1, FromInput(GoalAffinity::AXIOM));
    auto* u2 = new FormulaUnit(f2, FromInput(GoalAffinity::AXIOM));
    auto* u3 = new FormulaUnit(f3, FromInput(GoalAffinity::AXIOM));

    problem.addUnits(new UnitList(u1));
    ASS(problem.getProperty()->hasProp(Property::PR_ESSENTIALLY_BSR));

    problem.addUnits(new UnitList(u2));
    ASS(!problem.getProperty()->hasProp(Property::PR_ESSENTIALLY_BSR));

    problem.addUnits(new UnitList(u3));
    ASS(!problem.getProperty()->hasProp(Property::PR_ESSENTIALLY_BSR));

    UnitList::destroy(problem.units());
    problem.units() = nullptr;
    f1->destroy();
    f2->destroy();
    f3->destroy();
    u1->destroy();
    u2->destroy();
    u3->destroy();
  }
}
