/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */
#include "Debug/Assertion.hpp"
#include "Indexing/TermSubstitutionTree.hpp"
#include "Kernel/UnificationWithAbstraction.hpp"
#include "Shell/Options.hpp"
#include "Test/SyntaxSugar.hpp"
#include "Test/UnitTesting.hpp"

#include <algorithm>
#include <vector>

using namespace Kernel;
using namespace Indexing;

namespace {

using Mode = Shell::Options::UnificationWithAbstraction;
using UwaTermTree = TermSubstitutionTree<TermWithoutValue>;

TypedTermList typed(TermSugar term)
{
  return TypedTermList(term.sugaredExpr(), term.sort());
}

void expectOrdinaryUnifier(Mode mode, TermList left, TermList right)
{
  auto result = AbstractingUnifier::unify(left, 0, right, 1,
                                          AbstractionOracle(mode), false);
  ASS(result);
  ASS(result->constr().isEmpty());
  ASS_EQ(result->subs().apply(left, 0), result->subs().apply(right, 1));
}

void reflexiveIndexMatrix(Mode mode)
{
  NUMBER_SUGAR(Rat)
  DECL_CONST(a, Rat)
  DECL_CONST(b, Rat)
  DECL_FUNC(f, {Rat}, Rat)
  DECL_FUNC(g, {Rat}, Rat)

  const std::vector<TypedTermList> terms = {
    typed(a), typed(b), typed(num(0)), typed(num(1)),
    typed(f(a)), typed(f(num(1))), typed(g(a)), typed(a + num(1))
  };
  for (const auto& term : terms) {
    ASS(term.ground());
    expectOrdinaryUnifier(mode, term, term);
  }

  for (bool reverse : {false, true}) {
    auto inserted = terms;
    if (reverse) {
      std::reverse(inserted.begin(), inserted.end());
    }
    UwaTermTree index;
    for (const auto& term : inserted) {
      index.insert(TermWithoutValue(term));
    }
    for (const auto& query : terms) {
      unsigned exactMatches = 0;
      for (auto qr : iterTraits(index.getUwa(query, mode, false, false))) {
        if (qr.data->term == query) {
          ++exactMatches;
          auto constraints = qr.unifier->computeConstraintLiterals();
          ASS(constraints->isEmpty());
          ASS_EQ(qr.unifier->subs().apply(query, subsTreeQueryBank(0)), query.untyped());
          ASS_EQ(qr.unifier->subs().apply(qr.data->term, subsTreeInternalBank(0)), query.untyped());
        }
      }
      ASS_EQ(exactMatches, 1u);
    }
  }
}

void checkConstrainedPairRetrieved(Mode mode, TypedTermList query, TypedTermList target)
{
  UwaTermTree index;
  index.insert(TermWithoutValue(target));

  unsigned matches = 0;
  for (auto qr : iterTraits(index.getUwa(query, mode, false, false))) {
    if (qr.data->term == target) {
      ++matches;
      auto constraints = qr.unifier->computeConstraintLiterals();
      ASS_EQ(constraints->size(), 1u);
    }
  }
  ASS_EQ(matches, 1u);
}

} // namespace

TEST_FUN(uwa_constant_reflexive_index)
{
  reflexiveIndexMatrix(Mode::OFF);
  reflexiveIndexMatrix(Mode::GROUND);
  reflexiveIndexMatrix(Mode::ALL);
  reflexiveIndexMatrix(Mode::CONSTANT);
}

TEST_FUN(uwa_constant_retrieves_abstractable_pairs)
{
  NUMBER_SUGAR(Rat)
  DECL_CONST(a, Rat)
  DECL_CONST(b, Rat)
  DECL_FUNC(f, {Rat}, Rat)

  // f(1) and a + 1 can both be abstracted against 1 in CONSTANT mode,
  // in either query/index direction.
  checkConstrainedPairRetrieved(Mode::CONSTANT, typed(num(1)), typed(f(num(1))));
  checkConstrainedPairRetrieved(Mode::CONSTANT, typed(f(num(1))), typed(num(1)));
  checkConstrainedPairRetrieved(Mode::CONSTANT, typed(num(1)), typed(a + num(1)));
  checkConstrainedPairRetrieved(Mode::CONSTANT, typed(a + num(1)), typed(num(1)));

  // Distinct uninterpreted 0-arity constants remain disjoint in CONSTANT mode.
  UwaTermTree index;
  index.insert(TermWithoutValue(typed(b)));
  unsigned constMatches = 0;
  for (auto qr : iterTraits(index.getUwa(typed(a), Mode::CONSTANT, false, false))) {
    if (qr.data->term == typed(b)) {
      ++constMatches;
    }
  }
  ASS_EQ(constMatches, 0u);
}
