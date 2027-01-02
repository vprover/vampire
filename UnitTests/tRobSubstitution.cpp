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
#include "Test/SyntaxSugar.hpp"
#include "Kernel/RobSubstitution.hpp"

using namespace Kernel;

void check(TermList t1, TermList t2) {
  RobSubstitution subs;
  ASS(subs.match(t1, 0, t2, 1))
}

TEST_FUN(test_match1) {
  DECL_DEFAULT_VARS
  DECL_SORT(s);
  DECL_FUNC(f, {s, s}, s);
  DECL_CONST(a, s)
  DECL_CONST(b, s)
  check(f(f(a, y), f(x, b)), f(f(a,b),f(a,b)));

}

TEST_FUN(applyReusesOutputVariablesUntilBacktracking) {
  DECL_DEFAULT_VARS
  DECL_SORT(s)
  DECL_FUNC(f, {s, s}, s)
  RobSubstitution subs;
  BacktrackData bd;
  subs.bdRecord(bd);
  ASS_EQ(subs.apply(TermList(f(z, z)), 0), TermList(f(x, x)))
  ASS_EQ(subs.apply(TermList(z), 0), TermList(x))
  ASS_EQ(subs.apply(TermList(z), 1), TermList(y))
  ASS_EQ(subs.apply(TermList(f(z, z)), 0), TermList(f(x, x)))
  subs.bdDone();
  bd.backtrack();

  // Visit the banks in reverse order. The old result for f(z, z) is now stale.
  ASS_EQ(subs.apply(TermList(z), 1), TermList(x))
  ASS_EQ(subs.apply(TermList(f(z, z)), 0), TermList(f(y, y)))
}

TEST_FUN(applyReflectsBindingsAndTheirRemoval) {
  DECL_DEFAULT_VARS
  DECL_SORT(s)
  DECL_FUNC(f, {s}, s)
  DECL_CONST(a, s)
  RobSubstitution subs;
  BacktrackData bd;
  ASS_EQ(subs.apply(TermList(f(z)), 0), TermList(f(x)))
  subs.bdRecord(bd);
  ALWAYS(subs.unify(z, 0, f(a), 1))
  ASS_EQ(subs.apply(TermList(z), 0), TermList(f(a)))
  ASS_EQ(subs.apply(TermList(f(z)), 0), TermList(f(f(a))))
  subs.bdDone();
  bd.backtrack();
  ASS_EQ(subs.apply(TermList(f(z)), 0), TermList(f(x)))
}

TEST_FUN(applyRevisitsNonSharedTerms) {
  DECL_DEFAULT_VARS
  DECL_SORT(s)
  DECL_FUNC(f, {s}, s)
  RobSubstitution subs;
  auto* tmp = const_cast<Term*>(Term::cloneNonShared(TermList(f(z)).term()));
  ASS_EQ(subs.apply(TermList(tmp), 0), TermList(f(x)))
  *tmp->nthArgument(0) = TermList(y);
  ASS_EQ(subs.apply(TermList(tmp), 0), TermList(f(y)))
  tmp->destroyNonShared();
}

/*
 * Syntactic unification inside lambda bodies (what -uwa off relies on in higher-order logic).
 * Lambdas are decomposed like any other term, but an ordinary variable must never be bound to a
 * term with a loose de Bruijn index: it stands for a term outside the binder.
 */

#define HOL_SUGAR                                \
  DECL_SORT(srt)                                 \
  DECL_VAR_SORTED(x, 0, srt)                     \
  DECL_CONST(a, srt)                             \
  DECL_CONST(f, arrow(srt, srt))           \
  DECL_CONST(f2, arrow({srt, srt}, srt))   \
  DECL_DE_BRUIJN_INDEX(db0, 0, srt)

// ^y. x  =?  ^y. a   with   x -> a
TEST_FUN(unify_under_lambda_constant_body) {
  __ALLOW_UNUSED(HOL_SUGAR)
  RobSubstitution subs;
  ASS(subs.unify(lam(srt, x), 0, lam(srt, a), 1))
  ASS_EQ(subs.apply(TermList(x), 0), TermList(a))
}

// ^y. f x  =?  ^y. f a   with   x -> a
TEST_FUN(unify_under_lambda_rigid_body) {
  __ALLOW_UNUSED(HOL_SUGAR)
  RobSubstitution subs;
  ASS(subs.unify(lam(srt, ap(f, x)), 0, lam(srt, ap(f, a)), 1))
  ASS_EQ(subs.apply(TermList(x), 0), TermList(a))
}

// ^y. f2 y x  =?  ^y. f2 y a   with   x -> a: the bound variable lines up with itself
TEST_FUN(unify_under_lambda_bound_variable_kept) {
  HOL_SUGAR
  RobSubstitution subs;
  ASS(subs.unify(lam(srt, ap(f2, {db0, x})), 0,
                 lam(srt, ap(f2, {db0, a})), 1))
  ASS_EQ(subs.apply(TermList(x), 0), TermList(a))
}

// ^y. x  =?  ^y. y   has no unifier: x cannot capture the bound variable
TEST_FUN(unify_under_lambda_no_escape_bare) {
  HOL_SUGAR
  RobSubstitution subs;
  ASS(!subs.unify(lam(srt, x), 0, lam(srt, db0), 1))
}

// ^y. f x  =?  ^y. f y   has no unifier either
TEST_FUN(unify_under_lambda_no_escape_nested) {
  HOL_SUGAR
  RobSubstitution subs;
  ASS(!subs.unify(lam(srt, ap(f, x)), 0, lam(srt, ap(f, db0)), 1))
}

TEST_FUN(direct_var_map_boundaries_and_backtracking) {
  DECL_SORT(s)
  DECL_CONST(a, s)
  DECL_CONST(b, s)
  DECL_CONST(c, s)
  DECL_CONST(d, s)
  DECL_FUNC(f, {s}, s)

  RobSubstitution subs;
  BacktrackData bd;
  subs.bdRecord(bd);

  // Fast-path boundaries: banks 0..3 and ordinary vars 0..15.
  TermList v15(15, false);
  ASS(subs.unify(v15, 0, TermList(f(a)), 1))
  ASS(subs.unify(TermList::var(0), 3, TermList(f(b)), 1))
  ASS_EQ(subs.apply(v15, 0), TermList(f(a)))
  ASS_EQ(subs.apply(TermList::var(0), 3), TermList(f(b)))
  ASS(!subs.isUnbound(VarSpec(v15, 0)))
  ASS(!subs.isUnbound(VarSpec(TermList::var(0), 3)))

  // Overflow ordinary vars (>= 16) and overflow banks (>= 4).
  TermList v16(16, false);
  TermList v40(40, false);
  ASS(subs.unify(v16, 0, TermList(f(c)), 1))
  ASS(subs.unify(TermList::var(0), 4, TermList(f(v40)), 5))
  ASS_EQ(subs.apply(v16, 0), TermList(f(c)))
  ASS_EQ(subs.apply(TermList::var(0), 4), TermList(f(TermList::var(0))))
  ASS_EQ(subs.derefBound(TermSpec(TermList::var(0), 4)), TermSpec(TermList(f(v40)), 5))
  ASS(!subs.isUnbound(VarSpec(v16, 0)))

  // Cross fast -> overflow chain and special variables.
  TermList spec0 = TermList::var(0, true);
  ASS(subs.unify(spec0, 0, TermList(v16), 0))
  ASS_EQ(subs.apply(spec0, 0), TermList(f(c)))

  // Copy & move preserve both fast and overflow bindings.
  RobSubstitution copied;
  copied.copy(subs);
  ASS_EQ(copied.apply(v15, 0), TermList(f(a)))
  ASS_EQ(copied.apply(v16, 0), TermList(f(c)))
  ASS_EQ(copied.apply(spec0, 0), TermList(f(c)))

  RobSubstitution moved(std::move(copied));
  ASS_EQ(moved.apply(TermList::var(0), 3), TermList(f(b)))
  ASS_EQ(moved.apply(v16, 0), TermList(f(c)))

  // Backtrack releases both fast and overflow bindings and output vars.
  subs.bdDone();
  bd.backtrack();
  ASS(subs.isUnbound(VarSpec(v15, 0)))
  ASS(subs.isUnbound(VarSpec(v16, 0)))
  ASS(subs.isUnbound(VarSpec(TermList::var(0), 3)))
  ASS(subs.isUnbound(VarSpec(TermList::var(0), 4)))
  ASS(subs.isUnbound(VarSpec(spec0, 0)))

  // Rebinding after reset/backtrack works cleanly.
  ASS(subs.unify(v15, 0, TermList(d), 1))
  ASS(subs.unify(v16, 0, TermList(d), 1))
  ASS_EQ(subs.apply(v15, 0), TermList(d))
  ASS_EQ(subs.apply(v16, 0), TermList(d))
}
