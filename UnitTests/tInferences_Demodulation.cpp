/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#include "Test/SyntaxSugar.hpp"
#include "Inferences/ForwardDemodulation.hpp"
#include "Inferences/BackwardDemodulation.hpp"

#include "Test/FwdBwdSimplificationTester.hpp"

using namespace std;
using namespace Kernel;
using namespace Inferences;
using namespace Test;

/**
 * NECESSARY: We need to tell the tester which syntax sugar to import for creating terms & clauses.
 * See Test/SyntaxSugar.hpp for which kinds of syntax sugar are available
 */
#define MY_SYNTAX_SUGAR                                                                                       \
  DECL_DEFAULT_VARS                                                                                           \
  DECL_DEFAULT_SORT_VARS                                                                                      \
  DECL_VAR(u, 3)                                                                                              \
  DECL_SORT(s)                                                                                                \
  DECL_SORT(s2)                                                                                               \
  DECL_LEFT_FUNC(left, {s}, s)                                                                                \
  DECL_RIGHT_FUNC(right, {s}, s)                                                                              \
  DECL_POLY_CONST(h, 1, alpha)                                                                                \
  DECL_FUNC(f, {s, s}, s)                                                                                     \
  DECL_FUNC(g, {s}, s)                                                                                        \
  DECL_CONST(f_, arrow({s, s}, s))                                                                            \
  DECL_CONST(g_, arrow(s, s))                                                                                 \
  DECL_DE_BRUIJN_INDEX(db0, 0, s)                                                                             \
  DECL_CONST(a, s)                                                                                            \
  DECL_CONST(b, s)                                                                                            \
  DECL_CONST(c, s2)                                                                                           \
  DECL_PRED (p, {s})                                                                                          \
  DECL_PRED (q, {s})

namespace {

// TODO add tests for higher-order case too
inline auto tester() {
  return FwdBwdSimplification::TestCase<ForwardDemodulation<false>, BackwardDemodulation<false>>()
    .options({ { "term_ordering", "lpo" } }); // use LPO as KBO fails due to caching things in terms
}

// demodulation with preordered equation
TEST_SIMPLIFICATION(test01,
  tester()
    .simplifyWith({ clause({ f(x,y) == x }) })
    .toSimplify({ clause({ ~p(f(a,b)) }) })
    .expected({ clause({ ~p(a) }) })
)

// demodulation with postordered equation
TEST_SIMPLIFICATION(test02,
  tester()
    .simplifyWith({ clause({ f(x,y) == f(y,x) }) })
    .toSimplify({ clause({ ~p(f(b,a)) }) })
    .expected({ clause({ ~p(f(a,b)) }) })
)

// demodulation fails with postordered equation
TEST_SIMPLIFICATION(test03,
  tester()
    .simplifyWith({ clause({ f(x,y) == f(y,x) }) })
    .toSimplify({ clause({ ~p(f(a,b)) }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
)

// encompassment demodulation
TEST_SIMPLIFICATION(test04,
  tester()
    .simplifyWith({ clause({ f(x,y) == f(y,x) }) })
    .toSimplify({ clause({ f(b,a) == a }) })
    .expected({ clause({ f(a,b) == a }) })
)

// encompassment demodulation fails due to equation being equally general and demodulator being bigger
TEST_SIMPLIFICATION(test05,
  tester()
    .simplifyWith({ clause({ f(b,a) == f(a,b) }) })
    .toSimplify({ clause({ f(b,a) == a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
)

// drc=ordering fails due to other side being smaller than the terms we demodulate into
TEST_SIMPLIFICATION(test06,
  tester()
    .simplifyWith({ clause({ f(a,b) == a }) })
    .toSimplify({ clause({ f(a,b) == b }) })
    .expected({ clause({ a == b }) })
    .options({ { "term_ordering", "lpo" }, { "demodulation_redundancy_check", "ordering" } });
)

// drc=ordering fails due to other side being smaller than the terms we demodulate into
TEST_SIMPLIFICATION(test07,
  tester()
    .simplifyWith({ clause({ f(x,y) == f(y,x) }) })
    .toSimplify({ clause({ f(b,a) == a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
    .options({ { "term_ordering", "lpo" }, { "demodulation_redundancy_check", "ordering" } });
)

// drc=ordering does not care about ordering of equations
TEST_SIMPLIFICATION(test08,
  tester()
    .simplifyWith({ clause({ f(b,a) == f(a,b) }) })
    .toSimplify({ clause({ f(b,a) == a }) })
    .expected({ clause({ f(a,b) == a }) })
    .options({ { "term_ordering", "lpo" }, { "demodulation_redundancy_check", "off" } });
)

// non-preordered equation is not used with bd/fd=preordered
TEST_SIMPLIFICATION(test09,
  tester()
    .simplifyWith({ clause({ f(x,y) == f(y,x) }) })
    .toSimplify({ clause({ p(f(b,a)) }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
    .options({ { "term_ordering", "lpo" }, { "backward_demodulation", "preordered" }, { "forward_demodulation", "preordered" } });
)

// TODO this should be a simplification, but maybe not worth checking,
// otherwise I'm not sure if we should even handle variable equations
//
// demodulation with variable equality
TEST_SIMPLIFICATION(test10,
  tester()
    .simplifyWith({ clause({ TermSugar(TermList::var(0), s) == y }) })
    .toSimplify({ clause({ f(b,a) == a }) })
    // .expected({ clause({ x == a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
)

// demodulation of the smaller side of an equation
TEST_SIMPLIFICATION(test11,
  tester()
    .simplifyWith({ clause({ f(b,a) == f(a,b) }) })
    .toSimplify({ clause({ g(f(x,b)) == f(b,a) }) })
    .expected({ clause({ g(f(x,b)) == f(a,b) }) })
)

// demodulation results in equational tautology
TEST_SIMPLIFICATION(test12,
  tester()
    .simplifyWith({ clause({ f(b,a) == f(a,b) }) })
    .toSimplify({ clause({ g(f(b,a)) == g(f(a,b)) }) })
    .expected({ /* nothing */ })
    .justifications({ clause({ f(b,a) == f(a,b) }) })
)

// demodulation into non-unit clause
TEST_SIMPLIFICATION(test13,
  tester()
    .simplifyWith({ clause({ f(b,a) == f(a,b) }) })
    .toSimplify({ clause({ f(b,a) == a, ~p(x) }) })
    .expected({ clause({ f(a,b) == a, ~p(x) }) })
)

// no demodulation due to different colors
TEST_SIMPLIFICATION(test14,
  tester()
    .simplifyWith({ clause({ f(x,y) == left(y) }) })
    .toSimplify({ clause({ g(f(a,b)) == right(a) }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
)

// demodulation with colors
TEST_SIMPLIFICATION(test15,
  tester()
    .simplifyWith({ clause({ f(x,y) == left(y) }) })
    .toSimplify({ clause({ g(f(a,b)) == left(a) }) })
    .expected({ clause({ g(left(b)) == left(a) }) })
)

// demodulation with variable equality
TEST_SIMPLIFICATION(test16,
  tester()
    .simplifyWith({ clause({ TermSugar(TermList::var(0), s) == b }) })
    .toSimplify({ clause({ f(b,a) != a }) })
    .expected({ clause({ b != a }) })
)

TEST_SIMPLIFICATION(test17,
  tester()
    .simplifyWith({ clause({ x == h(y) }) })
    .toSimplify({ clause({ f(f(b,a),a) != a }) })
    .expected({ clause({ h(s) != a }) })
)

TEST_SIMPLIFICATION(test18,
  tester()
    .simplifyWith({ clause({ y == h(x) }) })
    .toSimplify({ clause({ f(f(b,a),a) != a }) })
    .expected({ clause({ h(s) != a }) })
)

TEST_SIMPLIFICATION(test19,
  tester()
    .simplifyWith({ clause({ x == c }) })
    .toSimplify({ clause({ f(f(b,a),a) != a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ })
)

// encompassment does not work with equally general but incomparable equations
TEST_SIMPLIFICATION(test20,
  tester()
    .simplifyWith({ clause({ g(f(x,y)) == f(x,y) }) })
    .toSimplify({ clause({ g(f(x,y)) == f(y,x) }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// labeled demodulates equally general but incomparable equation
TEST_SIMPLIFICATION(test21,
  tester()
    .simplifyWith({ clause({ g(f(x,y)) == f(x,y) }) })
    .toSimplify({ clause({ g(f(x,y)) == f(y,x) }) })
    .expected({ clause({ f(x,y) == f(y,x) }) })
    .options({ { "term_ordering", "lpo" }, { "demodulation_redundancy_check", "labeled" } });
)

TEST_SIMPLIFICATION(test22,
  tester()
    .simplifyWith({ clause({ f(a,b) == a }) })
    .toSimplify({ clause({ f(a,b) != a }) })
    .expected({ clause({ a != a }) })
    .options({ { "term_ordering", "lpo" }, { "demodulation_redundancy_check", "ordering" } });
)

inline auto testerHOL() {
  env.setHigherOrder(true);
  return FwdBwdSimplification::TestCase<ForwardDemodulation<true>, BackwardDemodulation<true>>()
    .options({ { "term_ordering", "lpo" } }); // use LPO as KBO fails due to caching things in terms
}

// demodulation inside lambdas when no term with free DB index is bound
TEST_SIMPLIFICATION(test_hol1,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, {x,y}) == x }) })
    .toSimplify({ clause({ lam(s, ap(f_, {a,b})) == g_ }) })
    .expected({ clause({ lam(s, a) == g_ }) })
)

// demodulation inside lambdas with free DB index bound does not happen
TEST_SIMPLIFICATION(test_hol2,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, {x,y}) == x }) })
    .toSimplify({ clause({ lam(s, ap(f_, {db0,b})) == g_ }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// demodulation inside lambdas inside term with free DB index
TEST_SIMPLIFICATION(test_hol3,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, {a,b}) == a }) })
    .toSimplify({ clause({ lam(s, ap(g_, ap(f_, {db0, ap(f_, {a,b})}))) == g_ }) })
    .expected({ clause({ lam(s, ap(g_, ap(f_, {db0, a}))) == g_ }) })
)

// demodulation into lambda happens with bound DB index
TEST_SIMPLIFICATION(test_hol4,
  testerHOL()
    .simplifyWith({ clause({ lam(s, db0) == g_ }) })
    .toSimplify({ clause({ lam(s, db0) != ap(f_, a) }) })
    .expected({ clause({ g_ != ap(f_, a) }) })
)

// demodulation into lambda does not happen with bound DB index
TEST_SIMPLIFICATION(test_hol5,
  testerHOL()
    .simplifyWith({ clause({ lam(s, x.sort(s)) == g_ }) })
    .toSimplify({ clause({ lam(s, db0) != ap(f_, a) }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// ---------------------------------------------------------------------------
// A. Applied-variable patterns: variable heads, binding to full terms
// ---------------------------------------------------------------------------

// y := f_ (a constant head); full application, no leftover
TEST_SIMPLIFICATION(test_hol_match_flex_const,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {a, x}) == x }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, b})) != a }) })
    .expected({ clause({ ap(g_, b) != a }) });
)

// y := (u a): a flex-headed *prefix* of the target is bound to the pattern variable
// (right-aligned binding: y takes the leading arguments of `u a b`, the pattern consumes `b`)
TEST_SIMPLIFICATION(test_hol_match_flex_binds_flex_prefix,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow(s, s)), b) == b }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s, s}, s)), {a, b}) != a }) })
    .expected({ clause({ b != a }) });
)

// pattern variable inside an argument position; y := (f_ a), x := b
TEST_SIMPLIFICATION(test_hol_match_flex_in_argument,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, ap(y.sort(arrow(s, s)), x)) == ap(y.sort(arrow(s, s)), x) }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, b})) != a }) })
    .expected({ clause({ ap(f_, {a, b}) != a }) });
)

// ---------------------------------------------------------------------------
// B. Non-linear patterns (consistency of repeated variables)
// ---------------------------------------------------------------------------

// x occurs twice: both occurrences bind to `a`
TEST_SIMPLIFICATION(test_hol_match_nonlinear_ok,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {x, x}) == x }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, a})) != b }) })
    .expected({ clause({ ap(g_, a) != b }) });
)

// x would need to be both `a` and `b`
TEST_SIMPLIFICATION(test_hol_match_nonlinear_fail,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {x, x}) == x }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, b})) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// the *head* variable y occurs twice: both occurrences must be bound to f_
TEST_SIMPLIFICATION(test_hol_match_repeated_flex_head_ok,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow({s, s}, s)), {a, ap(y.sort(arrow({s, s}, s)), {a, b})}) == b }) })
    .toSimplify({ clause({ ap(f_, {a, ap(f_, {a, b})}) != a }) })
    .expected({ clause({ b != a }) });
)

// second occurrence has a different head (variable u instead of f_): must not match
TEST_SIMPLIFICATION(test_hol_match_repeated_flex_head_fail,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow({s, s}, s)), {a, ap(y.sort(arrow({s, s}, s)), {a, b})}) == b }) })
    .toSimplify({ clause({ ap(f_, {a, ap(u.sort(arrow({s, s}, s)), {a, b})}) != a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// ---------------------------------------------------------------------------
// C. Negative cases: types and arity
// ---------------------------------------------------------------------------

// pattern variable y : s -> s -> s cannot bind u : s2 -> s -> s
// (and x : s cannot bind c : s2)
TEST_SIMPLIFICATION(test_hol_match_sort_mismatch,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {x, z}) == z }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s2, s}, s)), {c, b}) != a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// pattern applies its head to two arguments; the target has only one (g_ a)
TEST_SIMPLIFICATION(test_hol_match_too_few_args,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {a, b}) == b }) })
    .toSimplify({ clause({ ap(g_, a) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// ---------------------------------------------------------------------------
// D. Polymorphic patterns (check the poly-constant syntax, see notes)
// ---------------------------------------------------------------------------

// y : alpha -> alpha -> alpha with alpha := s
TEST_SIMPLIFICATION(test_hol_match_poly_head,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow({alpha, alpha}, alpha)), {x.sort(alpha), x.sort(alpha)}) == x.sort(alpha) }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, a})) != b }) })
    .expected({ clause({ ap(g_, a) != b }) });
)

// the target head is itself a polymorphic constant instance h<s -> s -> s>
TEST_SIMPLIFICATION(test_hol_match_poly_target,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {x, x}) == x }) })
    .toSimplify({ clause({ ap(h(arrow({s, s}, s)), {a, a}) != b }) })
    .expected({ clause({ a != b }) });
)

// ---------------------------------------------------------------------------
// E. Prefix rewriting (expected behaviour for a prefix-aware demodulator)
// ---------------------------------------------------------------------------
// Note: Vampire should not perform prefix rewriting, due to ArgCong

// lhs `f_ a` is a proper prefix of `f_ a b`; leftover argument b is reattached
TEST_SIMPLIFICATION(test_hol_prefix_leftover,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, a) == g_ }) })
    .toSimplify({ clause({ ap(f_, {a, b}) != a }) })
    // .expected({ clause({ ap(g_, b) != a }) });
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// no leftover: the instance of `f_ a` is an entire (function-typed) side
TEST_SIMPLIFICATION(test_hol_prefix_no_leftover,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, a) == g_ }) })
    .toSimplify({ clause({ ap(f_, a) != ap(f_, b) }) })
    .expected({ clause({ g_ != ap(f_, b) }) });
)

// prefix redex under a context
TEST_SIMPLIFICATION(test_hol_prefix_under_context,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, a) == g_ }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, b})) != a }) })
    // .expected({ clause({ ap(g_, ap(g_, b)) != a }) });
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// flex-headed *pattern* matching a prefix: y := f_, leftover b
TEST_SIMPLIFICATION(test_hol_prefix_flex_pattern,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), a) == g_ }) })
    .toSimplify({ clause({ ap(f_, {a, b}) != a }) })
    // .expected({ clause({ ap(g_, b) != a }) });
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// same, but the target head is a variable: y := u, leftover b
TEST_SIMPLIFICATION(test_hol_prefix_flex_pattern_flex_target,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), a) == g_ }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s, s}, s)), {a, b}) != a }) })
    // .expected({ clause({ ap(g_, b) != a }) });
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// one direction only: lhs `f_ a b` is longer than the target `f_ a`
TEST_SIMPLIFICATION(test_hol_prefix_pattern_longer_than_target,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, {a, b}) == a }) })
    .toSimplify({ clause({ ap(f_, a) != g_ }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// ---------------------------------------------------------------------------
// A. Flex-headed redex: the rule's lhs has a variable head and matches a
//    flex-headed target subterm (rule's y := target's u)
// ---------------------------------------------------------------------------

// y := u (a *target* variable), x := b
TEST_SIMPLIFICATION(test_hol_flex_target_basic,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {a, x}) == x }) })
    .toSimplify({ clause({ ap(g_, ap(u.sort(arrow({s, s}, s)), {a, b})) != a }) })
    .expected({ clause({ ap(g_, b) != a }) });
)

// prefix match: `y a` matches the prefix `u a` of `u a b b`, y := u, leftover [b, b]
TEST_SIMPLIFICATION(test_hol_flex_target_prefix_two_leftovers,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s, s}, s)), a) == f_ }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s, s, s}, s)), {a, b, b}) != a }) })
    // .expected({ clause({ ap(f_, {b, b}) != a }) });
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// whole-term match with right-aligned binding: y := (u a), x := b
TEST_SIMPLIFICATION(test_hol_flex_target_binds_flex_prefix,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow(s, s)), b) == b }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s, s}, s)), {a, b}) != a }) })
    .expected({ clause({ b != a }) });
)

// ---------------------------------------------------------------------------
// B. Constant-headed rules must NOT match flex-headed targets
// ---------------------------------------------------------------------------

// `g_ x` cannot match `u a`: u is rigid during matching
TEST_SIMPLIFICATION(test_hol_flex_target_const_rule_no_match,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, x) == x }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), a) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// `f_ a` is a partial application; `u a` has a variable head, `f_ b` has the wrong argument
TEST_SIMPLIFICATION(test_hol_flex_target_const_prefix_rule_no_match,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, a) == g_ }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s, s}, s)), a) != ap(f_, b) }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// pattern spine `y a x` has 2 arguments, target `u a` only 1
TEST_SIMPLIFICATION(test_hol_flex_target_too_few_args,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {a, x}) == x }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), a) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// pattern `y a` (1 argument) vs target `u` (no arguments), both of sort s.
// There is no way to split `u` into a head and an argument, so matching must fail.
TEST_SIMPLIFICATION(test_hol_flex_pattern_vs_simple_var,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, ap(y.sort(arrow(s, s)), a)) == a }) })
    .toSimplify({ clause({ ap(g_, u.sort(s)) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// pattern `y a b` (2 arguments) vs target `u a` (1 argument): the pattern has
// more arguments than the target, so no prefix of the target can match
TEST_SIMPLIFICATION(test_hol_flex_pattern_more_args_than_flex_target,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow({s, s}, s)), {a, b}) == a }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), a) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// control (opposite direction): a bare *variable in the pattern* does match a
// bare variable in the target
TEST_SIMPLIFICATION(test_hol_simple_var_pattern_vs_simple_var,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, x) == x }) })
    .toSimplify({ clause({ ap(g_, u.sort(s)) != b }) })
    .expected({ clause({ u.sort(s) != b }) })
)

// ---------------------------------------------------------------------------
// C. Rewriting inside the arguments of flex-headed terms (the head stays)
// ---------------------------------------------------------------------------

TEST_SIMPLIFICATION(test_hol_flex_context_one_arg,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, x) == x }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), ap(g_, a)) != b }) })
    .expected({ clause({ ap(u.sort(arrow(s, s)), a) != b }) });
)

TEST_SIMPLIFICATION(test_hol_flex_context_second_arg,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, x) == x }) })
    .toSimplify({ clause({ ap(u.sort(arrow({s, s}, s)), {a, ap(g_, b)}) != a }) })
    .expected({ clause({ ap(u.sort(arrow({s, s}, s)), {a, b}) != a }) });
)

// two nested flex heads
TEST_SIMPLIFICATION(test_hol_flex_context_nested_flex,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, x) == x }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), ap(z.sort(arrow(s, s)), ap(g_, a))) != b }) })
    .expected({ clause({ ap(u.sort(arrow(s, s)), ap(z.sort(arrow(s, s)), a)) != b }) });
)

// the rule variable binds a flex-headed term
TEST_SIMPLIFICATION(test_hol_flex_context_var_binds_flex_term,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, x) == x }) })
    .toSimplify({ clause({ ap(g_, ap(u.sort(arrow(s, s)), a)) != b }) })
    .expected({ clause({ ap(u.sort(arrow(s, s)), a) != b }) });
)

// prefix redex (f_ a) under a flex head; leftover b is reattached
TEST_SIMPLIFICATION(test_hol_flex_context_prefix_redex,
  testerHOL()
    .simplifyWith({ clause({ ap(f_, a) == g_ }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), ap(f_, {a, b})) != a }) })
    // .expected({ clause({ ap(u.sort(arrow(s, s)), ap(g_, b)) != a }) });
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// ---------------------------------------------------------------------------
// D. Repeated head variables (non-linear flex heads)
// ---------------------------------------------------------------------------

// y occurs twice as a head; both occurrences match u
TEST_SIMPLIFICATION(test_hol_flex_nonlinear_head_ok,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow(s, s)), ap(y.sort(arrow(s, s)), x)) == ap(y.sort(arrow(s, s)), x) }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), ap(u.sort(arrow(s, s)), a)) != b }) })
    .expected({ clause({ ap(u.sort(arrow(s, s)), a) != b }) });
)

// the second head is a different target variable (z), so y can't be both
TEST_SIMPLIFICATION(test_hol_flex_nonlinear_head_fail,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow(s, s)), ap(y.sort(arrow(s, s)), x)) == ap(y.sort(arrow(s, s)), x) }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), ap(z.sort(arrow(s, s)), a)) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// the same head variable is used with arity 2 in two places
TEST_SIMPLIFICATION(test_hol_flex_nonlinear_head_arity2_ok,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow({s, s}, s)), {a,
           ap(y.sort(arrow({s, s}, s)), {b, a})}) == a }) })
    .toSimplify({ clause({
        ap(u.sort(arrow({s, s}, s)), {a,
           ap(u.sort(arrow({s, s}, s)), {b, a})}) != b }) })
    .expected({ clause({ a != b }) });
)

TEST_SIMPLIFICATION(test_hol_flex_nonlinear_head_arity2_fail,
  testerHOL()
    .simplifyWith({ clause({
        ap(y.sort(arrow({s, s}, s)), {a,
           ap(y.sort(arrow({s, s}, s)), {b, a})}) == a }) })
    .toSimplify({ clause({
        ap(u.sort(arrow({s, s}, s)), {a,
           ap(z.sort(arrow({s, s}, s)), {b, a})}) != b }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// ---------------------------------------------------------------------------
// E. A rule variable bound to a flex-headed *partial application*, then
//    instantiated in the rhs. The expected clause must be the same (shared)
//    term as `u a b`, so this exercises re-flattening / normal form.
// ---------------------------------------------------------------------------

// y := (u a), x := b ; rhs `y x` must come out as `u a b`
TEST_SIMPLIFICATION(test_hol_flex_rhs_reflatten_flex_prefix,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, ap(y.sort(arrow(s, s)), x)) == ap(y.sort(arrow(s, s)), x) }) })
    .toSimplify({ clause({ ap(g_, ap(u.sort(arrow({s, s}, s)), {a, b})) != a }) })
    .expected({ clause({ ap(u.sort(arrow({s, s}, s)), {a, b}) != a }) });
)

// same, y := (u a a) for a ternary flex head
TEST_SIMPLIFICATION(test_hol_flex_rhs_reflatten_longer_prefix,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, ap(y.sort(arrow(s, s)), x)) == ap(y.sort(arrow(s, s)), x) }) })
    .toSimplify({ clause({ ap(g_, ap(u.sort(arrow({s, s, s}, s)), {a, a, b})) != a }) })
    .expected({ clause({ ap(u.sort(arrow({s, s, s}, s)), {a, a, b}) != a }) });
)

// control: y := (f_ a), constant head; the result is the ordinary spine f_ a b
TEST_SIMPLIFICATION(test_hol_flex_rhs_reflatten_const_prefix,
  testerHOL()
    .simplifyWith({ clause({ ap(g_, ap(y.sort(arrow(s, s)), x)) == ap(y.sort(arrow(s, s)), x) }) })
    .toSimplify({ clause({ ap(g_, ap(f_, {a, b})) != a }) })
    .expected({ clause({ ap(f_, {a, b}) != a }) });
)

// ---------------------------------------------------------------------------
// F. Types of flex heads
// ---------------------------------------------------------------------------

// y : s -> s cannot match u : s2 -> s
TEST_SIMPLIFICATION(test_hol_flex_sort_mismatch,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow(s, s)), x) == x }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s2, s)), c) != a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

// polymorphic y : alpha -> alpha, alpha := s
TEST_SIMPLIFICATION(test_hol_flex_poly_ok,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow(alpha, alpha)), x.sort(alpha)) == x.sort(alpha) }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s, s)), a) != b }) })
    .expected({ clause({ a != b }) });
)

// u : s2 -> s would need alpha = s2 (domain) and alpha = s (codomain)
TEST_SIMPLIFICATION(test_hol_flex_poly_sort_clash,
  testerHOL()
    .simplifyWith({ clause({ ap(y.sort(arrow(alpha, alpha)), x.sort(alpha)) == x.sort(alpha) }) })
    .toSimplify({ clause({ ap(u.sort(arrow(s2, s)), c) != a }) })
    .expected({ /* nothing */ })
    .justifications({ /* nothing */ });
)

}
