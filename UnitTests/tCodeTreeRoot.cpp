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
 * @file tCodeTreeRoot.cpp
 *
 * Randomised differential test for the code tree ROOT, written for the
 * partitioned root (CodeTree::_root) but deliberately ignorant of it: it only
 * uses the public index interfaces, so the same binary exercises whichever
 * root form the process was started with.
 *
 * Two independent kinds of evidence come out of every run.
 *
 *   ORACLE. Every retrieval is compared with a reference that shares no code
 *   with the tree: MatchingUtils::matchTerms for terms, the SAT-based
 *   subsumption checker for clauses. A wrong or missing result aborts.
 *
 *   DIGEST. The exact ORDER of results of every retrieval is hashed and
 *   printed as "ROOTDIGEST <test> <hash>". Run the test twice - once as is,
 *   once with JIT_NO_ROOT_TABLE=1 - and the lines must be identical. That is
 *   the property the proof search depends on: demodulation takes the first
 *   usable generalisation, so equal sets in a different order would still
 *   change the search.
 *
 * Add JIT_BUDGET_LIMIT=20000 to either run to push retrievals onto the
 * interpreter: every test is its own process, so in each one the soft code
 * budget (bytes) is crossed a little way in, which exercises the
 * JIT-to-interpreter hand-over, and the rest of that test retrieves
 * interpreted. budget_stops in the JITSTATS line says how many retrievals
 * that was. The digests must not move then either. Do NOT use a tiny value
 * such as 1: the
 * hard budget is twice the soft one, a compile requested from inside JIT code
 * with the hard budget spent bails out with MEMORY_LIMIT_EXCEEDED by design,
 * and with a 1-byte budget that is the very first compile.
 *
 * The workloads are shaped to hit what the root change touches: more head
 * symbols than the table's initial length (so it grows while live), heavy
 * removal (so partitions empty and their slots are reused), complete drains
 * followed by refills (so a logically empty table is reused), queries whose
 * head symbol was never inserted or is beyond the table, and - in a test of
 * its own - variable-rooted entries, which live off the table as the untyped
 * root alternative.
 *
 * NOT covered, on purpose: the empty clause in a clause tree. It is the only
 * thing that could give a CLAUSE tree a root alternative (its code is a bare
 * SUCCESS), but ClauseMatcher::checkCandidate indexes lms[] out of range for
 * a zero-length candidate in either root form, so it was never a supported
 * entry and a test for it fails on the legacy root too. The root alternative
 * chain itself is exercised by the variable-rooted term workloads.
 */

#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <vector>

#include "Test/UnitTesting.hpp"
#include "Test/SyntaxSugar.hpp"

#include "Indexing/CodeTreeInterfaces.hpp"
#include "Indexing/ClauseCodeTree.hpp"
#include "Indexing/CopyPatchJit.hpp"
#include "Kernel/Matcher.hpp"
#include "Kernel/Clause.hpp"
#include "SATSubsumption/SATSubsumptionAndResolution.hpp"

using namespace Test;
using namespace Indexing;
using namespace Kernel;

namespace {

//  Own generator: the digests must be reproducible across processes, so
//  nothing here may depend on Vampire's Random or on its seeding.
struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed * 2654435761ULL + 88172645463325252ULL) {}
  uint32_t next() {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<uint32_t>(s >> 33);
  }
  unsigned below(unsigned n) { return next() % n; }
  bool chance(unsigned pct) { return below(100) < pct; }
};

struct Digest {
  uint64_t h = 1469598103934665603ULL;
  void add(uint64_t v) {
    for (unsigned i = 0; i < 8; i++) { h ^= (v >> (8 * i)) & 0xff; h *= 1099511628211ULL; }
  }
  void sep() { add(0xfffffffffffffff1ULL); }
};

struct Sig {
  TermList srt;
  std::vector<unsigned> funs[3];    // by arity 0..2
  std::vector<unsigned> all;        // every function symbol
  std::vector<unsigned> arity;      // parallel to all
  std::vector<unsigned> preds[3];   // by arity, 1..2 used
};

//  prefix keeps the symbols of one test apart from every other test's, since
//  the signature is process-wide and the tests run in one process.
Sig makeSig(const char* prefix, unsigned nFun, unsigned nPred)
{
  Sig sig;
  sig.srt = TypeConstSugar((std::string(prefix) + "_srt").c_str()).sugaredExpr();
  for (unsigned i = 0; i < nFun; i++) {
    //  Mostly unary and binary, with a floor of constants to terminate terms.
    unsigned ar = (i % 5 == 0) ? 0 : (i % 5 <= 2 ? 1 : 2);
    Stack<TermList> as;
    for (unsigned j = 0; j < ar; j++) { as.push(sig.srt); }
    bool added = false;
    unsigned f = env.signature->addFunction(std::string(prefix) + "_f" + Int::toString(i), ar, added);
    ASS(added);
    env.signature->getFunction(f)->setType(OperatorType::getFunctionType(ar, as.begin(), sig.srt));
    sig.funs[ar].push_back(f);
    sig.all.push_back(f);
    sig.arity.push_back(ar);
  }
  for (unsigned i = 0; i < nPred; i++) {
    unsigned ar = 1 + (i % 2);
    Stack<TermList> as;
    for (unsigned j = 0; j < ar; j++) { as.push(sig.srt); }
    unsigned p = env.signature->addPredicate(std::string(prefix) + "_p" + Int::toString(i), ar);
    env.signature->getPredicate(p)->setType(OperatorType::getPredicateType(ar, as.begin()));
    sig.preds[ar].push_back(p);
  }
  return sig;
}

//  Inner positions draw from a SMALL slice of the signature so that distinct
//  entries share structure below the root and the partitions get real trees
//  with alternatives in them, rather than one straight line each.
TermList genInner(Rng& rng, const Sig& sig, unsigned depth, unsigned nVars)
{
  if (nVars && rng.chance(30)) { return TermList::var(rng.below(nVars)); }
  unsigned ar = depth == 0 ? 0 : rng.below(3);
  const auto& pool = sig.funs[ar];
  unsigned f = pool[rng.below(std::min<unsigned>(pool.size(), 4))];
  TermList args[2];
  for (unsigned i = 0; i < ar; i++) { args[i] = genInner(rng, sig, depth - 1, nVars); }
  return TermList(Term::create(f, ar, args));
}

//  The ROOT symbol is drawn from the whole signature: that is what spreads
//  entries over many partitions and drives the table past its initial length.
TermList genRooted(Rng& rng, const Sig& sig, unsigned depth, unsigned nVars)
{
  unsigned i = rng.below(sig.all.size());
  unsigned ar = sig.arity[i];
  TermList args[2];
  for (unsigned j = 0; j < ar; j++) { args[j] = genInner(rng, sig, depth, nVars); }
  return TermList(Term::create(sig.all[i], ar, args));
}

TermList instantiate(TermList t, const TermList* sub)
{
  if (t.isVar()) { return sub[t.var()]; }
  Term* tt = t.term();
  if (tt->arity() == 0) { return t; }
  Stack<TermList> as;
  for (unsigned i = 0; i < tt->arity(); i++) { as.push(instantiate(*tt->nthArgument(i), sub)); }
  return TermList(Term::create(tt, as.begin()));
}

Clause* mkClause(const Stack<Literal*>& lits)
{
  Stack<Literal*> ls(lits);
  return Clause::fromStack(ls, Inference(NonspecificInference0(UnitInputType::ASSUMPTION, InferenceRule::INPUT)));
}

void report(const char* test, const Digest& d, size_t queries, size_t hits, size_t extra)
{
  std::printf("ROOTDIGEST %s %016llx queries=%zu results=%zu aux=%zu\n", test,
              static_cast<unsigned long long>(d.h), queries, hits, extra);
  std::fflush(stdout);
  //  The JIT counters for THIS test - each TEST_FUN runs in a forked child, so
  //  they cannot be collected in a test of their own. The root_* fields say
  //  what the table did (root_stub_lookups and root_stub_hits, the dispatch
  //  traffic, need a -DJIT_RATE_COUNTERS build).
  CopyPatchJit::printJitStats(std::cout);
  std::cout << std::endl;
}

struct TermEntry {
  TermList term;
  Literal* lit;
  Clause* cl;
};

/**
 * @b varRootPct > 0 adds variable-rooted entries. Those are legal in a
 * TermCodeTree but never produced by Vampire's own indexes, and they are the
 * ONE case where the partitioned root may yield in a different order from the
 * legacy chain. So with them present the digest hashes each result SET, sorted,
 * rather than the retrieval order.
 */
void termWorkload(const char* name, uint64_t seed, unsigned steps, unsigned varRootPct)
{
  const unsigned N_VARS = 3;
  Sig sig = makeSig(name, 170, 1);
  Rng rng(seed);
  Digest dg;

  CodeTreeTIS</*higherOrder=*/false, TermLiteralClause> tis;
  std::vector<TermEntry> live;

  //  One shared dummy literal: the data's identity comes from the clause.
  TermList c0(Term::create(sig.funs[0][0], 0, nullptr));
  Literal* dummy = Literal::create(sig.preds[1][0], 1, true, &c0);

  size_t queries = 0, results = 0, drains = 0;

  auto data = [&](const TermEntry& e) {
    return TermLiteralClause{ TypedTermList(e.term, sig.srt), e.lit, e.cl };
  };

  auto insertOne = [&]() {
    TermEntry e;
    e.term = (varRootPct && rng.chance(varRootPct)) ? TermList::var(0)
                                                    : genRooted(rng, sig, 2, N_VARS);
    e.lit = dummy;
    e.cl = mkClause({ dummy });
    tis.handle(data(e), /*insert=*/true);
    live.push_back(e);
  };

  auto removeAt = [&](size_t i) {
    tis.handle(data(live[i]), /*insert=*/false);
    live[i] = live.back();
    live.pop_back();
  };

  //  q may be a variable: see the variable-query step in the loop below.
  auto query = [&](TermList q) {
    queries++;
    std::vector<unsigned> got;
    auto it = tis.getGeneralizations(TypedTermList(q, sig.srt), /*retrieveSubstitutions=*/false);
    while (it.hasNext()) {
      auto r = it.next();
      got.push_back(r.data->clause->number());
    }
    std::vector<unsigned> exp;
    for (const auto& e : live) {
      if (MatchingUtils::matchTerms(e.term, q)) { exp.push_back(e.cl->number()); }
    }
    std::vector<unsigned> gotSorted(got);
    std::sort(gotSorted.begin(), gotSorted.end());
    std::sort(exp.begin(), exp.end());
    if (gotSorted != exp) {
      std::cout << "[ FAIL ] " << name << ": generalisations of " << q << std::endl;
      std::cout << "[  got ] " << gotSorted.size() << " results, expected " << exp.size() << std::endl;
      ASSERTION_VIOLATION;
    }
    results += got.size();
    for (unsigned n : (varRootPct ? gotSorted : got)) { dg.add(n); }
    dg.sep();
  };

  for (unsigned step = 0; step < steps; step++) {
    unsigned r = rng.below(100);
    if (r < 40 || live.empty()) {
      insertOne();
    } else if (r < 62) {
      removeAt(rng.below(live.size()));
    } else if (r < 85) {
      //  An instance of something stored: guarantees traffic through a live
      //  partition, usually with several results.
      TermList sub[N_VARS];
      for (unsigned i = 0; i < N_VARS; i++) { sub[i] = genInner(rng, sig, 1, 0); }
      TermList q = instantiate(live[rng.below(live.size())].term, sub);
      if (q.isTerm()) { query(q); }
    } else {
      //  An unrelated term: mostly a head symbol with no partition - the root
      //  dispatch stub's miss path.
      query(genRooted(rng, sig, 2, 1));
    }

    //  A VARIABLE query whose number is a live head symbol. Neither index ever
    //  asks this, but the JIT's root dispatch stub indexes the table by the
    //  entry's number bits WITHOUT testing its tag, so this is the input that
    //  sends a lookup into the wrong partition on purpose. That partition's
    //  head CHECK_FUN must reject it, and the results must be exactly the
    //  variable-rooted entries (none, when varRootPct is 0). Draws nothing from
    //  rng, so every other step of the workload is unchanged.
    if (step % 37 == 36 && !live.empty()) {
      const TermList& t = live[step % live.size()].term;
      query(TermList::var(t.isTerm() ? t.term()->functor() : step % 64));
    }

    //  Drain completely, query the empty tree, then carry on refilling. The
    //  partitioned root keeps its table across this; the legacy root goes
    //  back to a null entry point.
    if (step % 700 == 699) {
      drains++;
      while (!live.empty()) { removeAt(rng.below(live.size())); }
      query(genRooted(rng, sig, 2, 0));
      for (unsigned i = 0; i < 25; i++) { insertOne(); }
    }
  }

  //  Leave by emptying it, so the destructor runs on a drained tree as well.
  while (!live.empty()) { removeAt(rng.below(live.size())); }
  report(name, dg, queries, results, drains);
}

Literal* genLiteral(Rng& rng, const Sig& sig, unsigned nVars)
{
  if (rng.chance(10)) {
    TermList l = genInner(rng, sig, 2, nVars);
    TermList r = genInner(rng, sig, 2, nVars);
    return Literal::createEquality(rng.chance(50), l, r, sig.srt);
  }
  unsigned ar = 1 + rng.below(2);
  const auto& pool = sig.preds[ar];
  unsigned p = pool[rng.below(pool.size())];
  TermList args[2];
  for (unsigned i = 0; i < ar; i++) { args[i] = genInner(rng, sig, 2, nVars); }
  return Literal::create(p, ar, rng.chance(50), args);
}

Stack<Literal*> genLits(Rng& rng, const Sig& sig, unsigned n, unsigned nVars)
{
  Stack<Literal*> ls;
  while (ls.size() < n) {
    Literal* l = genLiteral(rng, sig, nVars);
    bool dup = false;
    for (Literal* o : ls) { dup |= (o == l); }
    if (!dup) { ls.push(l); }
  }
  return ls;
}

/**
 * @b sres switches the matcher to subsumption resolution, which doubles the
 * query literal infos with their complements - every one of which is a
 * separate dispatch at the root.
 */
void clauseWorkload(const char* name, uint64_t seed, unsigned steps, bool sres)
{
  const unsigned N_VARS = 3;
  Sig sig = makeSig(name, 12, 90);
  Rng rng(seed);
  Digest dg;

  ClauseCodeTree</*higherOrder=*/false> tree;
  std::vector<Clause*> live;
  SATSubsumption::SATSubsumptionAndResolution sat;

  size_t queries = 0, results = 0, missed = 0;

  auto insertOne = [&]() {
    Clause* c = mkClause(genLits(rng, sig, 1 + rng.below(3), N_VARS));
    tree.insert(c);
    live.push_back(c);
  };

  auto removeAt = [&](size_t i) {
    tree.remove(live[i]);
    live[i] = live.back();
    live.pop_back();
  };

  auto query = [&](Clause* q) {
    queries++;
    std::vector<unsigned> got;
    if (!tree.isEmpty()) {
      static ClauseCodeTree<false>::ClauseMatcher cm;
      cm.init(&tree, q, sres);
      Clause* premise;
      int resolved;
      while ((premise = cm.next(resolved))) {
        //  SOUNDNESS, against a checker that shares nothing with the tree.
        bool ok = (resolved == -1)
          ? sat.checkSubsumption(premise, q)
          : sat.checkSubsumptionResolutionWithLiteral(premise, q, resolved);
        if (!ok) {
          std::cout << "[ FAIL ] " << name << ": unsound result " << *premise
                    << " for " << *q << " resolved=" << resolved << std::endl;
          ASSERTION_VIOLATION;
        }
        got.push_back(premise->number());
        dg.add(premise->number());
        dg.add(static_cast<uint64_t>(resolved + 1));
      }
      cm.reset();
    }
    dg.sep();
    results += got.size();

    //  COMPLETENESS for plain subsumption: everything the SAT checker says
    //  subsumes the query must have been retrieved. Counted rather than
    //  asserted so that the count itself is part of the cross-run comparison;
    //  it is expected to be zero.
    if (!sres) {
      for (Clause* c : live) {
        if (sat.checkSubsumption(c, q)
            && std::find(got.begin(), got.end(), c->number()) == got.end()) {
          missed++;
        }
      }
    }
  };

  for (unsigned step = 0; step < steps; step++) {
    unsigned r = rng.below(100);
    if (r < 40 || live.empty()) {
      insertOne();
    } else if (r < 60) {
      removeAt(rng.below(live.size()));
    } else if (r < 88) {
      //  An instance of a stored clause plus noise literals: a guaranteed
      //  subsumption, reached through several root dispatches.
      Clause* base = live[rng.below(live.size())];
      TermList sub[N_VARS];
      for (unsigned i = 0; i < N_VARS; i++) { sub[i] = genInner(rng, sig, 1, 0); }
      Stack<Literal*> ls;
      for (unsigned i = 0; i < base->length(); i++) {
        Literal* l = (*base)[i];
        Stack<TermList> as;
        for (unsigned j = 0; j < l->arity(); j++) { as.push(instantiate(*l->nthArgument(j), sub)); }
        Literal* inst = l->isEquality()
          ? Literal::createEquality(l->polarity(), as[0], as[1], sig.srt)
          : Literal::create(l, as.begin());
        bool dup = false;
        for (Literal* o : ls) { dup |= (o == inst); }
        if (!dup) { ls.push(inst); }
      }
      Stack<Literal*> noise = genLits(rng, sig, rng.below(3), 1);
      for (Literal* n : noise) {
        bool dup = false;
        for (Literal* o : ls) { dup |= (o == n); }
        if (!dup) { ls.push(n); }
      }
      query(mkClause(ls));
    } else {
      query(mkClause(genLits(rng, sig, 1 + rng.below(4), 1)));
    }

    if (step % 600 == 599) {
      while (!live.empty()) { removeAt(rng.below(live.size())); }
      query(mkClause(genLits(rng, sig, 2, 0)));
      for (unsigned i = 0; i < 25; i++) { insertOne(); }
    }
  }

  while (!live.empty()) { removeAt(rng.below(live.size())); }
  report(name, dg, queries, results, missed);
  ASS_EQ(missed, 0);
}

} // namespace

TEST_FUN(term_root_01)     { termWorkload("rt_term01", 1, 20000, 0); }
TEST_FUN(term_root_02)     { termWorkload("rt_term02", 2, 20000, 0); }
TEST_FUN(term_root_03)     { termWorkload("rt_term03", 5, 20000, 0); }
TEST_FUN(term_root_var_01) { termWorkload("rt_termvar1", 3, 12000, 4); }
TEST_FUN(term_root_var_02) { termWorkload("rt_termvar2", 7, 12000, 15); }
TEST_FUN(clause_root_01)   { clauseWorkload("rt_cl01", 11, 9000, false); }
TEST_FUN(clause_root_02)   { clauseWorkload("rt_cl02", 12, 9000, false); }
TEST_FUN(clause_root_sres_01) { clauseWorkload("rt_clsres1", 13, 9000, true); }
TEST_FUN(clause_root_sres_02) { clauseWorkload("rt_clsres2", 14, 9000, true); }