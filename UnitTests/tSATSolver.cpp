/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#include "SAT/ProofProducingSATSolver.hpp"
#include "SAT/SATClause.hpp"
#include "SAT/SATLiteral.hpp"
#include "SAT/SATSolver.hpp"
#include "SAT/MinisatInterfacing.hpp"

#include "Test/UnitTesting.hpp"

using namespace std;
using namespace Lib;
using namespace SAT;

/**
 * c is either lower or upper case letter, upper
 * case is positive literals, lower negative.
 *
 * SATSolver to use these literals should have varCnt at least 27.
 */
SATLiteral getLit(char c)
{
  bool pol;
  unsigned var;
  if(c>='a' && c<='z') {
    var = c-'a'+1;
    pol = false;
  }
  else {
    ASS_REP(c>='A' && c<='Z',c)
    var = c-'A'+1;
    pol = true;
  }
  return SATLiteral(var, pol);
}

/**
 * spec consists of lower and upper case letters, upper
 * case are positive literals, lower negative.
 *
 * SATSolver to use these clauses should have varCnt at least 27.
 */
SATClause* getClause(const char* spec)
{
  SATLiteralStack lits;
  while(*spec) {
    char c = *spec;
    lits.push(getLit(c));
    spec++;
  }
  return SATClause::fromStack(lits);
}
void ensurePrepared(SATSolver& s)
{
  s.ensureVarCount(27);
}

// TODO this test used to work with TWLSolver
// It doesn't work with Minisat but could
// see Minisat::getZeroImpliedCertificate
/*
void testZICert1(SATSolverWithAssumptions& s)
{
  ensurePrepared(s);
  s.addClause(getClause("ab"));
  s.addClause(getClause("c"));

  unsigned cVar = getLit('c').var();
  ASS(s.isZeroImplied(cVar));
  SATClause* ccert = s.getZeroImpliedCertificate(cVar);
  ASS_EQ(ccert->size(),1);
  ASS_EQ((*ccert)[0],getLit('c'));

  s.solve(); // just so that TWL propagates

  unsigned bVar = getLit('b').var();
  ASS(!s.isZeroImplied(bVar));
  s.addAssumption(getLit('A'));

  s.solve(); // just so that TWL propagates

  ASS(s.isZeroImplied(bVar));
  SATClause* bcert = s.getZeroImpliedCertificate(bVar);
  ASS_EQ(bcert->size(),2);
}

TEST_FUN(satSolverZeroImpliedCert)
{
  MinisatInterfacing s(*env.options,true);
  testZICert1(s);
}
*/

void testProofWithAssumptions()
{
}

TEST_FUN(testProofWithAssums)
{
  ProofProducingSATSolver s(new MinisatInterfacing);
  s.ensureVarCount(2);
  s.addClause(getClause("a"));
  s.addClause(getClause("A"));

  ASS_EQ(s.solve(),Status::UNSATISFIABLE);

  // TODO check proof?
  /*
  SATClause* refutation = s.getRefutation();
  PropInference* inf = static_cast<PropInference*>(refutation->inference());

  // cout << endl << "Refutation: " << refutation->toString() << endl;

  List<SATClause*>* prems = inf->getPremises();

  // cout << "Inference length: " << prems->length() << endl;

  while(prems){
    // cout << prems->head()->toString() << endl;
    prems = prems->tail();
  }
  */
}

void testInterface(SATSolver &s) {
  ensurePrepared(s);

  ASS_EQ(s.solve(),Status::SATISFIABLE);

  unsigned a = getLit('a').var();
  unsigned b = getLit('b').var();
  unsigned c = getLit('c').var();
  unsigned d = getLit('d').var();

  /*
  s.suggestPolarity(a,0);
  ASS_EQ(s.solve(),SATSolver::SATISFIABLE);
  ASS(s.trueInAssignment(getLit('a')));
  s.suggestPolarity(a,1);
  ASS_EQ(s.solve(),SATSolver::SATISFIABLE);
  ASS(!s.trueInAssignment(getLit('a')));

  s.forcePolarity(a,0);
  ASS_EQ(s.solve(),SATSolver::SATISFIABLE);
  ASS(s.trueInAssignment(getLit('a')));
  s.forcePolarity(a,1);
  ASS_EQ(s.solve(),SATSolver::SATISFIABLE);
  ASS(!s.trueInAssignment(getLit('a')));
  */

  s.addClause(getClause("ab"));
  ASS_EQ(s.solve(true),Status::UNKNOWN);
  s.addClause(getClause("aB"));
  ASS_EQ(s.solve(true),Status::UNKNOWN);
  s.addClause(getClause("Ab"));
  ASS_EQ(s.solve(true),Status::UNKNOWN);
  s.addClause(getClause("C"));
  ASS_EQ(s.solve(),Status::SATISFIABLE);

  ASS( s.trueInAssignment(getLit('a')));
  ASS( s.trueInAssignment(getLit('b')));
  ASS(!s.trueInAssignment(getLit('c')));

  // for a and b depends on learned clauses, which depend on decide polarity
  // but should be both at the same time, or none of the two
  ASS(s.isZeroImplied(a) == s.isZeroImplied(b));

  ASS(s.isZeroImplied(c));
  ASS(!s.isZeroImplied(d));

  cout << " Random: ";
  for (int i = 0; i < 10; i++) {
    s.randomizeForNextAssignment(27);
    s.solve();
    cout << s.trueInAssignment(getLit('d'));
  }
  cout << "  Fixed: ";
  for (int i = 0; i < 10; i++) {
    cout << s.trueInAssignment(getLit('d'));
  }
  cout << endl;

  SATLiteralStack assumptions;
  assumptions.push(getLit('d'));
  assumptions.push(getLit('a'));
  ASS_EQ(s.solveUnderAssumptions(assumptions),Status::SATISFIABLE);
  assumptions.reset();

  assumptions.push(getLit('A'));
  ASS_EQ(s.solveUnderAssumptions(assumptions),Status::UNSATISFIABLE);
  assumptions.reset();

  assumptions.push(getLit('a'));
  ASS_EQ(s.solveUnderAssumptions(assumptions),Status::SATISFIABLE);
  assumptions.reset();

  ASS_EQ(s.solve(),Status::SATISFIABLE);
}

TEST_FUN(testSATSolverInterface)
{ 
  cout << endl << "Minisat" << endl;
  MinisatInterfacing sMini;
  testInterface(sMini);

  /* Not fully conforming - does not support zeroImplied and resource-limited solving
  cout << endl << "Z3" << endl;
  {
    SAT2FO sat2fo;
    Z3Interfacing sZ3(*env.options,sat2fo);
    testInterface(sZ3);
  }
  */
}

void testAssumptions(SATSolver &s) {
  ensurePrepared(s);

  s.addClause(getClause("ab"));
  s.addClause(getClause("cde"));

  static SATLiteralStack assumps;
  assumps.reset();

  assumps.push(getLit('X'));
  assumps.push(getLit('A'));
  assumps.push(getLit('B'));
  assumps.push(getLit('C'));
  assumps.push(getLit('D'));
  assumps.push(getLit('E'));
  assumps.push(getLit('Y'));

  ASS_EQ(s.solveUnderAssumptions(assumps),Status::UNSATISFIABLE);

  const SATLiteralStack& failed = s.failedAssumptions();
  for (unsigned i = 0; i < failed.size(); i++) {
    SATLiteral lit = failed[i];
    if (lit.positive()) {
      cout << (char)('A' + lit.var()-1);
    } else {
      cout << (char)('a' + lit.var()-1);
    }
  }
  cout << endl;

  const SATLiteralStack& minimized = s.explicitlyMinimizedFailedAssumptions();
  for (unsigned i = 0; i < minimized.size(); i++) {
    SATLiteral lit = minimized[i];
    if (lit.positive()) {
      cout << (char)('A' + lit.var()-1);
    } else {
      cout << (char)('a' + lit.var()-1);
    }
  }
  cout << endl;
}

TEST_FUN(testSolvingUnderAssumptions)
{
  cout << endl << "Minisat" << endl;
  MinisatInterfacing sMini;
  testAssumptions(sMini);

  /*cout << endl << "Z3" << endl;
  {
    SAT2FO sat2fo;
    Z3Interfacing sZ3(*env.options,sat2fo,true);
    testAssumptions(sZ3);
  }*/
}

/**
 * MiniSat with keep_trail must agree with plain MiniSat on every incremental
 * solve (with and without assumptions), and its models must satisfy all the
 * clauses added so far. The random clauses include units and binaries, so
 * clauses arrive satisfied, unit and conflicting at various decision levels.
 * Half of the runs also shuffle the clauses, as -rtra on does.
 */
TEST_FUN(minisatTrailReuse)
{
  using namespace Minisat;
  for (unsigned seed = 1; seed <= 200; seed++) {
    unsigned state = seed;
    auto rnd = [&](unsigned n) { state = state * 1103515245u + 12345u; return (state >> 16) % n; };
    const int nVars = 10 + rnd(30);
    Solver plain, kept;
    kept.keep_trail = true;
    kept.shuffle_clauses = seed > 100; // the second half also shuffles the clauses (as -rtra on does)
    for (int v = 0; v < nVars; v++) {
      plain.newVar();
      kept.newVar();
    }
    Stack<Stack<Lit>> added;
    for (unsigned round = 0; round < 200; round++) {
      for (unsigned c = 0; c < 3; c++) {
        unsigned len = rnd(12) == 0 ? 1 : 2 + rnd(3);
        vec<Lit> cl;
        Stack<Lit> copy;
        for (unsigned k = 0; k < len; k++) {
          Lit l = mkLit(rnd(nVars), rnd(2));
          cl.push(l);
          copy.push(l);
        }
        plain.addClause(cl);
        kept.addClause(cl);
        added.push(std::move(copy));
      }
      if (rnd(5) == 0) {
        vec<Lit> assumps;
        assumps.push(mkLit(rnd(nVars), rnd(2)));
        ASS_EQ(plain.solve(assumps), kept.solve(assumps));
      }
      bool sat = plain.solve();
      ASS_EQ(sat, kept.solve());
      if (!sat) {
        break;
      }
      for (auto& cl : added) {
        bool satisfied = false;
        for (Lit l : cl) {
          satisfied |= kept.modelValue(l) == l_True;
        }
        ASS(satisfied);
      }
    }
  }
}
