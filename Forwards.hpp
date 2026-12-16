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
 * @file Forwards.hpp
 * Forward declarations of some classes
 */

#ifndef __Forwards__
#define __Forwards__

#include <utility>
#include <functional>

namespace Lib
{
struct EmptyStruct {};

template<typename T> class VirtualIterator;

template<typename T> class ScopedPtr;
template<typename T> class SmartPtr;

template<class C> class DArray;
template<class C> class Stack;
template<class C> class Vector;
template<typename T> class List;
template<typename T> class SharedSet;

typedef List<int> IntList;

struct FnvHash;
struct IdentityHash;
struct LengthHash;
template <typename Key, typename Val, class Hash, class Equal = std::equal_to<Key>> class Map;
template<class A, class B, class HashA, class HashB, class EqualA = std::equal_to<A>, class EqualB = std::equal_to<B>> class BiMap;
template <typename Key, typename Val, class Hash1, class Hash2, class Equal = std::equal_to<Key>> class DHMap;
template <typename Val, class Hash1, class Hash2> class DHSet;
template <typename Val, class Hash1, class Hash2> class DHMultiset;
template <typename Val, class Hash, class Equal = std::equal_to<Val>> class Set;
};

namespace Kernel
{
using namespace Lib;

enum class GoalAffinity : unsigned char;

class Signature;

class Term;
class TermList;
typedef TermList SortId;
typedef VirtualIterator<TermList> TermIterator;
typedef Stack<TermList> TermStack;

struct SubstApplicator;
struct AppliedTerm;

typedef List<unsigned> VList; // a list of variables (which are unsigned)
typedef std::pair<unsigned,TermList> VarSort; // a variable with sort
typedef List<VarSort> VSList; // a list of variables withg sorts

typedef const SharedSet<unsigned> VarSet;


class Literal;
typedef List<Literal*> LiteralList;
typedef Stack<Literal*> LiteralStack;
typedef VirtualIterator<Literal*> LiteralIterator;

class AtomicSort;

class Inference;

class Unit;
typedef List<Unit*> UnitList;
typedef Stack<Unit*> UnitStack;
typedef VirtualIterator<Unit*> UnitIterator;

class FormulaUnit;
class Formula;
typedef List<Formula*> FormulaList;
typedef VirtualIterator<Formula*> FormulaIterator;
typedef Stack<Formula*> FormulaStack;

class Clause;
typedef VirtualIterator<Clause*> ClauseIterator;
typedef List<Clause*> ClauseList;
typedef Stack<Clause*> ClauseStack;

class Problem;

class Renaming;
template<bool higherOrder>
class Substitution_;
// TODO(HOL): for now use HOSubstitution everywhere, change to false when performance is affected
using Substitution = Substitution_</*higherOrder=*/true>;
using HOSubstitution = Substitution_</*higherOrder=*/true>;

class RobSubstitution;
typedef VirtualIterator<RobSubstitution*> SubstIterator;
typedef Lib::SmartPtr<RobSubstitution> RobSubstitutionSP;

class LiteralSelector;

class OperatorType;

class Ordering;
typedef Lib::SmartPtr<Ordering> OrderingSP;
struct TermOrderingDiagram;

class PartialOrdering;

typedef unsigned SplitLevel;
typedef const SharedSet<SplitLevel> SplitSet;

/**
 * Color of a term
 *
 * To be used for symbol elimination or interpolant extraction.
 */
enum Color {
  COLOR_TRANSPARENT = 0u,
  COLOR_LEFT = 1u,
  COLOR_RIGHT = 2u,

  /**
   * This color can never occur
   *
   * It can be used as an initial value to mark that the color is
   * yet to be determined. */
  COLOR_INVALID = 3u
};

enum class SymbolType{FUNC, PRED, TYPE_CON};

};

namespace Indexing
{
class Index;
class IndexManager;
template<class Data, bool generalizing>
class LiteralIndex;
template<class Data>
class TermIndex;

class TermSharing;

class ResultSubstitution;
typedef Lib::SmartPtr<ResultSubstitution> ResultSubstitutionSP;
};

namespace Saturation
{
class SaturationAlgorithm;

class ClauseContainer;
class UnprocessedClauseContainer;
class PassiveClauseContainer;
class ActiveClauseContainer;
}

namespace Inferences
{
class InferenceEngine;
class GeneratingInferenceEngine;
class ImmediateSimplificationEngine;
class ForwardSimplificationEngine;
class BackwardSimplificationEngine;
}

namespace SAT
{
using namespace Lib;

class SATClause;
class Z3Interfacing;
class SATLiteral;
class SATInference;
class SATSolver;

typedef VirtualIterator<SATClause*> SATClauseIterator;
typedef List<SATClause*> SATClauseList;
typedef Stack<SATClause*> SATClauseStack;
typedef Stack<SATLiteral> SATLiteralStack;

}

namespace Shell
{
class Options;
class Property;
class Statistics;
class FunctionDefinitionHandler;
class PartialRedundancyHandler;
struct PartialRedundancyEntry;
class TermAlgebra;
}
#endif /* __Forwards__ */
