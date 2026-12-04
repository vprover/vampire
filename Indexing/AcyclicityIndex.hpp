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
 * @file AcyclicityIndex.hpp
 * Defines class AcyclicityIndex
 */

#ifndef __AcyclicityIndex__
#define __AcyclicityIndex__

#include "Indexing/TermSubstitutionTree.hpp"

#include "Kernel/Term.hpp"

#include "Lib/DHMap.hpp"
#include "Lib/List.hpp"
#include "Lib/VirtualIterator.hpp"

#include "Forwards.hpp"

namespace Indexing {

struct CycleQueryResult {
  CycleQueryResult(Lib::List<const Kernel::Literal*>* l,
                   Lib::List<Kernel::Clause*>* p,
                   Lib::List<Kernel::Clause*>* c)
    :
    literals(l),
    premises(p),
    clausesTheta(c)
  {}

  USE_ALLOCATOR(CycleQueryResult);

  unsigned totalLengthClauses();
  
  Lib::List<const Kernel::Literal*>* literals;
  Lib::List<Kernel::Clause*>* premises;
  Lib::List<Kernel::Clause*>* clausesTheta; // the three lists should be the same length
};

typedef Lib::VirtualIterator<CycleQueryResult*> CycleQueryResultsIterator;

class AcyclicityIndex
: public Index
{
public:
  AcyclicityIndex(SaturationAlgorithm&) {}
  ~AcyclicityIndex() override = default;
  
  void insert(const Kernel::Literal *lit, Kernel::Clause *c);
  void remove(const Kernel::Literal *lit, Kernel::Clause *c);

  CycleQueryResultsIterator queryCycles(const Kernel::Literal *lit, Kernel::Clause *c);
protected:
  void handleClause(Kernel::Clause* c, bool adding) override;
private:
  bool matchesPattern(const Kernel::Literal *lit, const Kernel::TermList *&fs, const Kernel::TermList *&t, TermList *sort);
  Lib::List<TypedTermList>* getSubterms(const Kernel::Term *t);
  
  struct IndexEntry;
  struct CycleSearchTreeNode;
  struct CycleSearchIterator;
  typedef std::pair<const Kernel::Literal*, Kernel::Clause*> ULit;
  typedef Lib::DHMap<ULit, IndexEntry*, Lib::PairHash<Lib::FnvHash, Lib::UnitHash>, Lib::PairHash<Lib::PtrIdentityHash, Lib::UnitNumberHash>> SIndex;

  Lib::DHMap<TermList, SIndex*, TermListHash, TermListHash2> _sIndexes;
  TermSubstitutionTree<TermLiteralClause> _tis;
};

}

#endif
