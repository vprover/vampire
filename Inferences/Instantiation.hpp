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
 * @file Instantiation.hpp
 * Defines class Instantiation
 * @author Giles
 */

#ifndef __Instantiation__
#define __Instantiation__

#include "Forwards.hpp"
#include "Lib/Set.hpp"
#include "Kernel/Term.hpp"

#include "InferenceEngine.hpp"

namespace Inferences
{

using namespace Kernel;


class Instantiation
: public GeneratingInferenceEngine
{
public:
  Instantiation() {}

  //void init();

  ClauseIterator generateClauses(Clause* premise) override;

  void registerClause(Clause* cl);

private:
  VirtualIterator<const Term*> getCandidateTerms(Clause* cl, unsigned var,TermList sort);
  class AllSubstitutionsIterator;
  struct ResultFn;

  void tryMakeLiteralFalse(const Literal*, Stack<Substitution>& subs);
  const Term* tryGetDifferentValue(const Term* t);

  DHMap<TermList,Lib::Set<const Term*, FnvHash>*, TermListHash, TermListHash2> sorted_candidates_check;
  DHMap<TermList,Lib::Stack<const Term*>*, TermListHash, TermListHash2> sorted_candidates;

};

};

#endif /*__Instantiation__*/
