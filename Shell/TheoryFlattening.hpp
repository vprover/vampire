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
 * @file TheoryFlattening.hpp
 * Defines class TheoryFlattening.
 */


#ifndef __TheoryFlattening__
#define __TheoryFlattening__

#include "Forwards.hpp"
#include "Lib/DHMap.hpp"
#include "Kernel/Term.hpp"

namespace Shell {

using namespace Kernel;

/**
 * Class for flattening clauses to separate theory and non-theory parts
 */
class TheoryFlattening
{
public:
  TheoryFlattening() : _recursive(true), _sharing(false) {}
  TheoryFlattening(bool rec, bool share); 
  void apply(Problem& prb);
  bool apply(UnitList*& units);
  bool apply(ClauseList*& units);
  Clause* apply(Clause*& cl,LiteralStack& target);
  Clause* apply(Clause*& cl){
    static LiteralStack dummy;
    return apply(cl,dummy);
  }
private:
  const Literal* replaceTopTerms(const Literal* lit, LiteralStack& newLits,unsigned& maxVar,
                                 DHMap<const Term*,unsigned, FnvHash, PtrIdentityHash>& abstracted);
  const Term* replaceTopTermsInTerm(const Term* term, LiteralStack& newLits,
                                    unsigned& maxVar,bool interpreted,
                                    DHMap<const Term*,unsigned, FnvHash, PtrIdentityHash>& abstracted);

  bool _recursive;
  bool _sharing;
};

};

#endif /* __TheoryFlattening__ */
