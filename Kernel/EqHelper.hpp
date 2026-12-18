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
 * @file EqHelper.hpp
 * Defines class EqHelper.
 */


#ifndef __EqHelper__
#define __EqHelper__

#include "Forwards.hpp"

#include "Lib/VirtualIterator.hpp"
#include "Kernel/TypedTermList.hpp"

#include "Term.hpp"

namespace Kernel {

using namespace Lib;
using namespace Shell;

class EqHelper
{
public:
  static TermList getOtherEqualitySide(const Literal* eq, TermList lhs);
  static bool hasGreaterEqualitySide(const Literal* eq, const Ordering& ord, TermList& lhs, TermList& rhs);
  template<bool higherOrder> static VirtualIterator<const Term*> getSubtermIterator(const Literal* lit, const Ordering& ord);
  static TermIterator getBooleanSubtermIterator(const Literal* lit, const Ordering& ord);
  static VirtualIterator<TypedTermList> getLHSIterator(const Literal* lit, const Ordering& ord);
  static VirtualIterator<TypedTermList> getSuperpositionLHSIterator(const Literal* lit, const Ordering& ord, const Options& opt);
  static std::pair<VirtualIterator<TypedTermList>,bool> getDemodulationLHSIterator(const Literal* lit, bool onlyPreordered, const Ordering& ord);

  //WARNING, this function cannot be used when @param t is a sort.
  static const Term* replace(const Term* t, TermList what, TermList by);
  static TermList replace(TermList t, TermList what, TermList by) {
    return t == what ? by 
         : t.isVar() ? t
         : TermList(replace(t.term(), what, by));
  }
  static const Literal* replace(const Literal* lit, TermList what, TermList by);

  static bool isEqTautology(const Literal* lit)
  {
    return lit->isEquality() && lit->isPositive() && (*lit->nthArgument(0))==(*lit->nthArgument(1));
  }
private:

  template<class SubtermIterator, class Hash1, class Hash2>
  static VirtualIterator<typename SubtermIterator::ElementType> getRewritableSubtermIterator(const Literal* lit, const Ordering& ord);
};

};

#endif /* __EqHelper__ */
