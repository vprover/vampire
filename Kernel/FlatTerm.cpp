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
 * @file FlatTerm.cpp
 * Implements class FlatTerm.
 */

#include <cstring>

#include "Lib/Allocator.hpp"
#include "Lib/DArray.hpp"

#include "SortHelper.hpp"
#include "Term.hpp"

#include "FlatTerm.hpp"

namespace Kernel
{

using namespace Lib;

/**
 * Allocate a FlatTerm object having @b num entries.
 */
void* FlatTerm::operator new(size_t sz,unsigned num)
{
  ASS_GE(num,0);
  ASS_EQ(sz, sizeof(FlatTerm));

  //one entry is already accounted for in the size of the FlatTerm object
  size_t size = sizeof(FlatTerm);
  if (num > 0) {
    size += (num-1)*sizeof(Entry);
  }

  return ALLOC_KNOWN(size,"FlatTerm");
}

/**
 * Destroy the FlatTerm object
 */
void FlatTerm::destroy()
{
  ASS_GE(_length,0);

  //one entry is already accounted for in the size of the FlatTerm object
  size_t size = sizeof(FlatTerm);
  if (_length > 0) {
    size += (_length-1)*sizeof(Entry);
  }

  DEALLOC_KNOWN(this, size,"FlatTerm");
}

template<bool mightBeLiteral>
size_t FlatTerm::getEntryCount(TermList t)
{
  if constexpr (mightBeLiteral) {
    //SUBENTRY_COUNT entries per symbol
    if (t.isTerm() && t.term()->isLiteral() && static_cast<Literal*>(t.term())->isEquality()) {
      // the weight is corrected to be conservative in the
      // monomorphic case, we uncorrect it by adding 1
      return (t.weight()+1)*SUBENTRY_COUNT;
    }
  } else {
    ASS(t.isVar() || !t.term()->isLiteral());
  }
  return t.weight()*SUBENTRY_COUNT;
}

FlatTerm* FlatTerm::create(TermList t)
{
  size_t entries = getEntryCount</*mightBeLiteral=*/true>(t);
  auto res = new(entries) FlatTerm(entries);

  size_t pos = 0;
  pushTerm</*mightBeLiteral=*/true>(res->_data, pos, TermList(t));
  ASS_EQ(entries, pos);

  return res;
}

FlatTerm* FlatTerm::create(TermStack ts)
{
  size_t entries=0;
  for (auto& tl : ts) {
    entries += getEntryCount</*mightBeLiteral=*/true>(tl);
  }

  FlatTerm* res=new(entries) FlatTerm(entries);
  size_t fti=0;

  for (auto& tl : ts) {
    pushTerm</*mightBeLiteral=*/true>(res->_data, fti, tl);
  }
  ASS_EQ(fti, entries);

  return res;
}

FlatTerm* FlatTerm::copy(const FlatTerm* ft)
{
  size_t entries=ft->_length;
  FlatTerm* res=new(entries) FlatTerm(entries);
  memcpy(res->_data, ft->_data, entries*sizeof(Entry));
  return res;
}

void FlatTerm::swapCommutativePredicateArguments()
{
  // expand the top-level to get rid of unknown arguments
  expand(_data);

  DEBUG_CODE(
  auto t = _data[0];
  ASS(t.term()->isLiteral());
  auto lit = static_cast<Literal*>(t.term());
  ASS(lit->isEquality())
  );

  size_t firstStart = 3;
  size_t firstLen = getNextPosition(_data + firstStart);

  size_t secStart = firstStart+firstLen;
  size_t secLen = getNextPosition(_data + secStart);

  static DArray<Entry> buf;
  if(firstLen>secLen) {
    buf.ensure(firstLen);
    memcpy(buf.array(), &_data[firstStart], firstLen*sizeof(Entry));
    memcpy(&_data[firstStart], &_data[secStart], secLen*sizeof(Entry));
    memcpy(&_data[firstStart+secLen], buf.array(), firstLen*sizeof(Entry));
  }
  else {
    buf.ensure(secLen);
    memcpy(buf.array(), &_data[secStart], secLen*sizeof(Entry));
    memcpy(&_data[firstStart+secLen], &_data[firstStart], firstLen*sizeof(Entry));
    memcpy(&_data[firstStart], buf.array(), secLen*sizeof(Entry));
  }

  DEBUG_CODE(
    auto sort = SortHelper::getEqualityArgumentSort(lit);
    secLen += getEntryCount</*mightBeLiteral=*/false>(sort);
  )
  ASS_EQ(secStart+secLen,_length);
}

void FlatTerm::expand(Entry* e)
{
  ASS(e[1].isFun());
  ASS(e[2].isSpecialVar());
  // last bit denotes whether expanded
  if (e[2].var()%2) {
    return;
  }
  auto t = e[0].term();
  size_t pos = FlatTerm::SUBENTRY_COUNT;

  for (unsigned i = 0; i < t->arity(); i++) {
    pushTerm</*mightBeLiteral=*/false>(e, pos, *t->nthArgument(i));
  }

  // If literal is equality, we add a type argument
  // to properly match with two variable equalities.
  // This has to be done also in the code tree.
  if (t->isLiteral() && static_cast<Literal*>(t)->isEquality()) {
    pushTerm</*mightBeLiteral=*/false>(e, pos, SortHelper::getEqualityArgumentSort(static_cast<Literal*>(t)));
  }

  // mark expanded bit
  ASS_EQ(pos,e[2].var()/2);
  e[2].makeSpecialVar(e[2].var() + 1);
}

};
