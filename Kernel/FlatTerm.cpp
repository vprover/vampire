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
    if (t.isTerm() && t.term()->isLiteral() && static_cast<const Literal*>(t.term())->isEquality()) {
      // the weight is corrected to be conservative in the
      // monomorphic case, we uncorrect it by adding 1
      return t.foWeight()+1;
    }
  } else {
    ASS(t.isVar() || !t.term()->isLiteral());
  }
  return t.foWeight();
}

FlatTerm* FlatTerm::create(TermList t)
{
  size_t entries = getEntryCount</*mightBeLiteral=*/true>(t) + 1;
  auto res = new(entries) FlatTerm(entries);

  size_t pos = 0;
  pushTerm</*mightBeLiteral=*/true>(res->_data, pos, TermList(t));
  pushTerminal(res->_data, pos);
  ASS_EQ(entries, pos);

  return res;
}

FlatTerm* FlatTerm::create(TermStack ts)
{
  size_t entries=1;
  for (auto& tl : ts) {
    entries += getEntryCount</*mightBeLiteral=*/true>(tl);
  }

  FlatTerm* res=new(entries) FlatTerm(entries);
  size_t pos = 0;

  for (auto& tl : ts) {
    pushTerm</*mightBeLiteral=*/true>(res->_data, pos, tl);
  }
  pushTerminal(res->_data, pos);
  ASS_EQ(pos, entries);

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
  expand(*_data);

  DEBUG_CODE(
  auto e = _data[0];
  ASS(e.term.term()->isLiteral());
  auto lit = static_cast<const Literal*>(e.term.term());
  ASS(lit->isEquality())
  );

  size_t firstStart = 1;
  size_t firstLen = _data[firstStart].cnt;

  size_t secStart = firstStart+firstLen;
  size_t secLen = _data[secStart].cnt;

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
    secLen += getEntryCount</*mightBeLiteral=*/false>(sort) + 1;
  )
  ASS_EQ(secStart+secLen,_length);
}

void FlatTerm::expand(Entry& e)
{
  auto ptr = &e;
  // last bit denotes whether expanded
  if (ptr[0].expanded) {
    return;
  }

  auto tl = ptr[0].term;
  size_t pos = 1;

  TermStack args;
  while (tl.isApplication()) {
    args.push(tl.term()->termArg(1));
    tl = tl.term()->termArg(0);
  }

  if (tl.isTerm()) {
    auto t = tl.term();
    for (unsigned i = 0; i < t->arity(); i++) {
      pushTerm</*mightBeLiteral=*/false>(ptr, pos, *t->nthArgument(i));
    }

    // If literal is equality, we add a type argument
    // to properly match with two variable equalities.
    // This has to be done also in the code tree.
    if (t->isLiteral() && static_cast<const Literal*>(t)->isEquality()) {
      pushTerm</*mightBeLiteral=*/false>(ptr, pos, SortHelper::getEqualityArgumentSort(static_cast<const Literal*>(t)));
    }
  }

  for (const auto& arg : iterTraits(args.iter())) {
    pushTerm</*mightBeLiteral=*/false>(ptr, pos, arg);
  }

  // mark expanded bit
  ptr[0].expanded = true;
}

};
