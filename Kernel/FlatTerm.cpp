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
size_t FlatTerm::getEntryCount(Term* t)
{
  if constexpr (mightBeLiteral) {
    //FUNCTION_ENTRY_COUNT entries per function and one per variable
    if (t->isLiteral() && static_cast<Literal*>(t)->isEquality()) {
      // we add the type to the flat term for equalities as an extra,
      // which requires some additional calculation
      // the weight is corrected to be conservative in the
      // monomorphic case, we uncorrect it by adding 1
      return (t->foWeight()+1)*FUNCTION_ENTRY_COUNT;
    }
  } else {
    ASS(!t->isLiteral());
  }
  return t->foWeight()*FUNCTION_ENTRY_COUNT;
}

FlatTerm* FlatTerm::create(TermList t)
{
  size_t entries = t.isVar() ? FUNCTION_ENTRY_COUNT : getEntryCount</*mightBeLiteral=*/true>(t.term());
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
    entries += tl.isVar() ? FUNCTION_ENTRY_COUNT : getEntryCount</*mightBeLiteral=*/true>(tl.term());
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
  (*this)[0].expand();

  ASS_EQ((*this)[0]._tag(), FUN);
  ASS_EQ((*this)[0]._number()|1, 1); //as for now, the only commutative predicate is equality

  ASS((*this)[1]._term()->isLiteral());
  DEBUG_CODE(
    auto lit = static_cast<Literal*>((*this)[1]._term());
  )
  ASS(lit->isEquality());

  auto getLen = [this](size_t start) -> unsigned {
    ASS_EQ((*this)[start+2]._tag(), FUN_RIGHT_OFS);
    return (*this)[start+2]._number();
  };

  size_t firstStart = FUNCTION_ENTRY_COUNT;
  size_t firstLen = getLen(firstStart);

  size_t secStart = firstStart+firstLen;
  size_t secLen = getLen(secStart);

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
    secLen += sort.isVar() ? FUNCTION_ENTRY_COUNT : getEntryCount</*mightBeLiteral=*/false>(sort.term());
  )
  ASS_EQ(secStart+secLen,_length);
}

void FlatTerm::Entry::expand()
{
  if (_tag()==FUN || _tag()==VAR) {
    return;
  }
  ASS(_tag()==FUN_UNEXPANDED || _tag()==VAR_UNEXPANDED);
  ASS_EQ(this[1]._tag(), FUN_TERM_PTR);
  ASS_EQ(this[2]._tag(), FUN_RIGHT_OFS);
  TermList tl(this[1]._term());
  size_t pos = FlatTerm::FUNCTION_ENTRY_COUNT;

  TermStack args;
  while (tl.isApplication()) {
    args.push(tl.term()->termArg(1));
    tl = tl.term()->termArg(0);
  }

  if (tl.isTerm()) {
    auto t = tl.term();
    for (unsigned i = 0; i < t->arity(); i++) {
      pushTerm</*mightBeLiteral=*/false>(this, pos, *t->nthArgument(i));
    }

    // If literal is equality, we add a type argument
    // to properly match with two variable equalities.
    // This has to be done also in the code tree.
    if (t->isLiteral() && static_cast<Literal*>(t)->isEquality()) {
      ASS(args.isEmpty());
      pushTerm</*mightBeLiteral=*/false>(this, pos, SortHelper::getEqualityArgumentSort(static_cast<Literal*>(t)));
    }
  }

  for (const auto& arg : iterTraits(args.iter())) {
    pushTerm</*mightBeLiteral=*/false>(this, pos, arg);
  }

  ASS_EQ(pos,this[2]._number());
  if (_tag()==FUN_UNEXPANDED) {
    _setTag(FUN);
  } else {
    _setTag(VAR);
  }
}

};
