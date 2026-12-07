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
 * @file FlatTerm.hpp
 * Defines class FlatTerm.
 */

#ifndef __FlatTerm__
#define __FlatTerm__

#include "Forwards.hpp"
#include "Term.hpp"

namespace Kernel {

class FlatTerm
{
public:
  /**
   * Note: only allocates the flat term, but does not fill out its
   * content. The caller has to make sure @b Entry::expand is
   * called on each flat term entry before traversing its arguments.
   */
  static FlatTerm* create(TermList t);
  static FlatTerm* create(TermStack ts);
  void destroy();

  static FlatTerm* copy(const FlatTerm* ft);

  using Entry = TermList;
  static void expand(Entry* e);
  static inline size_t getNextPosition(const Entry* e) {
    if (e[0].isOrdinaryVar()) {
      return 1;
    }
    ASS(e[2].isSpecialVar());
    return e[2].var()>>1;
  }

  static constexpr size_t FUNCTION_ENTRY_COUNT=3;

  inline Entry& operator[](size_t i) { ASS_L(i,_length); return _data[i]; }
  inline const Entry& operator[](size_t i) const { ASS_L(i,_length); return _data[i]; }

  void swapCommutativePredicateArguments();
  void changeLiteralPolarity()
  { _data[1].makeFun(_data[1].fun()^1); _data[0].setTerm(Literal::complementaryLiteral(static_cast<Literal*>(_data[0].term()))); }

private:
  template<bool mightBeLiteral>
  static size_t getEntryCount(Term* t);

  // pushes a term (as unexpanded if proper term) and adds its entry size to pos
  template<bool mightBeLiteral>
  static inline void pushTerm(Entry* e, size_t& pos, TermList t)
  {
    // first entry is the term itself
    e[pos] = t;
    if (t.isVar()) {
      ASS(t.isOrdinaryVar());
      pos++;
      return;
    }

    auto trm = t.term();
    unsigned f;
    if constexpr (mightBeLiteral) {
      f = trm->isLiteral() ? static_cast<Literal*>(trm)->header() : trm->functor();
    } else {
      ASS(!trm->isLiteral());
      f = trm->functor();
    }
    // second entry is the functor
    e[pos+1] = TermList();
    e[pos+1].makeFun(f);
    // third entry is a special variable containing
    // number of entries to skip this term and whether
    // the term is expanded.
    size_t n = getEntryCount<mightBeLiteral>(trm);
    e[pos+2] = TermList::var(n << 1, true);
    pos += n;
  }

  FlatTerm(size_t length) : _length(length) {}
  void* operator new(size_t,unsigned length);

  /**
   * The @b operator @b delete is undefined, FlatTerm objects should
   * be destroyed by the @b destroy() function
   */
  void operator delete(void*);

  size_t _length;
  Entry _data[1];
};

};

#endif /* __FlatTerm__ */
