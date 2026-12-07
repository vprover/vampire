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

  struct Entry {
    TermList t;
    unsigned f;
    size_t cnt;
    bool expanded;
  };
  static void expand(Entry* e);

  inline Entry& operator[](size_t i) { ASS_L(i,_length); return _data[i]; }
  inline const Entry& operator[](size_t i) const { ASS_L(i,_length); return _data[i]; }

  void swapCommutativePredicateArguments();
  void changeLiteralPolarity()
  { _data[0].f = _data[0].f^1; _data[0].t.setTerm(Literal::complementaryLiteral(static_cast<Literal*>(_data[0].t.term()))); }

  size_t length() const { return _length; }

private:
  template<bool mightBeLiteral>
  static size_t getEntryCount(TermList t);

  // pushes a term (as unexpanded if proper term) and adds its entry size to pos
  template<bool mightBeLiteral>
  static inline void pushTerm(Entry* e, size_t& pos, TermList t)
  {
    // get rid of the applicative prefix
    auto orig = t;
    while (t.isApplication()) {
      t = t.lhs();
    }

    unsigned f;
    if (t.isVar()) {
      // for variables set something that doesn't match any function
      f = std::numeric_limits<unsigned>::max();
    } else {
      auto trm = t.term();
      if constexpr (mightBeLiteral) {
        f = trm->isLiteral() ? static_cast<Literal*>(trm)->header() : trm->functor();
      } else {
        ASS(!trm->isLiteral());
        f = trm->functor();
      }
    }
    e[pos] = {
      .t = orig, // set original term with applications
      .f = f,
      .cnt = getEntryCount<mightBeLiteral>(orig),
      .expanded = orig.isVar()
    };
    pos += e[pos].cnt;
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
