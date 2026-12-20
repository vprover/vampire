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

#include <cstdint>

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

  static FlatTerm* lazyCopy(const FlatTerm* ft) {
    return FlatTerm::create(ft->_data[0].term);
  }

  struct Entry {
    TermList term;          // the term itself at this position
    uint32_t fun;           // the functor of the term, or UINT_MAX if variable
    uint32_t cnt : 31;      // the number of entries this term and its subterms occupy
    uint32_t expanded : 1;  // whether the entries of the term's arguments have been filled out
  };
  // Deliberately 16 bytes. ClauseCodeTree::ClauseMatcher::init builds one FlatTerm per
  // literal of the query clause and copies another per equality, so the cost of setting
  // up a match is the size of this struct times the clause weight. On problems with very
  // large clauses that is megabytes per match -- LAT015-1 and SWX140_1 under
  // `-sa otter` move 1-4 MB per call -- so a few bytes here are not free.
  static_assert(sizeof(Entry) == 16, "FlatTerm::Entry must stay 16 bytes");
  static void expand(Entry& e);

  inline Entry& operator[](size_t i) { ASS_L(i,_length); return _data[i]; }
  inline const Entry& operator[](size_t i) const { ASS_L(i,_length); return _data[i]; }

  void swapCommutativePredicateArguments();
  void changeLiteralPolarity()
  { _data[0].fun = _data[0].fun^1; _data[0].term.setTerm(Literal::complementaryLiteral(static_cast<const Literal*>(_data[0].term.term()))); }

private:
  template<bool mightBeLiteral>
  static size_t getEntryCount(TermList t);

  // pushes a term (as unexpanded if proper term) and adds its entry size to pos
  template<bool mightBeLiteral>
  static inline void pushTerm(Entry* e, size_t& pos, TermList t)
  {
    unsigned fun;
    if (t.isVar()) {
      // for variables set something that doesn't match any function
      fun = std::numeric_limits<uint32_t>::max();
    } else {
      auto trm = t.term();
      if constexpr (mightBeLiteral) {
        fun = trm->isLiteral() ? static_cast<const Literal*>(trm)->header() : trm->functor();
      } else {
        ASS(!trm->isLiteral());
        fun = trm->functor();
      }
    }
    e[pos] = {
      .term = t,
      .fun = fun,
      .cnt = static_cast<uint32_t>(getEntryCount<mightBeLiteral>(t)),
      .expanded = t.isVar() ? 1u : 0u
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
