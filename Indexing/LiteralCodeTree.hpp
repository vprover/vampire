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
 * @file LiteralCodeTree.hpp
 * Defines class LiteralCodeTree.
 */

#ifndef __LiteralCodeTree__
#define __LiteralCodeTree__

#include "Forwards.hpp"

#include "TermOrLiteralCodeTree.hpp"

namespace Indexing {

using namespace Lib;
using namespace Kernel;

template<class Data>
class LiteralCodeTree : public TermOrLiteralCodeTree<Data>
{
public:
  struct LiteralMatcher
  : public TermOrLiteralCodeTree<Data>::Matcher
  {
    using Base = TermOrLiteralCodeTree<Data>::Matcher;
    using Base::ft;

    void init(const CodeTree& tree, const Literal* lit, bool complementary) {
      Base::init(tree, FlatTerm::create(TermList(lit)));
      _complementary = complementary;
      _polarity = lit->polarity();
      _checkEqReversed = lit->isEquality();
    }

    Data* next() {
      if (Base::finished()) {
        //all possible matches are exhausted
        return nullptr;
      }

MATCH:
      while ((Base::_matched = Base::execute())) {
        if (!checkPolarity()) {
          continue;
        }
        ASS(Base::op->isSuccess());
        return Base::op->template getSuccessResult<Data>();
      }
      if (_checkEqReversed) {
        Base::init(*Base::tree, Base::ft);
        ft->swapCommutativePredicateArguments();
        _checkEqReversed = false;
        goto MATCH;
      }
      return nullptr;
    }

    bool checkPolarity() const {
      return _complementary == (Base::op->template getSuccessResult<Data>()->key()->polarity() != _polarity);
    }

  private:
    bool _complementary;
    bool _polarity;
    bool _checkEqReversed;
  };
};

};

#endif // __LiteralCodeTree__
