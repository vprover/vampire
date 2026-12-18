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
 * @file TermCodeTree.hpp
 * Defines class TermCodeTree.
 */

#ifndef __TermCodeTree__
#define __TermCodeTree__

#include "Forwards.hpp"

#include "Kernel/Matcher.hpp"
#include "Kernel/TypedTermList.hpp"

#ifdef JIT_VERIFY_MATCHES
#include "Kernel/SubstHelper.hpp"
#include "Kernel/Renaming.hpp"
#include <iostream>   
#endif

#include "TermOrLiteralCodeTree.hpp"

namespace Indexing {

using namespace Lib;
using namespace Kernel;

template<class Data>
class TermCodeTree : public TermOrLiteralCodeTree<Data>
{
public:
  struct TermMatcher
  : public TermOrLiteralCodeTree<Data>::Matcher
  {
    using Base = TermOrLiteralCodeTree<Data>::Matcher;
    using Base::ft;
    using Base::op;

#ifdef JIT_VERIFY_MATCHES
    /** Query term of the current retrieval, kept so verifyMatch can check
    *  that every returned generalization really instantiates to it. */
    TermList _query;
    /** Differential oracle for the term-matching path: check that d->term
    *  under the bindings the matcher produced equals the query, and print
    *  "% JITDIFF ..." if not. Build with -DJIT_VERIFY_MATCHES; costs one
    *  substitution application per result, so it is off by default.
    *  Caught the ASSIGN_VAR/r11 clobber (see CopyPatchJit emitPushAlt). */
    void verifyMatch(Data* d) {
      struct Appl {
        CodeTree::BindingArray& b; Renaming* n;
        TermList apply(unsigned v) const { return b[n ? n->get(v) : v]; }
      };
      Renaming norm; Renaming* np = nullptr;
      if constexpr (!is_indexed_data_normalized<Data>::value) {
        norm.normalizeVariables(d->term); np = &norm;
      }
      Appl appl{Base::bindings, np};
      TermList inst = SubstHelper::apply(d->term, appl);
      if (inst != _query) {
        std::cerr << "% JITDIFF query=" << _query << " indexed=" << d->term
                  << " instantiated=" << inst << std::endl;
      }
    }
#endif

    void init(const CodeTree& tree, TypedTermList t) {
      Base::init(tree, FlatTerm::create(t));
      _querySort = t.sort();
#ifdef JIT_VERIFY_MATCHES
      _query = t;
#endif
    }

    Data* next() {
      if (Base::finished()) {
        //all possible matches are exhausted
        return 0;
      }

      while ((Base::_matched=Base::executeMachineCode())) {
        ASS(op->isSuccess());
        auto res = op->template getSuccessResult<Data>();
        if (res->key().isVar()) {
          // match the variable sort separately
          Substitution subst;
          if (!MatchingUtils::matchTerms(res->key().sort(), _querySort, subst)) {
            continue;
          }
          for (const auto& [v,t] : iterTraits(subst.items())) {
            ASS_G(v, 0); // X0 is reserved for the term itself
            Base::bindings[v] = t;
          }
        }
#ifdef JIT_VERIFY_MATCHES
        verifyMatch(d);
#endif
        return res;
      }
      return nullptr;
    }

  private:
    TermList _querySort;
  };
};

};

#endif // __TermCodeTree__
