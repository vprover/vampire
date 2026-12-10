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
 * @file CodeTreeInterfaces.cpp
 * Implements indexing structures that use code trees.
 *
 */

#include "Indexing/Index.hpp"
#include "Indexing/ResultSubstitution.hpp"
#include "Lib/Allocator.hpp"
#include "Lib/Recycled.hpp"
#include "Debug/TimeProfiling.hpp"
#include "Lib/VirtualIterator.hpp"

#include "Kernel/Renaming.hpp"
#include "Kernel/SubstHelper.hpp"
#include "Kernel/Term.hpp"

#include "ClauseCodeTree.hpp"
#include "TermCodeTree.hpp"

#include "CodeTreeInterfaces.hpp"

#include <cstdlib>
#if VDEBUG
#include <iostream>
#endif

namespace Indexing
{

using namespace Lib;
using namespace Kernel;

template<class Data>
class CodeTreeSubstitution
: public ResultSubstitution
{
public:
  CodeTreeSubstitution(CodeTree::BindingArray* bindings, Renaming* resultNormalizer)
  : _bindings(bindings), _resultNormalizer(resultNormalizer)
  {}

  USE_ALLOCATOR(CodeTreeSubstitution);

  TermList apply(unsigned var)
  {
    if constexpr (is_indexed_data_normalized<Data>::value) {
      return (*_bindings)[var];
    } else {
      ASS(_resultNormalizer->contains(var));
      unsigned nvar=_resultNormalizer->get(var);
      TermList res=(*_bindings)[nvar];
      ASS(res.isTerm()||res.isOrdinaryVar());
      ASSERT_VALID(res);
      return res;
    }
  }

  TermList applyToBoundResult(unsigned v) override
  {
    return apply(v);
  }

  TermList applyToBoundResult(TermList t) override
  {
    return SubstHelper::apply(t, *this);
  }

  Literal* applyToBoundResult(Literal* lit) override
  {
    return SubstHelper::apply(lit, *this);
  }

  bool isIdentityOnQueryWhenResultBound() override {return true;}
private:
  void output(std::ostream& out) const final
  { out << "CodeTreeSubstitution(<output unimplemented>)"; }

  CodeTree::BindingArray* _bindings;
  Renaming* _resultNormalizer;
};

///////////////////////////////////////

template<bool higherOrder, class Data>
class CodeTreeTIS<higherOrder, Data>::ResultIterator
: public IteratorCore<QueryRes<ResultSubstitutionSP, Data>>
{
public:
  ResultIterator(CodeTreeTIS* tree, TermList t, bool retrieveSubstitutions)
  : _retrieveSubstitutions(retrieveSubstitutions),
    _found(0), _finished(false), _tree(tree)
  {
    _matcher->init(&_tree->_ct, t);

    if(_retrieveSubstitutions) {
      _subst = new CodeTreeSubstitution<Data>(&_matcher->bindings, &*_resultNormalizer);
    }
  }

  ~ResultIterator() override
  {
    if(_retrieveSubstitutions) {
      delete _subst;
    }
  }

  USE_ALLOCATOR(ResultIterator);

  bool hasNext() override
  {
    if(_found) {
      return true;
    }
    if(_finished) {
      return false;
    }
    _found = _matcher->next();
    if(!_found) {
      _finished=true;
    }
    return _found;
  }

  QueryRes<ResultSubstitutionSP, Data> next() override
  {
    ASS(_found);

    ResultSubstitutionSP subs;
    if (_retrieveSubstitutions) {
      if constexpr (!is_indexed_data_normalized<Data>::value) {
        _resultNormalizer->reset();
        _resultNormalizer->normalizeVariables(_found->term);
      }
      subs = ResultSubstitutionSP(_subst, /* nondisposable */ true);
    }
    auto out = QueryRes<ResultSubstitutionSP, Data>(subs, _found);
    _found=0;
    return out;
  }
private:

  CodeTreeSubstitution<Data>* _subst;
  Recycled<Renaming> _resultNormalizer;
  bool _retrieveSubstitutions;
  Data* _found;
  bool _finished;
  CodeTreeTIS* _tree;
  Recycled<typename TermCodeTree<higherOrder, Data>::TermMatcher> _matcher;
};

//  Root pre-filter switch. JIT_NO_PREFILTER set to ANY value (empty included)
//  turns the pre-filter off, so both forms can be timed from ONE binary with
//  identical code layout - the JIT_NO_ROOT_TABLE convention. Read once during
//  static initialisation, so a query pays one load and no init guard.
static const bool rootPrefilterOn = std::getenv("JIT_NO_PREFILTER") == nullptr;

/**
 * ROOT PRE-FILTER. True iff @b t certainly has no generalisation in @b ct,
 * decided from its head symbol alone: the root table has no partition for it
 * and there is no untyped root alternative (a stored variable). The caller
 * then answers "nothing" without building the iterator, the matcher, the flat
 * term or the JIT entry, all of which a skipped query would have built only
 * for the root dispatch to fail on its first entry.
 *
 * Exact, not a heuristic: rootMayMatch makes the test the root dispatch makes
 * (SearchStruct::tableLookup on the flat term's first entry), on the same
 * symbol number. With the legacy root (JIT_NO_ROOT_TABLE) it is always true
 * on a non-empty tree, so nothing is skipped. Debug builds still run the
 * matcher on every skipped query and assert that it finds nothing.
 */
template<bool higherOrder, class Data>
static inline bool rootPrefilterSkips(TermCodeTree<higherOrder, Data>& ct, TermList t)
{
  if(!rootPrefilterOn || !t.isTerm() || ct.rootMayMatch(t.term()->functor())) {
    return false;
  }
#if VDEBUG
  //  Recycled resets the matcher (destroying its flat term) on scope exit.
  //  The term goes to std::cerr BEFORE the violation: ASS_REP's own report is
  //  not flushed before Vampire exits, so it is lost when stdout is a file.
  Recycled<typename TermCodeTree<higherOrder, Data>::TermMatcher> tm;
  tm->init(&ct, t);
  if(tm->next()) {
    std::cerr << "ROOT PRE-FILTER skipped a query that has a generalisation: " << t << std::endl;
    ASSERTION_VIOLATION;
  }
#endif
  return true;
}

template<bool higherOrder, class Data>
VirtualIterator<QueryRes<ResultSubstitutionSP, Data>> CodeTreeTIS<higherOrder, Data>::getGeneralizations(TypedTermList t, bool retrieveSubstitutions)
{
  if(_ct.isEmpty()) {
    return VirtualIterator<QueryRes<ResultSubstitutionSP, Data>>::getEmpty();
  }
  if(rootPrefilterSkips(_ct, t)) {
    return VirtualIterator<QueryRes<ResultSubstitutionSP, Data>>::getEmpty();
  }

  return vi( new ResultIterator(this, t, retrieveSubstitutions) );
}

template<bool higherOrder, class Data>
bool CodeTreeTIS<higherOrder, Data>::generalizationExists(TermList t)
{
  if(_ct.isEmpty()) {
    return false;
  }
  if(rootPrefilterSkips(_ct, t)) {
    return false;
  }

  static typename TermCodeTree<higherOrder, Data>::TermMatcher tm;
  
  tm.init(&_ct, t);
  bool res=tm.next();
  tm.reset();
  
  return res;
}

template class CodeTreeTIS<false, TermLiteralClause>;
template class CodeTreeTIS<true,  TermLiteralClause>;
template class CodeTreeTIS<false, DemodulatorData>;
template class CodeTreeTIS<true,  DemodulatorData>;

/////////////////   CodeTreeSubsumptionIndex   //////////////////////

template<bool higherOrder>
void CodeTreeSubsumptionIndex<higherOrder>::handleClause(Clause* cl, bool adding)
{
  TIME_TRACE("codetree subsumption index maintenance");

  if(adding) {
    _ct.insert(cl);
  }
  else {
    _ct.remove(cl);
  }
}

template class CodeTreeSubsumptionIndex<false>;
template class CodeTreeSubsumptionIndex<true>;

}
