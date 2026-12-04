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
 * @file CodeTree.cpp
 * Implements class CodeTree.
 */

#include <utility>

#include "Debug/RuntimeStatistics.hpp"

#include "Lib/Comparison.hpp"
#include "Lib/Environment.hpp"
#include "Lib/Int.hpp"

#include "Kernel/Clause.hpp"
#include "Kernel/Matcher.hpp"
#include "Kernel/Renaming.hpp"
#include "Kernel/SubstHelper.hpp"
#include "Kernel/Term.hpp"
#include "Kernel/TermIterators.hpp"

#include "CodeTree.hpp"

#define ISATTY 1
#if ISATTY
#define CRESET "\e[0m"
#define YELLOW "\e[0;33m"
#define GREEN  "\e[0;32m"
#define RED    "\e[0;31m"
#else
#define CRESET ""
#define YELLOW ""
#define GREEN  ""
#define RED    ""
#endif

#define GROUND_TERM_CHECK 0

#undef RSTAT_COLLECTION
#define RSTAT_COLLECTION 0

namespace Indexing
{

#define GET_CONTAINING_OBJECT_CONST(ContainingClass,MemberField,object) \
  reinterpret_cast<const ContainingClass*>(reinterpret_cast<const char*>(object)-offsetof(ContainingClass,MemberField))

#define GET_CONTAINING_OBJECT(ContainingClass,MemberField,object) \
  reinterpret_cast<ContainingClass*>(reinterpret_cast<char*>(object)-offsetof(ContainingClass,MemberField))

using namespace std;
using namespace Lib;
using namespace Kernel;

//////////////// general datastructures ////////////////////

CodeTree::LitInfo::LitInfo(Clause* cl, unsigned litIndex)
: litIndex(litIndex), opposite(false)
{
  ft=FlatTerm::create(TermList((*cl)[litIndex]));
}

void CodeTree::LitInfo::dispose()
{
  ft->destroy();
}

CodeTree::LitInfo CodeTree::LitInfo::getReversed(const LitInfo& li)
{
  FlatTerm* ft=FlatTerm::copy(li.ft);
  ft->swapCommutativePredicateArguments();

  LitInfo res=li;
  res.ft=ft;
#if VDEBUG
  res.liIndex=-1; //the liIndex has to be updated by caller
#endif
  return res;
}

CodeTree::LitInfo CodeTree::LitInfo::getOpposite(const LitInfo& li)
{
  FlatTerm* ft=FlatTerm::copy(li.ft);
  ft->changeLiteralPolarity();
#if GROUND_TERM_CHECK
  ASS_EQ((*ft)[1]._tag(), FlatTerm::FUN_TERM_PTR);
  (*ft)[1]._setTerm(Literal::complementaryLiteral(static_cast<Literal*>((*ft)[1]._term())));
#endif

  LitInfo res=li;
  res.ft=ft;
  res.opposite=true;
#if VDEBUG
  res.liIndex=-1; //the liIndex has to be updated by caller
#endif
  return res;
}


/**
 * Allocate a MatchInfo object having @b bindCnt binding positions.
 */
CodeTree::MatchInfo* CodeTree::MatchInfo::alloc(unsigned bindCnt)
{
  void* mem=ALLOC_KNOWN(bytesRequiredFor(bindCnt),"CodeTree::MatchInfo");
  return reinterpret_cast<MatchInfo*>(mem);
}

/**
 * Destroy the MatchInfo object with @b bindCnt bindings
 */
void CodeTree::MatchInfo::destroy(unsigned bindCnt)
{
  DEALLOC_KNOWN(this, bytesRequiredFor(bindCnt),"CodeTree::MatchInfo");
}


void CodeTree::MatchInfo::init(ILStruct* ils, unsigned liIndex_, DArray<TermList>& bindingArray)
{
  liIndex=liIndex_;
  size_t bindCnt=ils->varCnt;
  if(bindCnt) {
    unsigned* perm=ils->globalVarPermutation;
    for(size_t i=0;i<bindCnt;i++) {
      bindings()[perm[i]]=bindingArray[i];
    }
  }
}


CodeTree::ILStruct::ILStruct(const Literal* lit, unsigned varCnt, Stack<unsigned>& gvnStack)
: varCnt(varCnt), sortedGlobalVarNumbers(0), globalVarPermutation(0), timestamp(0)
{
  ASS_EQ(matches.size(), 0); //we don't want any uninitialized pointers in the array

  if(varCnt) {
    size_t gvnSize=sizeof(unsigned)*varCnt;
    globalVarNumbers=static_cast<unsigned*>(
      ALLOC_KNOWN(gvnSize, "CodeTree::ILStruct::globalVarNumbers"));
    memcpy(globalVarNumbers, gvnStack.begin(), gvnSize);
  }
  else {
    globalVarNumbers=0;
  }
}

CodeTree::ILStruct::~ILStruct()
{
  size_t msize=matches.size();
  for(size_t i=0;i<msize;i++) {
    if(matches[i]) {
      matches[i]->destroy(varCnt);
    }
    else {
      //non-zero entries are only in the beginning of the matches array
      break;
    }
  }

  if(globalVarNumbers) {
    size_t gvSize=sizeof(unsigned)*varCnt;
    DEALLOC_KNOWN(globalVarNumbers, gvSize,
      "CodeTree::ILStruct::globalVarNumbers");
    if(sortedGlobalVarNumbers) {
      DEALLOC_KNOWN(sortedGlobalVarNumbers, gvSize,
        "CodeTree::ILStruct::sortedGlobalVarNumbers");
    }
    if(globalVarPermutation) {
      DEALLOC_KNOWN(globalVarPermutation, gvSize,
        "CodeTree::ILStruct::globalVarPermutation");
    }
  }
}

/**
 * Comparator used by the @b putIntoSequence function to order global
 * variable numbers
 */
struct CodeTree::ILStruct::GVArrComparator
{
  Comparison compare(const pair<unsigned,unsigned>& p1,
      const pair<unsigned,unsigned>& p2)
  {
    return Int::compare(p1.first, p2.first);
  }
};

/**
 * This function is called by the buildBlock function to make the
 * ILStruct object relate to its predecessors
 */
void CodeTree::ILStruct::putIntoSequence(ILStruct* previous_)
{
  previous=previous_;
  depth=previous ? (previous->depth+1) : 0;

  if(!varCnt) { return; }

  static DArray<pair<unsigned,unsigned> > gvArr;
  gvArr.ensure(varCnt);
  for(unsigned i=0;i<varCnt;i++) {
    gvArr[i].first=globalVarNumbers[i];
    gvArr[i].second=i;
  }
  gvArr.sort(GVArrComparator());

  size_t gvSize=sizeof(unsigned)*varCnt;
  sortedGlobalVarNumbers=static_cast<unsigned*>(
    ALLOC_KNOWN(gvSize, "CodeTree::ILStruct::sortedGlobalVarNumbers"));
  globalVarPermutation=static_cast<unsigned*>(
    ALLOC_KNOWN(gvSize, "CodeTree::ILStruct::globalVarPermutation"));

  for(unsigned i=0;i<varCnt;i++) {
    sortedGlobalVarNumbers[i]=gvArr[i].first;
    globalVarPermutation[gvArr[i].second]=i;
  }
}

bool CodeTree::ILStruct::equalsForOpMatching(const ILStruct& o) const
{
  //LIT_END is always at the end of the term and we ask for op matching only
  //if the prefixes were equal. In this case the number of variables and the fact
  //the literal is an equality between variables should be the same on both literals.
  ASS_EQ(varCnt,o.varCnt);

  if(varCnt!=o.varCnt) {
    return false;
  }
  // avoids passing nullptr to memcmp below,
  // which is technically UB
  if(!varCnt)
    return true;

  ASS(globalVarNumbers)
  ASS(o.globalVarNumbers)
  return std::memcmp(globalVarNumbers, o.globalVarNumbers, varCnt * sizeof(unsigned)) == 0;
}

void CodeTree::ILStruct::ensureFreshness(unsigned globalTimestamp)
{
  if(timestamp!=globalTimestamp) {
    timestamp=globalTimestamp;
    visited=false;
    finished=false;
    noNonOppositeMatches=false;
    matchCnt=0;
  }
}

void CodeTree::ILStruct::addMatch(unsigned liIndex, DArray<TermList>& bindingArray)
{
  if(matchCnt==matches.size()) {
    matches.expand(matchCnt ? (matchCnt*2) : 4);
    size_t newSize=matches.size();
    for(size_t i=matchCnt;i<newSize;i++) {
      matches[i]=0;
    }
  }
  ASS_L(matchCnt,matches.size());
  if(!matches[matchCnt]) {
    matches[matchCnt]=MatchInfo::alloc(varCnt);
  }
  matches[matchCnt]->init(this, liIndex, bindingArray);
  matchCnt++;
}

/**
 * Remove match from the set of matches. It puts the last match in
 * the place of the current match. Therefore one should not rely on the
 * order of matches (at least those of index greater than matchIndex)
 * between calls to this function. When one traverses all the matches
 * to filter them by this function, the traversal should go from higher
 * indexes down to zero.
 */
void CodeTree::ILStruct::deleteMatch(unsigned matchIndex)
{
  ASS_L(matchIndex, matchCnt);

  matchCnt--;
  swap(matches[matchIndex], matches[matchCnt]);
}

CodeTree::MatchInfo*& CodeTree::ILStruct::getMatch(unsigned matchIndex)
{
  ASS(!finished);
  ASS_L(matchIndex, matchCnt);
  ASS(matches[matchIndex]);

  return matches[matchIndex];
}

const CodeTree::MatchInfo* CodeTree::ILStruct::getMatch(unsigned matchIndex) const
{
  ASS(!finished);
  ASS_L(matchIndex, matchCnt);
  ASS(matches[matchIndex]);

  return matches[matchIndex];
}

CodeTree::CodeOp CodeTree::CodeOp::getLitEnd(ILStruct* ils)
{
  CodeOp res;
  res._setData(ils);
  res._setInstruction(LIT_END);
  ASS(res.isLitEnd());
  return res;
}

CodeTree::CodeOp CodeTree::CodeOp::getTermOp(Instruction i, unsigned num)
{
  ASS(i==CHECK_FUN || i==CHECK_VAR || i==ASSIGN_VAR);

  CodeOp res;
  res._setInstruction(i);
  res._setArg(num);
  return res;
}

CodeTree::CodeOp CodeTree::CodeOp::getVarAppOp(Instruction i, VarAppStruct* v)
{
  ASS(i==ASSIGN_VAR_APP || i==CHECK_VAR_APP);

  CodeOp res;
  res._setInstruction(i);
  res._setData(v);
  ASS_EQ(res._instruction(), i);
  return res;
}

#if GROUND_TERM_CHECK
CodeTree::CodeOp CodeTree::CodeOp::getGroundTermCheck(const Term* trm)
{
  ASS(trm->ground());

  CodeOp res;
  res._setData(trm);
  res._setInstruction(CHECK_GROUND_TERM);
  ASS(res.isCheckGroundTerm());
  return res;
}
#endif

/**
 * Return true iff @b o is equal to the object for the purpose
 * of operation matching during cide insertion into the tree
 */
bool CodeTree::CodeOp::equalsForOpMatching(const CodeOp& o) const
{
  if(_instruction()!=o._instruction()) {
    return false;
  }
  switch(_instruction()) {
  case LIT_END:
    return getILS()->equalsForOpMatching(*o.getILS());
  case SUCCESS_OR_FAIL:
#if GROUND_TERM_CHECK
  case CHECK_GROUND_TERM:
#endif
  case CHECK_FUN:
  case ASSIGN_VAR:
  case CHECK_VAR:
    return _content==o._content;
  case ASSIGN_VAR_APP:
  case CHECK_VAR_APP:
    return *_data<const VarAppStruct>()==*o._data<const VarAppStruct>();
  default:
    //SEARCH_STRUCT operations in the tree should be handled separately
    //during insertion into the code tree
    ASSERTION_VIOLATION;
  }
}

const CodeTree::SearchStruct* CodeTree::CodeOp::getSearchStruct() const
{
  ASS(isSearchStruct());
  return GET_CONTAINING_OBJECT_CONST(CodeTree::SearchStruct,landingOp,this);
}

CodeTree::SearchStruct* CodeTree::CodeOp::getSearchStruct()
{
  ASS(isSearchStruct());
  return GET_CONTAINING_OBJECT(CodeTree::SearchStruct,landingOp,this);
}

std::string functorStr(unsigned functor, bool litStart)
{
  // TODO without slowing code trees down by adding new operations, it's hard to distinguish
  // between predicates/functions and type constructors, so we just avoid failure now.
  if (litStart) {
    if (env.signature->predicates() <= (functor / 2)) {
      return env.signature->getTypeCon(functor)->name();
    }
    return (functor % 2 == 0 ? "~" : "") + env.signature->getPredicate(functor / 2)->name();
  }

  if (env.signature->functions() <= functor) {
    return env.signature->getTypeCon(functor)->name();
  }
  return env.signature->getFunction(functor)->name();
}

void CodeTree::printOp(std::ostream& out, const CodeTree::CodeOp& op, bool litStart) const
{
  switch (op._instruction()) {
    case CodeTree::SUCCESS_OR_FAIL:
      if (op.isSuccess()) {
        out << GREEN << "success " << CRESET;
        printSuccess(out, op);
      } else {
        out << RED << "fail" << CRESET;
      }
      break;
    case CodeTree::LIT_END:
      out << GREEN << "lit end" << CRESET;
      break;
#if GROUND_TERM_CHECK
    case CodeTree::CHECK_GROUND_TERM:
      out << YELLOW << "ground " << CRESET << *op.getTargetTerm();
      break;
#endif
    case CodeTree::CHECK_FUN: {
      out << YELLOW << "check " << CRESET << functorStr(op._arg(), litStart);
      break;
    }
    case CodeTree::ASSIGN_VAR:
      out << YELLOW << "assign" << CRESET << " X" << op._arg();
      break;
    case CodeTree::CHECK_VAR:
      out << YELLOW << "check" << CRESET << " X" << op._arg();
      break;
    case CodeTree::ASSIGN_VAR_APP:
      out << YELLOW << "assign" << CRESET << " " << *op._data<Term>();
      break;
    case CodeTree::CHECK_VAR_APP:
      out << YELLOW << "check" << CRESET << " " << *op._data<Term>();
      break;
    case CodeTree::SEARCH_STRUCT: {
      auto ss = op.getSearchStruct();
      out << YELLOW;
      if (ss->kind == CodeTree::SearchStruct::FN_STRUCT) {
        out << "fn";
      } else {
        out << "gt";
      }
      out << " search: " << CRESET;
      for (unsigned i = 0; i < ss->length(); i++) {
        if (ss->kind == CodeTree::SearchStruct::FN_STRUCT) {
          out << functorStr(static_cast<const CodeTree::FnSearchStruct*>(ss)->values[i], litStart);
        } else {
          out << *static_cast<const CodeTree::GroundTermSearchStruct*>(ss)->values[i];
        }
        if (i+1 < ss->length()) {
          out << ", ";
        }
      }
      break;
    }
  }
}

CodeTree::SearchStruct::SearchStruct(Kind kind, size_t length)
: kind(kind)
{
  landingOp._setInstruction(SEARCH_STRUCT);
  ASS(length);

  targets.reserve(length);
}

void CodeTree::SearchStruct::destroy()
{
  switch(kind) {
  case FN_STRUCT:
    delete static_cast<FnSearchStruct*>(this);
    break;
#if GROUND_TERM_CHECK
  case GROUND_TERM_STRUCT:
    delete static_cast<GroundTermSearchStruct*>(this);
    break;
#endif
  default:
    ASSERTION_VIOLATION;
  }
}

template<bool doInsert>
bool CodeTree::SearchStruct::getTargetOpPtr(const CodeOp& insertedOp, CodeOp**& tgt)
{
  switch(kind) {
  case FN_STRUCT:
    if(!insertedOp.isCheckFun()) { return false; }
    tgt=&static_cast<FnSearchStruct*>(this)->targetOp<doInsert>(insertedOp._arg());
    return true;
#if GROUND_TERM_CHECK
  case GROUND_TERM_STRUCT:
    if(!insertedOp.isCheckGroundTerm()) { return false; }
    tgt=&static_cast<GroundTermSearchStruct*>(this)->targetOp<doInsert>(insertedOp.getTargetTerm());
    return true;
#endif
  default:
    ASSERTION_VIOLATION;
  }
}

// expose for ClauseCodeTree.cpp
template bool CodeTree::SearchStruct::getTargetOpPtr<false>(const CodeOp&, CodeOp**&);

CodeTree::CodeOp* CodeTree::SearchStruct::getTargetOp(const FlatTerm::Entry* ftPos)
{
  if(!ftPos->isFun()) { return 0; }
  switch(kind) {
  case FN_STRUCT:
    return static_cast<FnSearchStruct*>(this)->targetOp<false>(ftPos->_number());
#if GROUND_TERM_CHECK
  case GROUND_TERM_STRUCT:
    ftPos++;
    ASS_EQ(ftPos->_tag(), FlatTerm::FUN_TERM_PTR);
    return static_cast<GroundTermSearchStruct*>(this)->targetOp<false>(ftPos->_term());
#endif
  default:
    ASSERTION_VIOLATION;
  }
}

template<CodeTree::SearchStruct::Kind k>
CodeTree::SearchStructImpl<k>::SearchStructImpl(size_t length)
: SearchStruct(k, length)
{
}

template<CodeTree::SearchStruct::Kind k>
template<bool doInsert>
CodeTree::CodeOp*& CodeTree::SearchStructImpl<k>::targetOp(const T& val)
{
  size_t left=0;
  size_t right=length()-1;
  while(left<right) {
    size_t mid=(left+right)/2;
    switch(Int::compare(val, values[mid])) {
    case LESS:
      right=mid;
      break;
    case GREATER:
      left=mid+1;
      break;
    case EQUAL:
      return targets[mid];
    }
  }
  ASS_EQ(left,right);
  ASS(left==length()-1 || val<=values[left]);

  if constexpr (!doInsert) {
    return targets[left];
  }
  if (val==values[left]) {
    return targets[left];
  }

  if (val>=values[left]) {
    left++;
  }
  targets.insert(targets.begin()+left,0);
  values.insert(values.begin()+left,val);
  return targets[left];
}

//////////////// Matcher ////////////////////

template<bool removing, bool checkRange>
bool CodeTree::Matcher<removing, checkRange>::execute()
{
  if(fresh) {
    fresh=false;
  }
  else {
    //we backtrack from what we found in the previous run
    if(!backtrack()) {
      return false;
    }
  }

  bool shouldBacktrack=false;
  for(;;) {
    if(op->alternative()) {
      if constexpr (removing) {
        btStack.push(BTPointRemoving(tp, op->alternative(), RemovingBase::firstsInBlocks->size()));
      } else {
        btStack.push(BTPoint(tp, op->alternative()));
      }
    }
    switch(op->_instruction()) {
      case SUCCESS_OR_FAIL:
        if(op->isFail() || (0 < tp && tp < ft->length())) {
          shouldBacktrack=true;
          break;
        }
        ASS(tp == 0 || tp == ft->length());
        if constexpr (removing) {
          if (!RemovingBase::matchingClauses) {
            //we are matching terms in a TermCodeTree
            return true;
          }
          //otherwise we can succeed only in certain depth and that will be handled separately
        } else {
          //yield successes only in the first round (we don't want to yield the
          //same thing for each query literal)
          if(curLInfo==firstLInfo) {
            return true;
          }
        }
        shouldBacktrack=true;
        break;
      case LIT_END:
        if constexpr (removing) {
          ASS(RemovingBase::matchingClauses);
        }
        if (0 < tp && tp < ft->length()) {
          shouldBacktrack = true;
          break;
        }
        ASS(tp == 0 || tp == ft->length());
        return true;
      case CHECK_FUN:
        shouldBacktrack=!doCheckFun();
        break;
      case ASSIGN_VAR:
        shouldBacktrack=!doAssignVar();
        break;
      case CHECK_VAR:
        shouldBacktrack=!doCheckVar();
        break;
      case ASSIGN_VAR_APP:
        shouldBacktrack=!doAssignVarApp();
        break;
      case CHECK_VAR_APP:
        shouldBacktrack=!doCheckVarApp();
        break;
      case SEARCH_STRUCT:
        if(doSearchStruct()) {
          //a new value of @b op is assigned, so restart the loop
          continue;
        }
        else {
          shouldBacktrack=true;
        }
        break;
#if GROUND_TERM_CHECK
      case CHECK_GROUND_TERM:
        shouldBacktrack=!doCheckGroundTerm();
        break;
#endif
      default: {
        ASSERTION_VIOLATION;
      }
    }
    if(shouldBacktrack) {
      if(!backtrack()) {
        return false;
      }
      shouldBacktrack=false;
    }
    else {
      //the SEARCH_STRUCT operation does not appear in CodeBlocks
      ASS(!op->isSearchStruct());
      //In each CodeBlock there is always either operation LIT_END or FAIL.
      //As we haven't encountered one yet, we may safely increase the
      //operation pointer
      op++;
    }
  }
}

template<bool removing, bool checkRange>
void CodeTree::Matcher<removing, checkRange>::init(const CodeTree& tree_, CodeOp* entry_, LitInfoOccupation occupied_, LitInfo* linfos_, size_t linfoCnt_, Stack<CodeOp*>* firstsInBlocks_)
{
  tree=&tree_;
  entry=entry_;
  occupied = occupied_;

  linfos=linfos_;
  linfoCnt=linfoCnt_;

  if constexpr (removing) {
    RemovingBase::firstsInBlocks=firstsInBlocks_;
    RemovingBase::initFIBDepth=RemovingBase::firstsInBlocks->size();
    RemovingBase::matchingClauses=tree->_clauseCodeTree;
  }

  fresh=true;
  _matched=false;
  curLInfo=0;
  firstLInfo=0;

  bindings.ensure(tree->_maxVarCnt);
  btStack.reset();
}

/**
 * Is called when we need to retrieve a new result.
 * It does not only backtrack to the next alternative to try,
 * but if there are no more alternatives, it goes back to the
 * entry point and starts evaluating new literal info (if there
 * is some left).
 */
template<bool removing, bool checkRange>
bool CodeTree::Matcher<removing, checkRange>::backtrack()
{
  if(btStack.isEmpty()) {
    curLInfo++;
    return prepareLiteral();
  }
  auto bp=btStack.pop();
  tp=bp.tp;
  op=bp.op;
  if constexpr (removing) {
    RemovingBase::firstsInBlocks->truncate(bp.fibDepth);
    RemovingBase::firstsInBlocks->push(op);
  }
  return true;
}

template<bool removing, bool checkRange>
bool CodeTree::Matcher<removing, checkRange>::prepareLiteral()
{
  if constexpr (removing) {
    RemovingBase::firstsInBlocks->truncate(RemovingBase::initFIBDepth);
  }
  while (curLInfo < linfoCnt && occupied.isOccupied(linfos[curLInfo])) {
    curLInfo++;
  }
  if(curLInfo>=linfoCnt) {
    return false;
  }
  ft=linfos[curLInfo].ft;
  tp=0;
  op=entry;
  return true;
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doAssignVar()
{
  ASS_EQ(op->_instruction(), ASSIGN_VAR);

  if (tp >= ft->length()) {
    return false;
  }

  unsigned var=op->_arg();
  const auto* fte=&(*ft)[tp];
  if(fte->isVar()) {
    auto bvar = fte->_number();
    fte++;
    ASS_EQ(fte->_tag(), FlatTerm::FUN_TERM_PTR);
    auto t = fte->_term();
    if (!t) {
      if constexpr (checkRange) {
        if (!RemovingBase::range.insert(bvar)) {
          return false;
        }
      }
      bindings[var]=TermList::var(bvar);
      tp+=FlatTerm::FUNCTION_ENTRY_COUNT;
    } else {
      // same as below
      if constexpr (removing) {
        return false;
      }
      // When dealing with HOL we want to avoid binding to
      // any terms that contain loose DB indices.
      if (TermList(t).containsLooseDBIndex()) {
        return false;
      }
      bindings[var]=TermList(fte->_term());
      fte++;
      ASS_EQ(fte->_tag(), FlatTerm::FUN_RIGHT_OFS);
      tp+=fte->_number();
    }
  }
  else {
    // in the removing case we are looking for variants
    // and they match only other variables into variables
    if constexpr (removing) {
      return false;
    }
    ASS(fte->isFun());
    fte++;
    ASS_EQ(fte->_tag(), FlatTerm::FUN_TERM_PTR);
    ASS(fte->_term());
    if (env.higherOrder()) {
      // When dealing with HOL we want to avoid binding to
      // any terms that contain loose DB indices.
      if (TermList(fte->_term()).containsLooseDBIndex()) {
        return false;
      }
    }
    bindings[var]=TermList(fte->_term());
    fte++;
    ASS_EQ(fte->_tag(), FlatTerm::FUN_RIGHT_OFS);
    tp+=fte->_number();
  }
  return true;
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckVar()
{
  ASS_EQ(op->_instruction(), CHECK_VAR);

  if (tp >= ft->length()) {
    return false;
  }

  unsigned var=op->_arg();
  const auto* fte=&(*ft)[tp];
  if (fte->isVar()) {
    auto bvar = fte->_number();
    fte++;
    ASS_EQ(fte->_tag(), FlatTerm::FUN_TERM_PTR);
    auto t = fte->_term();
    if (!t) {
      if(bindings[var]!=TermList::var(bvar)) {
        return false;
      }
      tp+=FlatTerm::FUNCTION_ENTRY_COUNT;
    } else {
      // same as below
      if constexpr (removing) {
        return false;
      }
      if(bindings[var]!=TermList(fte->_term())) {
        return false;
      }
      fte++;
      ASS_EQ(fte->_tag(), FlatTerm::FUN_RIGHT_OFS);
      tp+=fte->_number();
    }
  }
  else {
    // in the removing case we are looking for variants
    // and they match only other variables into variables
    if constexpr (removing) {
      return false;
    }
    ASS(fte->isFun());
    fte++;
    ASS_EQ(fte->_tag(), FlatTerm::FUN_TERM_PTR);
    if(bindings[var]!=TermList(fte->_term())) {
      return false;
    }
    fte++;
    ASS_EQ(fte->_tag(), FlatTerm::FUN_RIGHT_OFS);
    tp+=fte->_number();
  }
  return true;
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doAssignVarApp()
{
  ASS_EQ(op->_instruction(), ASSIGN_VAR_APP);

  if (tp >= ft->length()) {
    return false;
  }

  ASS((*ft)[tp].isFun() || (*ft)[tp].isVar());
  ASS_EQ((*ft)[tp+1]._tag(), FlatTerm::FUN_TERM_PTR);
  ASS_EQ((*ft)[tp+2]._tag(), FlatTerm::FUN_RIGHT_OFS);

  TermList qterm((*ft)[tp+1]._term());
  TermList qdom, qres;

  // we have a normal (unapplied) variable
  if (!qterm.term()) {
    return false;
  }

  auto vs = op->_data<const VarAppStruct>();
  for (unsigned i = 0; i < vs->arity; i++) {
    // too few applications in query
    if (!qterm.isApplication()) {
      // TODO this could be handled with full HO-matching
      return false;
    }
    qdom = qterm.term()->typeArg(0);
    qres = qterm.term()->typeArg(1);
    qterm = qterm.term()->termArg(0);
  }

  // When dealing with HOL we want to avoid binding to
  // any terms that contain loose DB indices.
  if (qterm.containsLooseDBIndex()) {
    return false;
  }

  // match sorts
  struct Binder {
    bool bind(unsigned v, TermList t) {
      if (t.containsLooseDBIndex()) {
        return false;
      }
      ASS_LE(v, nextVar);
      if (v == nextVar) {
        bindings[v] = t;
        nextVar++;
        return true;
      }
      return bindings[v] == t;
    }
    BindingArray& bindings;
    unsigned nextVar;
  } binder { bindings, vs->var+1 };
  if (!MatchingUtils::matchTerms(vs->domain, qdom, binder) ||
      !MatchingUtils::matchTerms(vs->result, qres, binder))
  {
    return false;
  }

  bindings[vs->var] = qterm;
  (*ft)[tp].expand();
  tp += qterm.foWeight()*FlatTerm::FUNCTION_ENTRY_COUNT;
  return true;
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckVarApp()
{
  ASS_EQ(op->_instruction(), CHECK_VAR_APP);

  if (tp >= ft->length()) {
    return false;
  }

  ASS((*ft)[tp].isFun() || (*ft)[tp].isVar());
  ASS_EQ((*ft)[tp+1]._tag(), FlatTerm::FUN_TERM_PTR);
  ASS_EQ((*ft)[tp+2]._tag(), FlatTerm::FUN_RIGHT_OFS);

  TermList qterm((*ft)[tp+1]._term());

  // we have a normal (unapplied) variable
  if (!qterm.term()) {
    return false;
  }

  auto vs = op->_data<const VarAppStruct>();
  for (unsigned i = 0; i < vs->arity; i++) {
    // too few applications in query
    if (!qterm.isApplication()) {
      // TODO this could be handled with full HO-matching
      return false;
    }
    qterm = qterm.term()->termArg(0);
  }

  if (bindings[vs->var] != qterm) {
    return false;
  }
  (*ft)[tp].expand();
  tp+=qterm.foWeight()*FlatTerm::FUNCTION_ENTRY_COUNT;
  return true;
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckFun()
{
  ASS_EQ(op->_instruction(), CHECK_FUN);

  if (tp >= ft->length()) {
    return false;
  }

  auto& fte=(*ft)[tp];
  if(!fte.isFun(op->_arg())) {
    return false;
  }
  fte.expand();
  tp+=FlatTerm::FUNCTION_ENTRY_COUNT;
  return true;
}

#if GROUND_TERM_CHECK
template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckGroundTerm()
{
  ASS_EQ(op->_instruction(), CHECK_GROUND_TERM);

  if (tp >= ft->length()) {
    return false;
  }

  const auto* fte=&(*ft)[tp];
  if(!fte->isFun()) {
    return false;
  }

  auto trm=op->getTargetTerm();

  fte++;
  ASS_EQ(fte->_tag(), FlatTerm::FUN_TERM_PTR);
  ASS(fte->_term());
  if(trm!=fte->_term()) {
    return false;
  }
  fte++;
  ASS_EQ(fte->_tag(), FlatTerm::FUN_RIGHT_OFS);
  tp+=fte->_number();
  return true;
}
#endif

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doSearchStruct()
{
  ASS_EQ(op->_instruction(), SEARCH_STRUCT);

  if (tp >= ft->length()) {
    return false;
  }

  const auto* fte=&(*ft)[tp];
  auto target=op->getSearchStruct()->getTargetOp(fte);
  if(!target) {
    return false;
  }
  op=target;
  if constexpr (removing) {
    RemovingBase::firstsInBlocks->push(op);
  }
  return true;
}

template struct CodeTree::Matcher<true, false>;
template struct CodeTree::Matcher<true, true>;
template struct CodeTree::Matcher<false, false>;

//////////////// auxiliary ////////////////////

CodeTree::~CodeTree()
{
  static Stack<CodeOp*> top_ops;
  // each top_op is either a first op of a Block or a SearchStruct
  // but it cannot be both since SearchStructs don't occur inside blocks
  top_ops.reset();

  if(!isEmpty()) { top_ops.push(getEntryPoint()); }

  while(top_ops.isNonEmpty()) {
    CodeOp* top_op = top_ops.pop();

    if (top_op->isSearchStruct()) {
      if(top_op->alternative()) {
        top_ops.push(top_op->alternative());
      }

      auto ss = top_op->getSearchStruct();
      for (size_t i = 0; i < ss->length(); i++) {
        if (ss->targets[i]!=0) { // zeros are allowed as targets (they are holes after removals)
          top_ops.push(ss->targets[i]);
        }
      }
      ss->destroy();
    } else {
      CodeBlock* cb=firstOpToCodeBlock(top_op);

      CodeOp* op=&(*cb)[0];
      ASS_EQ(top_op,op);
      for(size_t rem=cb->length(); rem; rem--,op++) {
        if(op->alternative()) {
          top_ops.push(op->alternative());
        }
        switch (op->_instruction()) {
          case SUCCESS_OR_FAIL:
            onSuccessDestroying(op);
            break;
          case LIT_END:
            delete op->getILS();
            break;
          case ASSIGN_VAR_APP:
          case CHECK_VAR_APP:
            delete op->_data<VarAppStruct>();
            break;
          default:
            break;
        }
      }
      cb->deallocate();
    }
  }
}

/**
 * Return CodeBlock which contains @b op as its first operation
 */
CodeTree::CodeBlock* CodeTree::firstOpToCodeBlock(CodeOp* op)
{
  ASS(!op->isSearchStruct());
  return GET_CONTAINING_OBJECT(CodeTree::CodeBlock,_array,op);
}


template<class Visitor>
void CodeTree::visitAllOps(Visitor visitor) const
{
  // operation, depth, and flag indicating whether the next functor is a predicate
  static Stack<tuple<CodeOp*,unsigned,bool>> top_ops;
  // each top_op is either a first op of a Block or a SearchStruct
  // but it cannot be both since SearchStructs don't occur inside blocks
  top_ops.reset();

  if(!isEmpty()) { top_ops.emplace(getEntryPoint(),0,_clauseCodeTree); }

  while(top_ops.isNonEmpty()) {
    auto [top_op,depth,litStart] = top_ops.pop();

    if (top_op->isSearchStruct()) {
      visitor(top_op, depth, litStart); // visit the landingOp inside the SearchStruct

      if(top_op->alternative()) {
        top_ops.emplace(top_op->alternative(),depth,litStart);
      }

      auto ss = top_op->getSearchStruct();
      for (size_t i = 0; i < ss->length(); i++) {
        if (ss->targets[i]!=0) { // zeros are allowed as targets (they are holes after removals)
          top_ops.emplace(ss->targets[i],depth+1,litStart);
        }
      }
    } else {
      CodeBlock* cb=firstOpToCodeBlock(top_op);

      CodeOp* op=&(*cb)[0];
      ASS_EQ(top_op,op);
      for(size_t rem=cb->length(); rem; rem--,op++) {
        visitor(op, depth+(cb->length()-rem), litStart);
        if(op->alternative()) {
          top_ops.emplace(op->alternative(),depth+(cb->length()-rem),litStart);
        }
        litStart = op->isLitEnd();
      }
    }
  }
}

void CodeTree::printOps(std::ostream& out, const CodeTree& ct, const CodeTree::CodeStack& st) const
{
  bool litStart = _clauseCodeTree;
  for (const auto& op : st) {
    printOp(out, op, litStart);
    out << std::endl;
    litStart = op.isLitEnd();
  }
}

std::ostream& operator<<(std::ostream& out, const CodeTree& ct)
{
  ct.visitAllOps([&out,&ct](const CodeTree::CodeOp* op, unsigned depth, bool litStart) {
    for (unsigned i = 0; i < depth; i++) {
      out << "  ";
    }
    ct.printOp(out, *op, litStart);
    out << std::endl;
  });
  return out;
}

//////////////// insertion ////////////////////

Renaming CodeTree::normalize(TypedTermList t)
{
  Renaming r;
  TermStack todo;
  todo.emplace(t);
  // this evaluation order mirrors that
  // of CodeTree::Compiler::handleTerm
  while (todo.isNonEmpty()) {
    auto s = todo.pop();
    if (s.isVar()) {
      r.getOrBind(s.var());
      continue;
    }
    if (s.term()->ground()) {
      continue;
    }

    TermList dom, res;
    while (s.isApplication()) {
      todo.emplace(s.term()->termArg(1));
      dom = s.term()->typeArg(0);
      res = s.term()->typeArg(1);
      s = s.term()->termArg(0);
    }
    if (s.isVar()) {
      auto var = s.var();
      if (!r.contains(var)) {
        r.getOrBind(var);
        r.normalizeVariables(dom);
        r.normalizeVariables(res);
      }
      continue;
    }

    auto t = s.term();
    unsigned i = t->arity();
    while (i) {
      i--;
      todo.emplace(*t->nthArgument(i));
    }
  }
  // this is needed when t is a variable
  if (t.isVar()) {
    r.normalizeVariables(t.sort());
  }
  return r;
}

template<bool forLits>
CodeTree::Compiler<forLits>::Compiler(CodeStack& code) : code(code), nextVarNum(0), nextGlobalVarNum(0) {}

template<bool forLits>
void CodeTree::Compiler<forLits>::nextLit()
{
  ASS(forLits);
  nextVarNum = 0;
  varMap.reset();
}

template<bool forLits>
void CodeTree::Compiler<forLits>::updateCodeTree(CodeTree* tree)
{
  //update the max. number of variables, if necessary
  if(nextGlobalVarNum>tree->_maxVarCnt) {
    tree->_maxVarCnt=nextGlobalVarNum;
  }
  if(nextVarNum>tree->_maxVarCnt) {
    tree->_maxVarCnt=nextVarNum;
  }
}

template<bool forLits>
void CodeTree::Compiler<forLits>::handleTerm(const Term* trm)
{
  ASS(!forLits || trm->isLiteral());

  struct Applicator {
    Applicator(Compiler& parent) : _parent(parent) {}
    // TODO this is still not correct, we normalize the
    // sort variables but the rest is yet to be normalized,
    // so applying this here might result in ill-typed terms
    TermList apply(unsigned var) {
      auto res = _parent.varMap.findPtr(var);
      return TermList::var(res ? *res : var);
    }
  private:
    const Compiler& _parent;
  } appl(*this);

  static Stack<unsigned> globalCounterparts;
  globalCounterparts.reset();

  TermStack todo;
  todo.emplace(trm);
  while (todo.isNonEmpty()) {
    auto s = todo.pop();
    if (s.isVar()) {
      handleVar(s.var(), &globalCounterparts);
      continue;
    }

    // TODO add LIT_END for the ground term check, but there is also
    // some problem with subsumption resolution with ground literals
#if GROUND_TERM_CHECK
    if (trm->ground() && !trm->isLiteral()) {
      code.push(CodeOp::getGroundTermCheck(trm));
      continue;
    }
#endif
    TermList dom, res;
    size_t arity = 0;

    while (s.isApplication()) {
      todo.emplace(s.term()->termArg(1));
      dom = s.term()->typeArg(0);
      res = s.term()->typeArg(1);
      s = s.term()->termArg(0);
      arity++;
    }
    if (s.isVar()) {
      auto var = s.var();
      unsigned fvar;
      if (tryInsertVar(var, fvar, &globalCounterparts)) {
        // we use the current fresh var for the var itself,
        // then normalize the sorts too
        auto norm = [this,&appl](TermList t) {
          unsigned unused;
          if(t.isOrdinaryVar()) {
            tryInsertVar(t.var(), unused, &globalCounterparts);
          } else if(t.isTerm()) {
            for (const auto& var : iterTraits(VariableIterator(t.term()))) {
              tryInsertVar(var.var(), unused, &globalCounterparts);
            }
          }
          return SubstHelper::apply(t, appl);
        };

        dom = norm(dom);
        res = norm(res);

        auto vs = new VarAppStruct { fvar, arity, dom, res };
        code.push(CodeOp::getVarAppOp(ASSIGN_VAR_APP, vs));
      } else {
        auto vs = new VarAppStruct { fvar, arity };
        code.push(CodeOp::getVarAppOp(CHECK_VAR_APP, vs));
      }
      continue;
    }

    auto t = s.term();
    if (t->isLiteral()) {
      auto lit = static_cast<const Literal*>(t);
      code.push(CodeOp::getTermOp(CHECK_FUN, lit->header()));
    } else {
      code.push(CodeOp::getTermOp(CHECK_FUN, t->functor()));
    }

    unsigned i = t->arity();
    while (i) {
      i--;
      todo.emplace(*t->nthArgument(i));
    }
  }

  // If literal is equality, we add a type argument
  // to properly match with two variable equalities.
  // This has to be done also in flat terms.
  if (trm->isLiteral()) {
    auto lit = static_cast<const Literal*>(trm);
    if (lit->isEquality()) {
      auto sort = SortHelper::getEqualityArgumentSort(lit);
      if (sort.isVar()) {
        handleVar(sort.var(), &globalCounterparts);
      } else {
        code.push(CodeOp::getTermOp(CHECK_FUN, sort.term()->functor()));
        handleSubterms(sort.term(), globalCounterparts);
      }
    }
  }

  if constexpr (forLits) {
    ASS(trm->isLiteral());  //LIT_END operation makes sense only for literals
    unsigned varCnt = nextVarNum;
    ASS_EQ(varCnt, globalCounterparts.size());
    auto ils = new ILStruct(static_cast<const Literal*>(trm), varCnt, globalCounterparts);
    code.push(CodeOp::getLitEnd(ils));
  }
}

template<bool forLits>
void CodeTree::Compiler<forLits>::handleVar(unsigned var, Stack<unsigned>* globalCounterparts)
{
  unsigned res;
  if (tryInsertVar(var, res, globalCounterparts)) {
    code.push(CodeOp::getTermOp(ASSIGN_VAR, res));
  } else {
    code.push(CodeOp::getTermOp(CHECK_VAR, res));
  }
}

template<bool forLits>
bool CodeTree::Compiler<forLits>::tryInsertVar(unsigned var, unsigned& res, Stack<unsigned>* globalCounterparts)
{
  unsigned* ptr;
  auto inserted = varMap.getValuePtr(var,ptr);
  if (inserted) {
    *ptr = nextVarNum++;
    if constexpr (forLits) {
      unsigned* globalVarNumPtr;
      if (globalVarMap.getValuePtr(var,globalVarNumPtr)) {
        *globalVarNumPtr = nextGlobalVarNum++;
      }
      globalCounterparts->push(*globalVarNumPtr);
    }
  }
  res = *ptr;
  return inserted;
}

template<bool forLits>
void CodeTree::Compiler<forLits>::handleSubterms(const Term* trm, Stack<unsigned>& globalCounterparts)
{
  SubtermIterator sti(trm);
  while (sti.hasNext()) {
    TermList s = sti.next();
    if (s.isVar()) {
      handleVar(s.var(), &globalCounterparts);
      continue;
    }
    ASS(s.isTerm());
    Term* t = s.term();

#if GROUND_TERM_CHECK
    if (t->ground()) {
      code.push(CodeOp::getGroundTermCheck(t));
      sti.right();
      continue;
    }
#endif

    code.push(CodeOp::getTermOp(CHECK_FUN, t->functor()));
  }
}

template struct CodeTree::Compiler<true>;
template struct CodeTree::Compiler<false>;

/**
 * Build CodeBlock object from the last @b cnt instructions on the
 * @b code stack.
 *
 * In this function is also set the value for the @b ILStruct::previous
 * members.
 */
CodeTree::CodeBlock* CodeTree::buildBlock(CodeStack& code, size_t cnt, ILStruct* prev)
{
  size_t clen=code.length();
  ASS_LE(cnt,clen);

  CodeBlock* res=CodeBlock::allocate(cnt);
  size_t sOfs=clen-cnt;
  for(size_t i=0;i<cnt;i++) {
    CodeOp& op=code[i+sOfs];
    ASS_EQ(op.alternative(),0); //the ops should not have an alternative set yet
    if(op.isLitEnd()) {
      ILStruct* ils=op.getILS();
      ils->putIntoSequence(prev);
      prev=ils;
    }
    (*res)[i]=op;
  }
  return res;
}

/**
 * Incorporate the code in @b code CodeStack into the tree, empty the
 * stack, and make sure all no longer necessary structures are freed.
 */
void CodeTree::incorporate(CodeStack& code)
{
  ASS(code.top().isSuccess());

  if(isEmpty()) {
    _entryPoint=buildBlock(code, code.length(), 0);
    code.reset();
    return;
  }

  static const unsigned checkFunOpThreshold=5; //must be greater than 1 or it would cause loops
#if GROUND_TERM_CHECK
  static const unsigned checkGroundTermOpThreshold=3; //must be greater than 1 or it would cause loops
#endif

  size_t clen=code.length();
  CodeOp** tailTarget;
  size_t matchedCnt;
  ILStruct* lastMatchedILS=0;

  {
    CodeOp* treeOp = getEntryPoint();

    for (size_t i = 0; i < clen; i++) {
      CodeOp* chainStart = treeOp;
      size_t checkFunOps = 0;
#if GROUND_TERM_CHECK
      size_t checkGroundTermOps = 0;
#endif
      for (;;) {
        if (treeOp->isSearchStruct()) {
          //handle the SEARCH_STRUCT
          SearchStruct* ss = treeOp->getSearchStruct();
          CodeOp** toPtr;
          if (ss->getTargetOpPtr<true>(code[i], toPtr)) {
            if (!*toPtr) {
              tailTarget = toPtr;
              matchedCnt = i;
              goto matching_done;
            }
            treeOp = *toPtr;
            continue;
          }
        } else if (code[i].equalsForOpMatching(*treeOp)) {
          //matched, go to the next compiled instruction
          break;
        }

        if (treeOp->alternative()) {
          //try alternative if there is some
          treeOp = treeOp->alternative();
        } else {
          //matching failed, we'll add the new branch here
          tailTarget = &treeOp->alternative();
          matchedCnt = i;
          goto matching_done;
        }

        if (treeOp->isCheckFun()) {
          checkFunOps++;
          //if there were too many CHECK_FUN alternative operations, put them
          //into a SEARCH_STRUCT
          if (checkFunOps > checkFunOpThreshold) {
            //we put CHECK_FUN ops into the SEARCH_STRUCT op, and
            //restart with the chain
            compressCheckOps<SearchStruct::FN_STRUCT>(chainStart);
            treeOp = chainStart;
            checkFunOps = 0;
#if GROUND_TERM_CHECK
            checkGroundTermOps = 0;
#endif
            continue;
          }
        }

#if GROUND_TERM_CHECK
        if (treeOp->isCheckGroundTerm()) {
          checkGroundTermOps++;
          //if there were too many CHECK_GROUND_TERM alternative operations, put them
          //into a SEARCH_STRUCT
          if (checkGroundTermOps > checkGroundTermOpThreshold) {
            //we put CHECK_GROUND_TERM ops into the SEARCH_STRUCT op, and
            //restart with the chain
            compressCheckOps<SearchStruct::GROUND_TERM_STRUCT>(chainStart);
            treeOp = chainStart;
            checkFunOps = 0;
            checkGroundTermOps = 0;
            continue;
          }
        }
#endif
      } // for(;;)

      if (treeOp->isLitEnd()) {
        lastMatchedILS = treeOp->getILS();
      }

      //the SEARCH_STRUCT operation does not occur in a CodeBlock
      ASS(!treeOp->isSearchStruct());
      //we can safely do increase because as long as we match and something
      //remains in the @b code stack, we aren't at the end of the CodeBlock
      //either (as each code block contains at least one FAIL or SUCCESS
      //operation, and CodeStack contains at most one SUCCESS as the last
      //operation)
      treeOp++;
    }
    //We matched the whole CodeStack. If we are here, we are inserting an
    //item multiple times. We will insert it anyway, because later we may
    //be removing it multiple times as well.
    matchedCnt = clen - 1;

    //we need to find where to put it
    while (treeOp->alternative()) {
      treeOp = treeOp->alternative();
    }
    tailTarget = &treeOp->alternative();
  }
matching_done:

  ASS_L(matchedCnt,clen);
  RSTAT_MCTR_INC("alt split literal", lastMatchedILS ? (lastMatchedILS->depth+1) : 0);

  CodeBlock* rem=buildBlock(code, clen-matchedCnt, lastMatchedILS);
  *tailTarget=&(*rem)[0];
  LOG_OP(rem->toString()<<" incorporated, mismatch caused by "<<code[matchedCnt].toString());

  //truncate the part that was used and thus does not need disposing
  code.truncate(matchedCnt);
  //dispose of the unused code
  while(code.isNonEmpty()) {
    if(code.top().isLitEnd()) {
      delete code.top().getILS();
    }
    code.pop();
  }
}

template<CodeTree::SearchStruct::Kind k>
void CodeTree::compressCheckOps(CodeOp* chainStart)
{
  ASS(chainStart->alternative());

  static Stack<CodeOp*> toDo;
  static Stack<CodeOp*> chfOps;
  static Stack<CodeOp*> otherOps;
  toDo.reset();
  chfOps.reset();
  otherOps.reset();

  toDo.push(chainStart->alternative());
  while (toDo.isNonEmpty()) {
    CodeOp* op = toDo.pop();
    if (op->alternative()) {
      toDo.push(op->alternative());
    }
    bool ofKind;
    if constexpr (k == SearchStruct::FN_STRUCT) {
      ofKind = op->isCheckFun();
    } else {
#if GROUND_TERM_CHECK
      ofKind = op->isCheckGroundTerm();
#else
      ASSERTION_VIOLATION;
#endif
    }

    if (ofKind) {
      chfOps.push(op);
    } else if (op->isSearchStruct()) {
      auto ss = op->getSearchStruct();
      if (ss->kind == k) {
        for (size_t i = 0; i < ss->length(); i++) {
          if (ss->targets[i]) {
            toDo.push(ss->targets[i]);
          }
        }
        ss->destroy();
      } else {
        otherOps.push(op);
      }
    } else {
      otherOps.push(op);
    }
  }

  ASS_G(chfOps.size(),1);
  size_t slen=chfOps.size();
  auto res=new SearchStructImpl<k>(slen);

  sort(chfOps.begin(), chfOps.end(), [](CodeOp* op1, CodeOp* op2) {
    if constexpr (k==SearchStruct::FN_STRUCT) {
      return op1->_arg() < op2->_arg();
    } else {
#if GROUND_TERM_CHECK
      return op1->getTargetTerm() < op2->getTargetTerm();
#else
      ASSERTION_VIOLATION;
#endif
    }
  });

  for(size_t i=0;i<slen;i++) {
    if constexpr (k==SearchStruct::FN_STRUCT) {
      ASS(chfOps[i]->isCheckFun());
      res->values.push_back(chfOps[i]->_arg());
    } else {
#if GROUND_TERM_CHECK
      ASS(chfOps[i]->isCheckGroundTerm());
      res->values.push_back(chfOps[i]->getTargetTerm());
#else
      ASSERTION_VIOLATION;
#endif
    }
    res->targets.push_back(chfOps[i]);
    chfOps[i]->setAlternative(0);
  }

  CodeOp* op=&res->landingOp;
  chainStart->setAlternative(op);
  while(otherOps.isNonEmpty()) {
    CodeOp* next=otherOps.pop();
    op->setAlternative(next);
    op=next;
  }
  op->setAlternative(0);
}

//////////// removal //////////////

void CodeTree::optimizeMemoryAfterRemoval(Stack<CodeOp*>* firstsInBlocks, CodeOp* removedOp)
{
  ASS(removedOp->isFail());
  LOG_OP("Code tree removal memory optimization");
  LOG_OP("firstsInBlocks->size()="<<firstsInBlocks->size());

  //now let us remove unnecessary instructions and the free memory

  CodeOp* op=removedOp;
  ASS(firstsInBlocks->isNonEmpty());
  CodeOp* firstOp=firstsInBlocks->pop();
  for(;;) {
    //firstOp is in a CodeBlock
    ASS(!firstOp->isSearchStruct());
    //op is in the CodeBlock starting at firstOp
    ASS_LE(firstOp, op);
    ASS_G(firstOp+firstOpToCodeBlock(firstOp)->length(), op);

    while(op>firstOp && !op->alternative()) { ASS(!op->isSuccess()); op--; }

    ASS(!op->isSuccess());

    if(op!=firstOp) {
      ASS(op->alternative());
      //we only change the instruction, the alternative must remain unchanged
      op->makeFail();
      return;
    }
    CodeOp* alt=firstOp->alternative();

    CodeBlock* cb=firstOpToCodeBlock(firstOp);

    if(firstsInBlocks->isEmpty() && alt && alt->isSearchStruct()) {
      //We should remove the CodeBlock referenced by _entryPoint, but
      //we cannot replace it by its alternative as it is not a CodeBlock
      //(it's a SearchStruct). Therefore w will not delete it, just set
      //the first operation to fail.
      ASS_EQ(cb,_entryPoint);
      firstOp->makeFail();
      return;
    }

    CodeOp firstOpCopy= *firstOp;

    if(_clauseCodeTree) {
      //delete ILStruct objects
      size_t cbLen=cb->length();
      for(size_t i=0;i<cbLen;i++) {
        if((*cb)[i].isLitEnd()) {
          delete (*cb)[i].getILS();
        }
      }
    }
    cb->deallocate(); //from now on we mustn't dereference firstOp

    if(firstsInBlocks->isEmpty()) {
      ASS(!alt || !alt->isSearchStruct());
      ASS_EQ(cb,_entryPoint);
      _entryPoint=alt ? firstOpToCodeBlock(alt) : 0;
      return;
    }

    //first operation in the CodeBlock that points to the current one (i.e. cb)
    CodeOp* prevFirstOp=firstsInBlocks->pop();

    if(prevFirstOp->isSearchStruct()) {
      if(prevFirstOp->alternative()==firstOp) {
        //firstOp was an alternative to the SearchStruct
        prevFirstOp->setAlternative(alt);
        return;
      }
      auto ss = prevFirstOp->getSearchStruct();
      CodeOp** tgtPtr;
      ALWAYS(ss->getTargetOpPtr<false>(firstOpCopy, tgtPtr));
      ASS_EQ(*tgtPtr, firstOp);
      *tgtPtr=alt;
      if(alt) {
        ASS( (ss->kind==SearchStruct::FN_STRUCT && alt->isCheckFun())
#if GROUND_TERM_CHECK
          || (ss->kind==SearchStruct::GROUND_TERM_STRUCT && alt->isCheckGroundTerm())
#endif
        );
        return;
      }
      for(size_t i=0; i<ss->length(); i++) {
        if(ss->targets[i]!=0) {
          //the SearchStruct still contains something, so we won't delete it
          //TODO: we might want to compress the SearchStruct, if there are too many zeroes
          return;
        }
      }

      //if we're at this point, the SEARCH_STRUCT will be deleted
      firstOp=&ss->landingOp;
      alt=ss->landingOp.alternative();
      ss->destroy();

      //now let's continue as if there wasn't any SEARCH_STRUCT operation:)

      //the SEARCH_STRUCT is never the first operation in the CodeTree
      ASS(firstsInBlocks->isNonEmpty());
      prevFirstOp=firstsInBlocks->pop();
      //there never are two nested SEARCH_STRUCT operations
      ASS(!prevFirstOp->isSearchStruct());
    }

    CodeBlock* pcb=firstOpToCodeBlock(prevFirstOp);

    //operation that points to the current CodeBlock
    CodeOp* pointingOp=0;

    CodeOp* prevAfterLastOp=prevFirstOp+pcb->length();
    CodeOp* prevOp=prevFirstOp;
    while(prevOp->alternative()!=firstOp) {
      ASS_L(prevOp,prevAfterLastOp);
      prevOp++;
    }
    pointingOp=prevOp;

    pointingOp->setAlternative(alt);
    if(pointingOp->isSuccess()) {
      return;
    }

    prevOp++;
    while(prevOp!=prevAfterLastOp) {
      ASS_NEQ(prevOp->alternative(),firstOp);

      if(prevOp->alternative() || prevOp->isSuccess()) {
        //there is an operation after the pointingOp that cannot be lost
        return;
      }
      prevOp++;
    }

    firstOp=prevFirstOp;
    op=pointingOp;
  }
}

//////////////// retrieval ////////////////////

void CodeTree::incTimeStamp()
{
  _curTimeStamp++;
  if(!_curTimeStamp) {
    //handle overflow
    NOT_IMPLEMENTED;
  }
}

}
