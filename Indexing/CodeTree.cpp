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
#include <cstdlib>
#include <cstring>

#include "Debug/Assertion.hpp"
#include "Debug/RuntimeStatistics.hpp"

#include "Lib/Comparison.hpp"
#include "Lib/Environment.hpp"
#include "Lib/Exception.hpp"
#include "Lib/Int.hpp"

#include "Shell/Options.hpp"

#include "Kernel/Clause.hpp"
#include "Kernel/Term.hpp"
#include "Kernel/TermIterators.hpp"

#include "CodeTree.hpp"
#include "CopyPatchJit.hpp"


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

#undef RSTAT_COLLECTION
#define RSTAT_COLLECTION 0

static_assert(sizeof(TermList) == 8, "JIT assumes sizeof(TermList) == 8 for bindings indexing");
static_assert(sizeof(FlatTerm::Entry) == 8, "JIT assumes sizeof(FlatTerm::Entry) == 8 for ft indexing");

namespace Indexing
{

#define GET_CONTAINING_OBJECT_CONST(ContainingClass,MemberField,object) \
  reinterpret_cast<const ContainingClass*>(reinterpret_cast<const char*>(object)-offsetof(ContainingClass,MemberField))

#define GET_CONTAINING_OBJECT(ContainingClass,MemberField,object) \
  reinterpret_cast<ContainingClass*>(reinterpret_cast<char*>(object)-offsetof(ContainingClass,MemberField))

using namespace std;
using namespace Lib;
using namespace Kernel;
static_assert(sizeof(Indexing::CodeTree::CodeOp) == 32,
    "CodeOp layout changed - patchAlternative and emitBlock depend on _altPatchOfs");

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
  default:
    //SEARCH_STRUCT operations in the tree should be handled separately
    //during insertion into the code tree
    ASSERTION_VIOLATION;
  }
}

void CodeTree::dumpAllOpsWithAddr(std::ostream& out) const
{
  // out << "==== CodeTree dump @" << (const void*)this << " ====" << std::endl;
  visitAllOps([&out,this](const CodeTree::CodeOp* op, unsigned depth, bool litStart) {
    for (unsigned i = 0; i < depth; i++) { out << "  "; }
    out << "[op=" << (const void*)op
        << "] mcode=" << (const void*)op->_mcode;
    if (op->alternative()) {
      out << " alt=" << (const void*)op->alternative()
          << " alt_mcode=" << (const void*)op->alternative()->_mcode;
    }
    out << " :: ";
    printOp(out, *op, litStart);
    out << std::endl;
    if (op->isSearchStruct()) {
      const auto* ss = op->getSearchStruct();
      for (size_t i = 0; i < ss->targets.size(); i++) {
        const CodeOp* tgt = ss->targets[i];
        for (unsigned j = 0; j < depth+1; j++) { out << "  "; }
        out << "  target[" << i << "]=" << (const void*)tgt;
        if (tgt) {
          out << " mcode=" << (const void*)tgt->_mcode << " :: ";
          printOp(out, *tgt, litStart);
        }
        out << std::endl;
      }
    }
  });
  out << "==== end dump ====" << std::endl;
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
    case CodeTree::SEARCH_STRUCT: {
      auto ss = op.getSearchStruct();
      out << YELLOW;
      if (ss->kind == CodeTree::SearchStruct::FN_STRUCT) {
        out << "fn";
      } else if (ss->kind == CodeTree::SearchStruct::FN_TABLE) {
        // Sparse: print the live partitions only, keyed by symbol number.
        out << "root table, " << ss->live << " live of " << ss->length();
      } else {
        out << "gt";
      }
      out << " search: " << CRESET;
      for (unsigned i = 0; i < ss->length(); i++) {
        if (ss->kind == CodeTree::SearchStruct::FN_STRUCT) {
          out << functorStr(static_cast<const CodeTree::FnSearchStruct*>(ss)->values[i], litStart);
        } else if (ss->kind == CodeTree::SearchStruct::FN_TABLE) {
          if (ss->targets[i]) {
            out << " " << i << " ";
            printOp(out, *ss->targets[i], false);TODO which one
          }
        } else {
#if GROUND_TERM_CHECK
          out << *static_cast<const CodeTree::GroundTermSearchStruct*>(ss)->values[i];
#else
          ASSERTION_VIOLATION;
#endif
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
  case FN_TABLE:
    delete static_cast<FnTableStruct*>(this);
    break;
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
  case FN_TABLE: {
    if(!insertedOp.isCheckFun()) { return false; }
    unsigned f=insertedOp._arg();
    if constexpr (doInsert) {
      tgt=&static_cast<FnTableStruct*>(this)->slot(f);
      return true;
    } else {
      //  A symbol past the end of the table has no partition. The searched
      //  kinds answer "true, and here is some slot" for an absent key and
      //  leave the caller to find *tgt null or mismatching; there is no slot
      //  to hand out here, so say false. Both callers of the non-inserting
      //  form accept that: matchCode tests the result, and removal only asks
      //  about a symbol it has just walked through.
      if(f>=targets.size()) { return false; }
      tgt=&targets[f];
      return true;
    }
  }
  default:
    ASSERTION_VIOLATION;
  }
}

// expose for ClauseCodeTree.cpp
template bool CodeTree::SearchStruct::getTargetOpPtr<false>(const CodeOp&, CodeOp**&);

CodeTree::CodeOp* CodeTree::SearchStruct::getTargetOp(const FlatTerm::Entry& fte)
{
  //  FN_STRUCT and GROUND_TERM_STRUCT only, and this body is the committed
  //  one, character for character in the code. FN_TABLE is NOT handled here,
  //  on purpose:
  //
  //  This is the JIT's lookup for every searched SearchStruct (through
  //  ssLookupHelper), and on GEO288+1 it is 3.4% of all instructions. A third
  //  kind in this switch cost one instruction per call in the first revision
  //  (GCC tested GROUND_TERM_STRUCT first); an if-chain written to fix that
  //  cost two, through a different register assignment. Both are code-
  //  generation outcomes, not something the source can pin down. Keeping the
  //  function textually identical to the committed one is the only version
  //  that reliably compiles to the committed code.
  //
  //  So the root table is looked up by its two callers instead: the JIT
  //  always through the root dispatch stub (emitSearchStruct guarantees a
  //  root landing stub can never fall back to the generic stub), and the
  //  interpreter in doSearchStruct. Debug asserts if one ever arrives here.
  switch(kind) {
  case FN_STRUCT:
    return static_cast<FnSearchStruct*>(this)->targetOp<false>(fte.fun);
#if GROUND_TERM_CHECK
  case GROUND_TERM_STRUCT:
    if(fte.term.isVar()) { return 0; }
    return static_cast<GroundTermSearchStruct*>(this)->targetOp<false>(fte.term.term());
#endif
  default:
    ASSERTION_VIOLATION;
  }
}

//  Is the partitioned root in use? Decided once per process, and consulted
//  only when a tree receives its first entry, so it is nowhere near a hot
//  path. An environment switch rather than a define so that the two root
//  forms can be compared from ONE binary with identical code layout.
static bool rootTableEnabled()
{
  static const bool on = std::getenv("JIT_NO_ROOT_TABLE") == nullptr;
  return on;
}

CodeTree::FnTableStruct::FnTableStruct()
: SearchStruct(FN_TABLE, INIT_LEN)
{
  targets.resize(INIT_LEN, nullptr);
  tabData=targets.data();
  tabLen=targets.size();
}

/**
 * Slot for symbol @b f, growing the table to cover it.
 *
 * Growth doubles, so a signature that is discovered in increasing symbol
 * order costs amortised O(1) per new symbol rather than a reallocation each.
 * The table is 8 bytes per symbol number up to the largest one inserted:
 * 800 kB for a 100,000-symbol problem, per tree.
 *
 * Growing moves the storage, which invalidates any CodeOp** previously taken
 * from it. That is safe because the only such pointer is the one returned
 * here, and incorporate() stores through it before anything else can grow the
 * table. The mirror fields are refreshed before returning, so machine code
 * that loads them afterwards sees the new storage; no compiled code holds the
 * old address, because the dispatch stub re-reads tabData on every lookup.
 */
CodeTree::CodeOp*& CodeTree::FnTableStruct::slot(unsigned f)
{
  if(f>=targets.size()) {
    size_t newLen=targets.size()*2;
    if(newLen<=f) { newLen=static_cast<size_t>(f)+1; }
    targets.resize(newLen, nullptr);
    tabData=targets.data();
    tabLen=targets.size();
    CopyPatchJit::recordRootGrow(tabLen);
  }
  return targets[f];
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
        if(op->isFail()) {
          shouldBacktrack=true;
          break;
        }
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

//  Hand the JIT's parked backtrack entries to the interpreter.
//
//  The two engines share the entry shape - {tp, CodeOp*}, i.e. BTPoint - so
//  this is a copy with no translation, and it is also why forgetting to call
//  it fails SILENTLY rather than crashing: there is nothing to validate, so
//  the entries are simply never read.
//
//  Reached only from the soft-budget path. A retrieval refused entry to JIT
//  code mid-match still owns live entries in _jitBtBuf, and the interpreter it
//  falls back to reads btStack.
template<bool removing, bool checkRange>
void CodeTree::Matcher<removing, checkRange>::handBacktrackStateToInterpreter()
{
  if constexpr (!removing && !checkRange) {
    static_assert(sizeof(BTPoint) == 16, "JIT backtrack entries must be BTPoints");
    for (BTPoint* p = _jitBtBuf; p != _jitBtCursor; ++p) {
      btStack.push(*p);
    }
    _jitBtCursor = _jitBtBuf;
  }
}

template<bool removing, bool checkRange>
bool CodeTree::Matcher<removing, checkRange>::executeMachineCode()
{
  if constexpr (removing || checkRange) { return execute(); }
  // if (!tree->_clauseCodeTree) { return execute(); }
  if (tree->isEmpty()) { CopyPatchJit::recordEmptyTree(); return false; }
  // Soft code budget: refuse to enter JIT code once this tree has emitted
  // enough. Compilation is only ever triggered from inside JIT execution, so
  // this single check is what bounds the JIT's memory; from here on the tree
  // runs interpreted and the proof search continues normally.
  switch (CopyPatchJit::JIT_MODE) {
    case CopyPatchJit::JitMode::Off:        return execute();
    case CopyPatchJit::JitMode::ClauseOnly: if (!tree->_clauseCodeTree) { return execute(); } break;
    case CopyPatchJit::JitMode::TermOnly:   if ( tree->_clauseCodeTree) { return execute(); } break;
    case CopyPatchJit::JitMode::Both:       break;
  }
  // Soft code budget: refuse to enter JIT code once the process has emitted
  if (CopyPatchJit::outOfBudget()) {
    CopyPatchJit::recordBudgetStop();
    if constexpr (!removing && !checkRange) {
      if (fresh) {
        //  A NEW retrieval that is already over budget. Nothing in _jitBtBuf
        //  belongs to it: the cursor may still carry entries from an earlier
        //  retrieval that was abandoned mid-way, because the only thing that
        //  resets it is the `fresh` branch on the JIT path below, which is
        //  past this point and unreachable once the budget is spent.
        _jitBtCursor = _jitBtBuf;
      } else if (_jitBtCursor != _jitBtBuf) {
        CopyPatchJit::recordBudgetStopLive();
        if (CopyPatchJit::budgetFixOn()) { handBacktrackStateToInterpreter(); }
      }
    }
    return execute();
  }

  //  SAFE POINT. Drain before any JIT code runs: a queued block still has its
  //  no-alt compiled form, whose fail path backtracks instead of trying the
  //  alternative that was just added, so executing it would DROP A MATCH. The
  //  interpreter is unaffected either way (execute() reads op->alternative()
  //  straight from the CodeOp).
  //
  //  Returning early above leaves the queue intact, which is safe for the same
  //  reason: the interpreter does not need it.
  tree->drainReemitQueue();

  // Lazy compilation: compile entry block on first encounter
  if (!entry->_mcode) {
    if (entry != tree->getEntryPoint()) {
      CopyPatchJit::recordEntryNotHead();
      return execute();
    }
    //  lazyCompileBlock, not jitBlock: with a partitioned root the entry is
    //  the table's landingOp, which is not in a CodeBlock and compiles to a
    //  landing stub instead. It handles both forms.
    tree->lazyCompileBlock(entry);
  }
  if (!_jitBtBuf) {
    _jitBtBuf = static_cast<BTPoint*>(malloc(JIT_BT_INIT_CAP * sizeof(BTPoint)));
    _jitBtEnd = _jitBtBuf + JIT_BT_INIT_CAP;
    _jitBtCursor = _jitBtBuf;
  }


  if (!_jitCtx) {
    _jitCtx = malloc(sizeof(JitExecContext));
  }
  auto* ctx = static_cast<JitExecContext*>(_jitCtx);

  // Refresh context every call (handles the case where the entry block was just compiled or the trampoline wasn't available at init() time)
  if (!_jitFn) {
    tree->_cpJit->initContext(*ctx);
    ctx->linfos     = static_cast<void*>(linfos);
    ctx->linfoCnt   = linfoCnt;
    ctx->codeTree   = static_cast<void*>(tree);
    _jitFn = reinterpret_cast<void*>(tree->_cpJit->trampoline());
  }
  ctx->bindings   = bindings.array();
  ctx->entryMcode = entry->_mcode;

  if (fresh) {
    fresh = false;
    _jitBtCursor = _jitBtBuf;
  } else {
    op = nullptr;
  }

  auto jitFn = reinterpret_cast<CopyPatchJit::TrampolineFunc>(_jitFn);

  ctx->ftData   = &(*ft)[0];
  ctx->tp       = tp;
  ctx->btCursor = _jitBtCursor;
  ctx->btBase   = _jitBtBuf;
  ctx->btEnd    = _jitBtEnd;
  ctx->curLInfo = curLInfo;
  ctx->op       = op;
  ctx->matched  = 0;
  ctx->btPops   = 0;
  ctx->blockOps = 0;
  ctx->bailout  = 0;

  jitFn(ctx);
  CopyPatchJit::recordBtPops(ctx->btPops);
  CopyPatchJit::recordBlockOps(ctx->blockOps);

  if (ctx->bailout) {
    // The HARD code budget was hit inside JIT-called code, which cannot throw
    // (its frames carry no unwind info). The JIT left the match through the
    // bailout handler; we are now back in ordinary C++ frames, so throwing
    // here unwinds properly. MainLoop::run turns this into
    // TerminationReason::MEMORY_LIMIT, exactly as an allocator overrun would.
    MEMORY_LIMIT_EXCEEDED;
  }

  // Read back JIT-modified state
  _jitBtBuf    = static_cast<BTPoint*>(ctx->btBase);
  _jitBtCursor = static_cast<BTPoint*>(ctx->btCursor);
  _jitBtEnd    = static_cast<BTPoint*>(ctx->btEnd);
  tp           = ctx->tp;
  op           = static_cast<CodeOp*>(ctx->op);
  curLInfo     = ctx->curLInfo;

  //  The trampoline's total-fail handler can advance to the next query
  //  literal inside a single call, recomputing ftData in a register. Refresh
  //  the member before anything else reads it, or a later read carries on
  //  matching against the previous literal's flat term.
  if (linfoCnt > 0 && curLInfo < linfoCnt) {
    ft = linfos[curLInfo].ft;
  }


  if (ctx->matched) { _matched = true; return true; }
  _matched = false;
  return false;
}

template<bool removing, bool checkRange>
void CodeTree::Matcher<removing, checkRange>::init(CodeTree& tree_, CodeOp* entry_, LitInfoOccupation occupied_, LitInfo* linfos_, size_t linfoCnt_, Stack<CodeOp*>* firstsInBlocks_)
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

  // Reset the JIT backtrack cursor (buffer is kept for reuse)
  if constexpr (!removing && !checkRange) {
    _jitBtCursor = _jitBtBuf;
    // Full JIT context setup is deferred to executeMachineCode() so it picks up freshly-compiled _mcode pointers
    _jitFn = nullptr;  // force re-init on next executeMachineCode() call
  }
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

  const auto& fte=(*ft)[tp];
  // in the removing case we are looking for variants
  // and they match only other variables into variables
  if constexpr (removing) {
    if (fte.term.isTerm()) {
      return false;
    }
  }
  if constexpr (checkRange) {
    if (fte.term.isVar() && !RemovingBase::range.insert(fte.term.var())) {
      return false;
    }
  }
  bindings[op->_arg()]=fte.term;
  tp += fte.cnt;
  // When dealing with HOL we want to avoid binding to
  // any terms that contain loose DB indices.
  return !env.higherOrder() || !fte.term.containsLooseDBIndex();
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckVar()
{
  ASS_EQ(op->_instruction(), CHECK_VAR);

  const auto& fte=(*ft)[tp];
  // in the removing case we are looking for variants
  // and they match only other variables into variables
  if constexpr (removing) {
    if (fte.term.isTerm()) {
      return false;
    }
  }
  tp += fte.cnt;
  return bindings[op->_arg()]==fte.term;
}

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckFun()
{
  ASS_EQ(op->_instruction(), CHECK_FUN);

  auto& fte = (*ft)[tp];
  if (fte.fun!=op->_arg()) {
    return false;
  }
  FlatTerm::expand(fte);
  tp++;
  return true;
}

#if GROUND_TERM_CHECK
template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doCheckGroundTerm()
{
  ASS_EQ(op->_instruction(), CHECK_GROUND_TERM);

  const auto& fte=(*ft)[tp];
  tp += fte.cnt;
  return TermList(op->getTargetTerm())==fte.term;
}
#endif

template<bool removing, bool checkRange>
inline bool CodeTree::Matcher<removing, checkRange>::doSearchStruct()
{
  ASS_EQ(op->_instruction(), SEARCH_STRUCT);

  const auto& fte=(*ft)[tp];
  SearchStruct* ss=op->getSearchStruct();
  //  The root table is looked up here, not in getTargetOp - see there. The
  //  extra test is paid only by interpreted SearchStruct lookups (removal,
  //  and retrievals past the soft code budget).
  op = (ss->kind==SearchStruct::FN_TABLE) ? ss->tableLookup(fte) : ss->getTargetOp(fte);
  if constexpr (removing) {
    RemovingBase::firstsInBlocks->push(op);
  }
  return op;
}

template struct CodeTree::Matcher<true, false>;
template struct CodeTree::Matcher<true, true>;
template struct CodeTree::Matcher<false, false>;

//////////////// auxiliary ////////////////////

CodeTree::CodeTree()
: _curTimeStamp(0), _maxVarCnt(1), _entryPoint(0), _root(0), _entryOp(0), _cpJit(new CopyPatchJit())
{
  // Cap emitted code at a quarter of Vampire's memory limit (-m, in MB).
  // JIT slabs come straight from mmap and are invisible to the allocator's
  // own accounting, so without this a pathological code tree can emit
  // multiple GB and drive the process into the limit. Beyond the cap the
  // tree simply runs interpreted - see CopyPatchJit::outOfBudget.
  size_t limitMB = env.options ? env.options->memoryLimit() : 0;
  if (limitMB) {
    size_t budget = (limitMB << 20) / 4;
    // Never budget past the reserved exec region. Two reasons, the second one
    // being the important one:
    //   1. code emitted beyond the region lands in fallback mappings that
    //      jmp rel32 may not reach, leaving those sites unbound, and
    //   2. slabs carved from the region need no *additional* mapping, so as
    //      long as total emission stays inside it the JIT's virtual footprint
    //      is exactly EXEC_REGION_SIZE - flat, no matter how much code is
    //      emitted or how many trees exist. Vampire's -m check measures
    //      VIRTUAL size, so that flatness is what stops the JIT eating the
    //      memory budget before the prover has done any work.
    if (budget > CopyPatchJit::EXEC_REGION_SIZE) { budget = CopyPatchJit::EXEC_REGION_SIZE; }
    // Process-wide, not per tree: the limit being protected is the process's,
    // so N indexes must share one budget rather than get N of them.
    CopyPatchJit::setCodeBudget(budget);
  }
}

CodeTree::~CodeTree()
{
  static Stack<CodeOp*> top_ops;
  // each top_op is either a first op of a Block or a SearchStruct
  // but it cannot be both since SearchStructs don't occur inside blocks
  top_ops.reset();

  //  structureEntry(), NOT getEntryPoint(): a partitioned root outlives its
  //  last entry, so a tree that is logically empty still owns the table and
  //  must free it here.
  if (CodeOp* top = structureEntry()) { top_ops.push(top); }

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
        onCodeOpDestroying(op);
        if(op->alternative()) {
          top_ops.push(op->alternative());
        }
      }
      cb->deallocate();
    }
  }

  //  The loop above destroyed the root table along with every other
  //  SearchStruct it reached.
  _root = nullptr;
  _entryPoint = nullptr;
  _entryOp = nullptr;

  // Release JIT engine and all its executable memory.
  delete _cpJit;
  _cpJit = nullptr;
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

  static Stack<unsigned> globalCounterparts;
  globalCounterparts.reset();

#if GROUND_TERM_CHECK
  // TODO add LIT_END for the ground term check, but there is also
  // some problem with subsumption resolution with ground literals
  if (trm->ground() && !trm->isLiteral()) {
    code.push(CodeOp::getGroundTermCheck(trm));
    return;
  }
#endif

  if (trm->isLiteral()) {
    auto lit = static_cast<const Literal*>(trm);
    code.push(CodeOp::getTermOp(CHECK_FUN, lit->header()));
  } else {
    code.push(CodeOp::getTermOp(CHECK_FUN, trm->functor()));
  }

  handleSubterms(trm, globalCounterparts);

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
  unsigned* varNumPtr;
  if (varMap.getValuePtr(var,varNumPtr)) {
    *varNumPtr = nextVarNum++;
    code.push(CodeOp::getTermOp(ASSIGN_VAR, *varNumPtr));

    if constexpr (forLits) {
      unsigned* globalVarNumPtr;
      if (globalVarMap.getValuePtr(var,globalVarNumPtr)) {
        *globalVarNumPtr = nextGlobalVarNum++;
      }
      globalCounterparts->push(*globalVarNumPtr);
    }
  } else {
    code.push(CodeOp::getTermOp(CHECK_VAR, *varNumPtr));
  }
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
    auto t = s.term();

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
  EntryOpRefresh refreshOnExit(*this);
  ASS(code.top().isSuccess());

  //  First entry ever: choose the root form. Tested on the two pointers, NOT
  //  on isEmpty() - a partitioned root that has drained is empty but must be
  //  reused, never replaced by a legacy block.
  if(!_root && !_entryPoint) {
    if(rootTableEnabled()) {
      _root=new FnTableStruct();
      CopyPatchJit::recordRootTable();
      //  Fall through. The walk below starts on the table's landingOp and
      //  files this code under its head symbol like any later insertion.
    } else {
      _entryPoint=buildBlock(code, code.length(), 0);
      code.reset();
      return;
    }
  }

#ifdef NO_SEARCH_STRUCTS
  static const unsigned checkFunOpThreshold=UINT16_MAX;
#if GROUND_TERM_CHECK
  static const unsigned checkGroundTermOpThreshold=UINT16_MAX;
#endif
#else
  static const unsigned checkFunOpThreshold=5; //must be greater than 1 or it would cause loops
#if GROUND_TERM_CHECK
  static const unsigned checkGroundTermOpThreshold=3; //must be greater than 1 or it would cause loops
#endif
#endif

  size_t clen=code.length();
  CodeOp** tailTarget = nullptr;
  CodeOp* tailOwner = nullptr;
  bool tailIsAlternative = false;
  size_t matchedCnt;
  ILStruct* lastMatchedILS=0;
  // SearchStruct* modifiedSearchStruct = nullptr;  // Bug 6: track SearchStruct modified by insertion

  {
    //  structureEntry(), not getEntryPoint(): a drained partitioned root is
    //  empty, and insertion must still start on its table.
    CodeOp* treeOp = structureEntry();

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
              tailIsAlternative = false;
              tailOwner = &ss->landingOp;
              // modifiedSearchStruct = ss;   // track which struct gained a new target slot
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
          tailIsAlternative = true;
          tailOwner = treeOp;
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
    tailOwner = treeOp;
    tailIsAlternative = true;
  }
matching_done:

  ASS_L(matchedCnt,clen);
  RSTAT_MCTR_INC("alt split literal", lastMatchedILS ? (lastMatchedILS->depth+1) : 0);

  CodeBlock* rem=buildBlock(code, clen-matchedCnt, lastMatchedILS);
  CodeOp* newFirst = &(*rem)[0];
  *tailTarget = newFirst;

  ASS(tailOwner);
  setReferrer(newFirst, tailOwner);

  //  A previously empty slot of the root table just became a partition.
  //  Nothing compiled needs to hear about it: the root dispatch stub and the
  //  interpreter both read the slot on every lookup.
  if (!tailIsAlternative && tailOwner->isSearchStruct()) {
    SearchStruct* tss = tailOwner->getSearchStruct();
    if (tss->kind == SearchStruct::FN_TABLE) {
      tss->live++;
      CopyPatchJit::recordRootLive(tss->live);
    }
  }

  // if (modifiedSearchStruct && modifiedSearchStruct->landingOp._mcode) {
  //   // SearchStruct was already compiled but its target list changed, meaning we
  //   // have to re-emit so the compiled binary search picks up the new slot.
  //   jitSearchStruct(modifiedSearchStruct);
  // }
  // Binary-patch the owner's embedded alternative immediate so pushAlt/jmpAlt pick up the new block
  if (tailIsAlternative) {
    CodeOp* owner = reinterpret_cast<CodeOp*>(reinterpret_cast<char*>(tailTarget) - offsetof(CodeOp, _alternative));
    patchAlternative(owner);
    ASS_EQ(owner, tailOwner);
  }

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
        freeJitSearchStruct(ss);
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
    patchAlternative(chfOps[i]);
    setReferrer(chfOps[i], &res->landingOp);
  }

  // Install the new SearchStruct into the chain.
  CodeOp* op=&res->landingOp;
  chainStart->setAlternative(op);
  patchAlternative(chainStart);
  setReferrer(op, chainStart);         // op == &res->landingOp
  while(otherOps.isNonEmpty()) {
    CodeOp* next=otherOps.pop();
    op->setAlternative(next);
    patchAlternative(op);
    setReferrer(next, op);
    op=next;
  }
  op->setAlternative(0);
  patchAlternative(op);

}

//////////// removal //////////////
static bool backptrEnabled()
{
  static const bool on = std::getenv("JIT_NO_BACKPTR") == nullptr;
  return on;
}

void CodeTree::optimizeMemoryAfterRemoval(Stack<CodeOp*>* firstsInBlocks, CodeOp* removedOp)
{
  EntryOpRefresh refreshOnExit(*this);
  ASS(removedOp->isFail());
  LOG_OP("Code tree removal memory optimization");
  LOG_OP("firstsInBlocks->size()="<<firstsInBlocks->size());

  CodeOp* op=removedOp;
  ASS(firstsInBlocks->isNonEmpty());
  CodeOp* firstOp=firstsInBlocks->pop();
  for(;;) {
    //  PHASE 1 verification state. Re-set on every iteration: the map entry for
    //  whichever key the scan below will use must be read BEFORE dropReferrer
    //  deletes it.
    CodeOp* mappedReferrer = nullptr;
    bool hadMapping = false;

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
      //  The block survives and no edge changes, so firstOp keeps its entry.
      ASS_EQ(cb,_entryPoint);
      firstOp->makeFail();
      return;
    }

    CodeOp firstOpCopy= *firstOp;

    // Free the JIT code for this block before deallocation
    freeJitBlock(cb);

    //  Read the map for firstOp, then drop it. The comparison happens after the
    //  scan below, by which point this key no longer exists.
    if (backptrEnabled()) {
      hadMapping = _blockReferrer.find(firstOp, mappedReferrer);
    }
    dropReferrer(firstOp);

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
      //  alt becomes the entry point, and the entry point has no referrer:
      //  entries re-read _mcode on every call, so nothing needs unbinding.
      if (alt) dropReferrer(alt);
      _entryPoint=alt ? firstOpToCodeBlock(alt) : 0;
      return;
    }

    //first operation in the CodeBlock that points to the current one (i.e. cb)
    CodeOp* prevFirstOp=firstsInBlocks->pop();

    if(prevFirstOp->isSearchStruct()) {
      if(prevFirstOp->alternative()==firstOp) {
        //firstOp was an alternative to the SearchStruct
        if (alt) setReferrer(alt, prevFirstOp);
        prevFirstOp->setAlternative(alt);
        return;
      }
      auto ss = prevFirstOp->getSearchStruct();
      CodeOp** tgtPtr;
      ALWAYS(ss->getTargetOpPtr<false>(firstOpCopy, tgtPtr));
      ASS_EQ(*tgtPtr, firstOp);
      *tgtPtr=alt;
      //  alt now sits in ss->targets[], so the SS is its referrer.
      if (alt) setReferrer(alt, &ss->landingOp);
      if(alt) {
	      ASS( (ss->kind==SearchStruct::FN_STRUCT && alt->isCheckFun())
        || (ss->kind==SearchStruct::FN_TABLE && alt->isCheckFun())
#if GROUND_TERM_CHECK
        || (ss->kind==SearchStruct::GROUND_TERM_STRUCT && alt->isCheckGroundTerm())
#endif
        );
        // if (ss->landingOp._mcode) { jitSearchStruct(ss); }  // Re-emit: target pointer changed
        return;
      }
      if(ss->kind==SearchStruct::FN_TABLE) {
        //  ROOT TABLE: a partition just emptied and its slot is null again.
        //
        //  Two differences from the searched kinds below. The table is never
        //  destroyed when it runs dry - it is the root, there is nothing above
        //  it to splice an alternative into, and a tree that drains and
        //  refills should not rebuild it - so this always returns. And "is
        //  anything left" is the live count, not a scan: the table is as long
        //  as the largest symbol number ever inserted, and walking it on
        //  every emptied partition would cost more than the removal itself.
        //
        //  refreshEntryOp() reads the same count on the way out, so the tree
        //  reports empty exactly when the last partition goes and no untyped
        //  alternative remains.
        ASS_EQ(ss,_root);
        ASS(firstsInBlocks->isEmpty());
        ASS_G(ss->live,0);
        ss->live--;
        return;
      }
      for(size_t i=0; i<ss->length(); i++) {
        if(ss->targets[i]!=0) {
          //the SearchStruct still contains something, so we won't delete it
          //TODO: we might want to compress the SearchStruct, if there are too many zeroes
          // if (ss->landingOp._mcode) { jitSearchStruct(ss); }  // Re-emit: target slot nulled
          return;
        }
      }

      //if we're at this point, the SEARCH_STRUCT will be deleted
      firstOp=&ss->landingOp;
      alt=ss->landingOp.alternative();
      //  firstOp is now the landingOp, so the scan below looks for whoever
      //  points at IT. Re-read the map for the new key, then drop it - this
      //  overwrites the capture taken above, which is correct.
      hadMapping = _blockReferrer.find(firstOp, mappedReferrer);
      dropReferrer(&ss->landingOp);
      freeJitSearchStruct(ss);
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

    //  PHASE 1: the map must agree with the scan it is meant to replace.
    //  backptr_mismatch must stay 0. Remove this block, and the scan above,
    //  only once that has held on the gates and a sweep.
    {
      if (backptrEnabled()) {
        CopyPatchJit::recordBackptrCheck();
        if (!hadMapping || mappedReferrer != pointingOp) {
          CopyPatchJit::recordBackptrMismatch();
        }
      }
    }

    pointingOp->setAlternative(alt);
    patchAlternative(pointingOp);
    //  alt's incoming edge is now pointingOp.
    if (alt) setReferrer(alt, pointingOp);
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


//////////////// JIT-delegating to CopyPatchJit ////////////////////

void* CodeTree::lazyCompileBlock(CodeOp* firstOp)
{
  if (!firstOp || firstOp->_mcode) return firstOp ? firstOp->_mcode : nullptr;

  // Compile on first encounter, LLVM-style lazy compilation, inspiration from https://llvm.org/docs/tutorial/BuildingAJIT3.html
  // The stencil stub detected null _mcode and called this
  // We compile the block now and the next time the stub dereferences _mcode it will find the compiled code and jump directly
  if (firstOp->isSearchStruct()) {
    //  SearchStruct landing stubs are 16 bytes and emitted once for the SS's
    //  whole lifetime, so there is nothing to gain by deferring them.
    jitSearchStruct(firstOp->getSearchStruct());
    return firstOp->_mcode;
  }


  jitBlock(firstOpToCodeBlock(firstOp));


  return firstOp->_mcode;
}

void CodeTree::jitBlock(CodeBlock* block)
{
  _cpJit->initialize();
  _cpJit->emitBlock(block);
}

void CodeTree::jitSearchStruct(SearchStruct* ss)
{
  _cpJit->initialize();
  _cpJit->emitSearchStruct(ss);
}

void CodeTree::freeJitBlock(CodeBlock* block)
{
  if (!block || block->length() == 0) return;
  //  NOT (*block)[0]._mcode: the out-of-line patch path can have repointed it
  //  at a standalone copy, in which case that frees the copy and leaks the block.
  void* base = CopyPatchJit::blockBase(&(*block)[0]);
  if (base) {
    _cpJit->freeCode(base);
    CopyPatchJit::forgetBlockBase(&(*block)[0]);
    for (size_t i = 0; i < block->length(); i++) {
      (*block)[i]._mcode = nullptr;
    }
  }
}

void CodeTree::freeJitSearchStruct(SearchStruct* ss)
{
  if (!ss) return;
  if (ss->landingOp._mcode) {
    _cpJit->freeCode(ss->landingOp._mcode);
    ss->landingOp._mcode = nullptr;
  }
}

void CodeTree::patchAlternative(CodeOp* op)
{
  //  Only the no-alt tagged form is divertible. Everything else has real ALT
  //  holes and must go through the ordinary immediate rewrite, which is also
  //  what unbinds a bound jmpAlt site.
  if (queueForReemit(op)) return;
  _cpJit->patchAlternative(op);
}
void CodeTree::setReferrer(CodeOp* key, CodeOp* referrer)
{
  if (!backptrEnabled()) return;
  ASS(key);
  ASS(referrer);
  _blockReferrer.set(key, referrer);
  CopyPatchJit::recordBackptrSet();
  CopyPatchJit::recordBackptrPeak(_blockReferrer.size());
}

void CodeTree::dropReferrer(CodeOp* key)
{
  if (!backptrEnabled()) return;
  if (_blockReferrer.remove(key)) {
    CopyPatchJit::recordBackptrRemove();
  }
}

/**
 * Queue op's whole block for re-emission instead of hanging an out-of-line
 * trampoline off it. Returns true iff the caller should skip the out-of-line
 * patch entirely.
 */
bool CodeTree::queueForReemit(CodeOp* op)
{
  if (!CopyPatchJit::reemitOn()) return false;
  if (!op->_mcode) return false;   // never compiled
  if (op->isSearchStruct()) return false;
  if (!op->alternative()) return false;   // still null: nothing to do
  if (!CopyPatchJit::isNoAltTagged(op)) return false; // has real ALT holes

  const unsigned idx = CopyPatchJit::noAltOpIndex(op);
  if (idx == CopyPatchJit::altIndexUnknown()) {
    CopyPatchJit::noteReemitFallback();
    return false; // index did not fit at emission
  }

  CodeOp* head = op - idx;
  //  The head must be a block head we have a recorded base for, or we cannot
  //  free the old allocation and must not move it.
  if (!CopyPatchJit::blockBase(head)) {
    CopyPatchJit::noteReemitFallback();
    return false;
  }
  //  Too large to be worth re-emitting. the cost is linear in block
  //  ops, the benefit is not. Fall back to the out-of-line patch.
  if (firstOpToCodeBlock(head)->length() > CopyPatchJit::reemitBlockOpCap()) {
    CopyPatchJit::noteReemitTooBig();
    return false;
  }
  //  Dedupe: ops are patched repeatedly and one re-emission fixes every op in the
  //  block at once.
  for (size_t i = 0; i < _reemitQueue.size(); i++) {
    if (_reemitQueue[i] == head) return true;
  }
  _reemitQueue.push(head);
  CopyPatchJit::noteReemitQueued();
  return true;
}

/**
 * Re-emit every queued block, then unbind whatever pointed at it, then free the
 * old allocations.
 *
 * WHY THE ORDER. Re-emit before freeing, because freeExec pushes onto the
 * size-class free lists and allocExec pops from them - freeing first would hand
 * the same addresses straight back. Unbind after re-emitting, because a
 * referrer that is ITSELF in the queue comes back with fresh INITIAL-form sites
 * and needs no unbinding, and patchAlternative on such a site is idempotent.
 */
void CodeTree::drainReemitQueue()
{
  if (_reemitQueue.isEmpty()) return;

  static Stack<void*>  oldBases;
  static Stack<CodeOp*> done;
  oldBases.reset(); done.reset();

  //  Phase 1: re-emit. Each block now takes the FULL variant for any op that
  //  has an alternative, so the trampoline never gets created.
  for (size_t i = 0; i < _reemitQueue.size(); i++) {
    CodeOp* head = _reemitQueue[i];
    void* oldBase = CopyPatchJit::blockBase(head);
    if (!oldBase) { CopyPatchJit::noteReemitFallback(); continue; }
    CodeBlock* cb = firstOpToCodeBlock(head);
    oldBases.push(oldBase);
    done.push(head);
    jitBlock(cb);
    CopyPatchJit::noteReemitBlock(cb->length());
  }

  //  Phase 2: unbind the one referrer of each moved block. The immediate it
  //  holds is a CodeOp* and has not changed; what must be undone is any
  //  jmp-rel32 binding to the old address, which is exactly what
  //  patchAlternative's unbind branch does.
  for (size_t i = 0; i < done.size(); i++) {
    CodeOp* referrer = nullptr;
    if (!_blockReferrer.find(done[i], referrer) || !referrer) {
      //  The entry point has no referrer by design, and entries re-read
      //  entry->_mcode on every call, so nothing to do.
      CopyPatchJit::noteReemitNoReferrer();
      continue;
    }
    //  A SearchStruct referrer needs nothing: emitSsDispatchTail loads the
    //  target's _mcode at runtime
    if (referrer->isSearchStruct()) continue;
    _cpJit->patchAlternative(referrer);
  }

  //  Phase 3: nothing points at the old code any more.
  while (oldBases.isNonEmpty()) { _cpJit->freeCode(oldBases.pop()); }

  _reemitQueue.reset();
}

}