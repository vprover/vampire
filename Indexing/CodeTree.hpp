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
 * @file CodeTree.hpp
 * Defines class CodeTree.
 */

#ifndef __CodeTree__
#define __CodeTree__

#include <bit>

#include "Forwards.hpp"

#include "Lib/Allocator.hpp"
#include "Lib/DArray.hpp"
#include "Lib/DHMap.hpp"
#include "Lib/FlexibleTail.hpp"
#include "Lib/Stack.hpp"
#include "Lib/Vector.hpp"

#include "Kernel/FlatTerm.hpp"

#define LOG_OP(x)
//#define LOG_OP(x) std::cout<<x<<std::endl
//#define LOG_OP(x) if(TimeCounter::isBeingMeasured(TC_FORWARD_SUBSUMPTION)) { std::cout<<x<<std::endl; }

#define JIT_LOG 0

#if JIT_LOG
#define JIT_DBG(x) do { x; } while(0);
#else
#define JIT_DBG(x)
#endif

#define GROUND_TERM_CHECK 0

namespace Indexing {

using namespace Lib;
using namespace Kernel;

class CopyPatchJit;    // defined in CopyPatchJit.hpp
struct JitExecContext;  // defined in CopyPatchJit.hpp

class CodeTree
{
public:
  struct ILStruct;
  struct SearchStruct;
  struct CodeOp;

protected:
  /**
  * During the destruction of the CodeTree,
  * onCodeOpDestroying is called on each CodeOp
  * as an opportunity to release dynamically
  * allocated memory "owned" by the particular CodeOp
  * (the details are expected to be descendant specific)
  */
  virtual void onCodeOpDestroying(CodeOp* op) {}
  virtual void printSuccess(std::ostream& out, const CodeOp& op) const {}

public:
  void dumpAllOpsWithAddr(std::ostream &out) const;
  void dumpAllOpsWithAddr() const {dumpAllOpsWithAddr(std::cout); };
  CodeTree();
  virtual ~CodeTree();

  struct LitInfo
  {
    LitInfo() {}
    LitInfo(Clause* cl, unsigned litIndex);
    void dispose();

    static LitInfo getReversed(const LitInfo& li);
    static LitInfo getOpposite(const LitInfo& li);

    /** Index of this LitInfo in the ClauseMatcher object */
    unsigned liIndex;
    /** Index of the literal in the query clause */
    unsigned litIndex;
    FlatTerm* ft;
    bool opposite;
  };

  struct MatchInfo : public FlexibleTail<MatchInfo, TermList>
  {
    /** Index of the matched LitInfo in the EContext */
    unsigned liIndex;
    TermList *bindings() { return flexibleTail(); }

  private:
    void init(ILStruct* ils, unsigned liIndex, DArray<TermList>& bindingArray);

    static MatchInfo* alloc(unsigned bindCnt);

    void destroy(unsigned bindCnt);


    friend struct ILStruct;

    //these functions are deleted as we take care of the MatchInfo initialisation
    //and destruction ourselves
    MatchInfo() = delete;
    ~MatchInfo() = delete;
    void operator delete(void*) = delete;
    void* operator new(size_t,unsigned length) = delete;
  };

  /**
   * Structure with information about an indexed literal
   */
  struct alignas(8) ILStruct
  {
    ILStruct(const Literal* lit, unsigned varCnt, Stack<unsigned>& gvnStack);
    ~ILStruct();
    void putIntoSequence(ILStruct* previous_);

    bool equalsForOpMatching(const ILStruct& o) const;

    void ensureFreshness(unsigned globalTimestamp);

    USE_ALLOCATOR(ILStruct);

    struct GVArrComparator;

    unsigned depth;
    ILStruct* previous;

    unsigned varCnt;

    unsigned* globalVarNumbers;

    unsigned* sortedGlobalVarNumbers;

    /** Permutation that should be applied to bindings so that they will
     *  correspond to the sortedGlobalVarNumbers */
    unsigned* globalVarPermutation;

    unsigned timestamp;
    //from here on, the values are valid only if the timestamp is current

    void addMatch(unsigned liIndex, DArray<TermList>& bindingArray);
    void deleteMatch(unsigned matchIndex);
    MatchInfo*& getMatch(unsigned matchIndex);
    const MatchInfo* getMatch(unsigned matchIndex) const;

    unsigned matchCnt;

    /** all possible lits were tried to match */
    bool visited;
    bool finished;
    bool noNonOppositeMatches;
  private:
    DArray<MatchInfo*> matches;
  };

  enum Instruction
  {
    //it means fail if data==0
    SUCCESS_OR_FAIL = 0,
#if GROUND_TERM_CHECK
    CHECK_GROUND_TERM = FILL,
#endif
    LIT_END = 1,
    CHECK_FUN = 2,
    ASSIGN_VAR = 3,
    CHECK_VAR = 4,
    SEARCH_STRUCT = 5,
  };
  static const unsigned INSTRUCTION_BITS = 3;
  static_assert(SEARCH_STRUCT < 1 << INSTRUCTION_BITS, "Instruction should fit within INSTRUCTION_BITS");
  static_assert(SEARCH_STRUCT <= 7, "emit-time instruction must fit in the alternative tag bits");

  /** Structure containing a single instruction and its arguments */
  struct CodeOp
  {
    template<class T> static CodeOp getSuccess(T* ptr)
    {
      ASS(ptr); //data has to be a non-zero pointer
      CodeOp res;
      res._setData(ptr);
      res._setInstruction(SUCCESS_OR_FAIL);
      ASS(res.isSuccess());
      return res;
    }
    static CodeOp getLitEnd(ILStruct* ils);
    static CodeOp getTermOp(Instruction i, unsigned num);
#if GROUND_TERM_CHECK
    static CodeOp getGroundTermCheck(const Term* trm);
#endif

    bool equalsForOpMatching(const CodeOp& o) const;

    /**
     * Return true iff CodeOp contains a success instruction
     *
     * A success instruction is either SUCCESS or SUCCESS2, because
     * on some architectures, pointers are only 4-byte aligned and
     * the instruction is stored in first three bits.
     */
    inline bool isSuccess() const { static_assert(SUCCESS_OR_FAIL==0); return _instruction()==SUCCESS_OR_FAIL && _content; }
    inline bool isFail() const { static_assert(SUCCESS_OR_FAIL==0); return !_content; }
    inline bool isLitEnd() const { return _instruction()==LIT_END; }
    inline bool isSearchStruct() const { return _instruction()==SEARCH_STRUCT; }
    inline bool isCheckFun() const { return _instruction()==CHECK_FUN; }
#if GROUND_TERM_CHECK
    inline bool isCheckGroundTerm() const { return _instruction()==CHECK_GROUND_TERM; }

    inline const Term* getTargetTerm() const
    {
      ASS(isCheckGroundTerm());
      return _data<const Term>();
    }
#endif

    template<class T> inline T* getSuccessResult() const { ASS(isSuccess()); return _data<T>(); }

    inline ILStruct* getILS() { ASS(isLitEnd()); return _data<ILStruct>(); }
    inline const ILStruct* getILS() const { return _data<ILStruct>(); }

    const SearchStruct* getSearchStruct() const;
    SearchStruct* getSearchStruct();

    inline CodeOp* alternative() const { return _alternative; }
    inline CodeOp*& alternative() { return _alternative; }

    inline void setAlternative(CodeOp* op) { ASS_NEQ(op, this); _alternative=op; }

    void makeFail() { static_assert(SUCCESS_OR_FAIL==0); _content = 0; }

    BITFIELD(64,
      BITFIELD_MEMBER(unsigned, _arg, _setArg, CHAR_BIT * sizeof(uint64_t) - INSTRUCTION_BITS,
      BITFIELD_MEMBER(unsigned, _instruction, _setInstruction, INSTRUCTION_BITS,
      END_BITFIELD
    )))
    static_assert(sizeof(void *) <= sizeof(uint64_t), "must be able to fit a pointer into a 64-bit integer");
    template<class T>
    BITFIELD_PTR_GET(T, _data, INSTRUCTION_BITS)
    template<class T>
    BITFIELD_PTR_SET(T, _setData, INSTRUCTION_BITS)

    // bitfield
    uint64_t _content = 0;

    /**
     * Pointer to an alternative operation
     *
     * If nonzero, either points to the first operation of
     * a @b CodeBlock or to a @b landingOp of a @b SearchStruct.
     */
    CodeOp* _alternative = 0;

    /**
     * Entry point of the machine code for this operation.
     */
    void* _mcode = nullptr;

    /**
     * Offsets (from _mcode) to the 8-byte immediates in the JIT code
     * that hold the alternative CodeOp pointer.  Each jmpAlt/pushAlt
     * call site embeds the alternative as `mov reg, <imm64>`; when the
     * alternative changes, patchAlternative() writes the new value at
     * these offsets-no recompilation needed.
     *
     * Max 4 sites per op (CHECK_VAR has 2 jmpAlt + 2 pushAlt).
     * ALT_PATCH_NONE means the slot is unused.
     */
    static constexpr uint16_t ALT_PATCH_NONE = 0xFFFF;
    uint16_t _altPatchOfs[4] = {ALT_PATCH_NONE, ALT_PATCH_NONE, ALT_PATCH_NONE, ALT_PATCH_NONE};
  };

  /**
   * A search structure that collects alternatives of the same
   * kind (either function symbols or ground terms) and offers
   * more efficient searching and insertion over them.
   */
  struct SearchStruct
  {
    void destroy();
    /**
     * Fills out pointer @b tgt where @b insertedOp should be
     * (or is) inserted in the structure. If @b doInsert is true
     * an entry is inserted if not found.
     */
    template<bool doInsert>
    bool getTargetOpPtr(const CodeOp& insertedOp, CodeOp**& tgt);

    /**
     * Returns code op in the structure matching the content
     * of flat term entry @b ftPos.
     */
    CodeOp* getTargetOp(const FlatTerm::Entry& fte);
    inline size_t length() const { return targets.size(); }

    /**
     * FN_TABLE only: the partition for the symbol at @b ftPos, or 0. No
     * search - one bounds check and one indexed load. Unlike the FN_STRUCT
     * binary search this is EXACT: a non-null result is the block whose first
     * op is CHECK_FUN for precisely this symbol, never a neighbouring slot.
     *
     * Reads the mirror fields rather than @b targets so that the C++ fast
     * path and the machine-code stub execute the same loads.
     */
    inline CodeOp* tableLookup(const FlatTerm::Entry& ftPos) const
    {
      size_t f = ftPos._number();
      return f < tabLen ? tabData[f] : nullptr;
    }

    enum Kind
    {
      FN_STRUCT,
#if GROUND_TERM_CHECK
      GROUND_TERM_STRUCT,
#endif
      /** Direct-indexed by function symbol / literal header. Root only;
       *  see CodeTree::_root. */
      FN_TABLE
    };

    /**
     * Actual code op for this search structure. This construction
     * implies that search structure operations cannot be stored
     * in @b CodeBlock containers.
     */
    CodeOp landingOp;
    Kind kind;

    /**
     * FN_TABLE only. Mirror of targets.data() / targets.size(), refreshed on
     * every growth. They exist because the root dispatch stub addresses them
     * at fixed offsets from &landingOp, and std::vector's layout is not ours
     * to rely on. Unused (null / 0) for the two searched kinds.
     */
    CodeOp** tabData = nullptr;
    size_t tabLen = 0;
    /**
     * FN_TABLE only: number of non-null slots. Lets removal and refreshEntryOp()
     * answer "is anything left" without scanning a table that is as long as
     * the largest symbol number ever inserted.
     */
    size_t live = 0;

    std::vector<CodeOp*> targets;

  protected:
    SearchStruct(Kind kind, size_t length);
  };

  /**
   * The root partition table: targets[f] is the head of the one block chain
   * holding everything whose first op is CHECK_FUN f. See CodeTree::_root.
   */
  struct FnTableStruct
  : public SearchStruct
  {
    FnTableStruct();

    /** Initial slot count. Small: most trees see few distinct head symbols,
     *  and growth is by doubling. */
    static constexpr size_t INIT_LEN = 64;

    /** Slot for symbol @b f, growing the table to cover it. */
    CodeOp*& slot(unsigned f);
  };

  template<SearchStruct::Kind k>
  struct SearchStructImpl
  : public SearchStruct
  {
    SearchStructImpl(size_t length);

    using T = typename std::conditional<k==SearchStruct::FN_STRUCT,unsigned,const Term*>::type;

    /**
     * Tries to find the code op in @b targets at position where @b val is in @b values.
     * If exact code op is not found and @b doInsert is true, an entry is inserted
     * into @b values and @b targets. Otherwise, some code op is returned where
     * the entry should be (or is) stored as an alternative.
     */
    template<bool doInsert> CodeOp*& targetOp(const T& val);

    std::vector<T> values;
  };

  using FnSearchStruct = SearchStructImpl<SearchStruct::FN_STRUCT>;
#if GROUND_TERM_CHECK
  using GroundTermSearchStruct = SearchStructImpl<SearchStruct::GROUND_TERM_STRUCT>;
#endif

  typedef Vector<CodeOp> CodeBlock;
  typedef Stack<CodeOp> CodeStack;
  typedef DArray<TermList> BindingArray;

  /**
   * A set of query literal positions.
   * Positions outside CAPACITY are not represented.
   */
  struct LitInfoOccupation {
    static constexpr unsigned CAPACITY = 64;

    LitInfoOccupation() {}

    inline void occupy(const LitInfo& linfo)
    {
      if (linfo.litIndex < CAPACITY) {
        bitmask |= uint64_t{1} << linfo.litIndex;
      }
    }

    inline bool isOccupied(const LitInfo& linfo) const
    {
      if (linfo.litIndex < CAPACITY) {
        return bitmask & (uint64_t{1} << linfo.litIndex);
      }
      return false;
    }

    inline void occupy(LitInfoOccupation other)
    {
      bitmask |= other.bitmask;
    }

    inline bool isExclusive() const
    {
      return std::has_single_bit(bitmask);
    }

  private:
    uint64_t bitmask = 0;
  };

  // This holds the parts relevant only for Matcher<true,...>
  struct RemovingBase {
    Stack<CodeOp*>* firstsInBlocks;
    size_t initFIBDepth;
    bool matchingClauses;
    DHSet<unsigned, FnvHash, IdentityHash> range;
  };

  struct NonRemovingBase {};

  /**
   * Context for finding matches of literals
   *
   * Here the actual execution of the code of the tree takes place.
   *
   * The object is not initialized not only by constructor, but also by
   * a call to the @b init function (inheritors should implement their
   * own @b init function (possibly with other arguments) that will call
   * this one. After use, the @b deinit function should be called (if
   * present). This allows for reuse of a single object.
   */
  template<bool removing, bool checkRange>
  struct Matcher
    : public std::conditional<removing, RemovingBase, NonRemovingBase>::type
  {
    // we only want to enable checkRange if
    // removing, which works on variables
    static_assert(removing || !checkRange);

    /**
     * Backtracking point for the interpretation of the code tree.
     */
    struct BTPoint
    {
      BTPoint(size_t tp, CodeOp* op) : tp(tp), op(op) {}

      /** Position in the flat term */
      size_t tp;
      /** Pointer to the next operation */
      CodeOp* op;
    };

    struct BTPointRemoving
    {
      BTPointRemoving(size_t tp, CodeOp* op, size_t fibDepth)
      : tp(tp), op(op), fibDepth(fibDepth) {}

      size_t tp;
      CodeOp* op;
      size_t fibDepth;
    };

    inline bool finished() const { return !fresh && !_matched; }
    inline bool matched() const { return _matched && op->isLitEnd(); }
    inline bool success() const { return _matched && op->isSuccess(); }

    bool execute();
    bool executeMachineCode();
    void handBacktrackStateToInterpreter();

    /**
     * Pointer to the current operation
     *
     * Must be initialized by inheritor (either directly or by
     * a call to the @b prepareLiteral function).
     */
    CodeOp* op;

    BindingArray bindings;

    bool keepRecycled() const
    {
      if constexpr (removing) {
        return bindings.keepRecycled() || btStack.keepRecycled()
          || (RemovingBase::firstsInBlocks && RemovingBase::firstsInBlocks->keepRecycled());
      } else {
        return bindings.keepRecycled() || btStack.keepRecycled()
          || _jitBtBuf != nullptr || _jitCtx != nullptr;
      }
    }

    ~Matcher() {
      if (_jitBtBuf) { free(_jitBtBuf); _jitBtBuf = nullptr; }
      if (_jitCtx)   { free(_jitCtx);   _jitCtx = nullptr; }
    }

  protected:
    void init(CodeTree& tree_, CodeOp* entry_, LitInfoOccupation occupied_ = LitInfoOccupation(), LitInfo* linfos_ = 0,
      size_t linfoCnt_ = 0, Stack<CodeOp*>* firstsInBlocks_ = 0);

    bool backtrack();
    bool prepareLiteral();
    bool doAssignVar();
    bool doCheckVar();
    bool doCheckFun();
#if GROUND_TERM_CHECK
    bool doCheckGroundTerm();
#endif
    bool doSearchStruct();

    /**
     * Position in the flat term
     *
     * Must be initialized by inheritor (either directly or by
     * a call to the @b prepareLiteral function).
     */
    size_t tp;
    /**
     * Flat term to be traversed
     *
     * Must be initialized by inheritor (either directly or by
     * a call to the @b prepareLiteral function).
     */
    FlatTerm* ft = nullptr;

    /** the matcher object is initialized but no execution of code was done yet */
    bool fresh;
    bool _matched;

    /** Stack containing backtracking points */
    Stack<std::conditional_t<removing,BTPointRemoving,BTPoint>> btStack;

    /**
     * JIT-unified backtrack buffer.  The JIT pushes/pops directly through
     * r15 (_jitBtCursor) so there is no per-call transfer overhead.
     * Allocated lazily on first JIT entry; kept across Recycled reuses.
     */
    BTPoint* _jitBtBuf = nullptr;
    BTPoint* _jitBtCursor = nullptr;  // next free slot (grows upward)
    BTPoint* _jitBtEnd = nullptr;     // past-the-end of allocation
    static constexpr size_t JIT_BT_INIT_CAP = 4096;

    /**
     * Persistent JIT execution context.  Constant fields (handler pointers,
     * linfos, bindings, entryMcode) are set once in init(); only the
     * per-call fields (op, tp, ftData, btCursor, curLInfo, matched) are
     * updated in executeMachineCode().  Stored as void* because
     * JitExecContext is an incomplete type in this header.
     */
    void* _jitCtx = nullptr;
    void* _jitFn  = nullptr;  // cached trampoline function pointer

    CodeOp* entry;
    CodeTree* tree;

    /**
     * Array of alternative LitInfo objects
     *
     * Must be initialized by inheritor.
     */
    LitInfo* linfos;
    /**
     * Length of the @b linfos array
     *
     * Must be initialized by inheritor.
     */
    size_t linfoCnt;

    /**
     * Currently matched LitInfo object in case LitInfo objects
     * are used (they are not in TermCodeTree::TermMatcher).
     */
    size_t curLInfo;

    /**
     * First executed LitInfo object.
     * We need this value to return only once per SUCCESS CodeOp.
     */
    size_t firstLInfo;

    /**
     * Bit-Mask indicating which LitInfo objects are occupied.
     */
    LitInfoOccupation occupied;
  };

  //////// auxiliary methods //////////

  /**
   * True iff the tree stores nothing.
   *
   * ONE LOAD, in both root forms. This and getEntryPoint() run on every
   * retrieval - executeMachineCode, TermMatcher::init, the index wrappers'
   * emptiness tests - and executeMachineCode alone is entered ~10M times on
   * LCL365-1, so each extra instruction here is ~0.17% of that run. They read
   * _entryOp, which incorporate() and optimizeMemoryAfterRemoval() recompute
   * on every exit (see refreshEntryOp). The debug build checks the cache
   * against the full computation on every call.
   */
  inline bool isEmpty() const
  {
    ASS_EQ(_entryOp, computeEntryOp());
    return !_entryOp;
  }
  /**
   * The op every retrieval and removal starts from. Requires !isEmpty(),
   * exactly as the legacy root always did.
   *
   * Partitioned root: the table's landingOp, a SEARCH_STRUCT op. Everything
   * that walks the tree already handles SEARCH_STRUCT ops generically, so
   * callers need not know which form the root has.
   *
   * A partitioned root that has drained is EMPTY here, so this asserts. Code
   * that must reach the table even then - insertion, the destructor - uses
   * structureEntry() instead.
   */
  inline CodeOp* getEntryPoint() const
  {
    ASS_EQ(_entryOp, computeEntryOp());
    ASS(_entryOp);
    return _entryOp;
  }
  /**
   * The root op whether or not the tree stores anything: the table's
   * landingOp for a partitioned root - which lives as long as the tree - and
   * the first block's head, or null, for the legacy one. Not on any retrieval
   * path.
   */
  inline CodeOp* structureEntry() const
  {
    if (_root) { return &_root->landingOp; }
    return _entryPoint ? &(*_entryPoint)[0] : nullptr;
  }
  /**
   * What _entryOp must equal: structureEntry(), except null when the tree is
   * logically empty. A partitioned root is empty when it has no live
   * partition and no untyped root alternative.
   */
  inline CodeOp* computeEntryOp() const
  {
    if (_root && !_root->live && !_root->landingOp.alternative()) { return nullptr; }
    return structureEntry();
  }
  /**
   * Re-derive _entryOp from the root state. Called on EVERY exit of the two
   * functions that change what isEmpty() or getEntryPoint() would answer -
   * incorporate() and optimizeMemoryAfterRemoval() - through a scope guard, so
   * an early return or an exception cannot leave it stale.
   */
  inline void refreshEntryOp() { _entryOp = computeEntryOp(); }
  /** The scope guard that calls refreshEntryOp(). Declared as the FIRST
   *  statement of incorporate() and optimizeMemoryAfterRemoval(). */
  struct EntryOpRefresh
  {
    explicit EntryOpRefresh(CodeTree& t) : _t(t) {}
    ~EntryOpRefresh() { _t.refreshEntryOp(); }
    EntryOpRefresh(const EntryOpRefresh&) = delete;
    EntryOpRefresh& operator=(const EntryOpRefresh&) = delete;
  private:
    CodeTree& _t;
  };
  /**
   * Can ANY stored entry match a query whose head symbol is @b f?
   *
   * @b f is a function symbol for a TermCodeTree and a literal header for a
   * ClauseCodeTree. False means certainly not, so a caller may skip building
   * the query altogether - the flat term, the matcher, the iterator. True
   * means only "possibly".
   *
   * Partitioned root: exact for the root level - there is a partition for
   * @b f, or an untyped root alternative that could match anything. Legacy
   * root: cannot tell without walking the chain, so it answers true whenever
   * the tree is non-empty. Either way a false is never wrong, which is what
   * makes it safe to use as a pre-filter regardless of the root form.
   */
  inline bool rootMayMatch(unsigned f) const
  {
    if (!_root) { return _entryPoint != nullptr; }
    if (_root->landingOp.alternative()) { return true; }
    return f < _root->tabLen && _root->tabData[f] != nullptr;
  }
  static CodeBlock* firstOpToCodeBlock(CodeOp* op);

  template<class Visitor>
  void visitAllOps(Visitor visitor) const;

  void printOp(std::ostream& out, const CodeOp& op, bool litStart) const;
  void printOps(std::ostream& out, const CodeTree& ct, const CodeStack& st) const;
  friend std::ostream& operator<<(std::ostream& out, const CodeTree& ct);

  //////////// insertion //////////////

  typedef DHMap<unsigned,unsigned, FnvHash, IdentityHash> VarMap;

  template<bool forLits>
  struct Compiler
  {
    Compiler(CodeStack& code);
    void updateCodeTree(CodeTree* tree);

    void nextLit();

    void handleTerm(const Term* trm);
    void handleVar(unsigned var, Stack<unsigned>* globalCounterparts = nullptr);

  private:
    void handleSubterms(const Term* trm, Stack<unsigned>& globalCounterparts);

    CodeStack& code;
    unsigned nextVarNum;
    unsigned nextGlobalVarNum;
    VarMap varMap;
    VarMap globalVarMap;
  };

  using LitCompiler = Compiler<true>;
  using TermCompiler = Compiler<false>;

  static CodeBlock* buildBlock(CodeStack& code, size_t cnt, ILStruct* prev);
  void jitBlock(CodeBlock* block);
  void jitSearchStruct(SearchStruct* ss);
  void freeJitBlock(CodeBlock* block);
  void freeJitSearchStruct(SearchStruct* ss);
  void patchAlternative(CodeOp* op);
  void incorporate(CodeStack& code);
  //  Incoming-edge bookkeeping. Defined in CodeTree.cpp, not here: CopyPatchJit
  //  is incomplete in this header and these call its static counters.
  void setReferrer(CodeOp* key, CodeOp* referrer);
  void dropReferrer(CodeOp* key);

  bool queueForReemit(CodeOp* op);
  void drainReemitQueue();

  /** Block heads awaiting re-emission because one of their ops acquired an
   *  alternative after the block was compiled. Drained at the safe point in
   *  executeMachineCode, BEFORE any JIT code runs: until then the op's compiled
   *  fail path still backtracks instead of trying the new alternative, so
   *  executing it would drop a match. */
  Stack<CodeOp*> _reemitQueue;

  template<SearchStruct::Kind k>
  void compressCheckOps(CodeOp* chainStart);


  //////////// removal //////////////

  void optimizeMemoryAfterRemoval(Stack<CodeOp*>* firstsInBlocks, CodeOp* removedOp);

  void incTimeStamp();

  //////// member variables //////////

  bool _clauseCodeTree = false;
  unsigned _curTimeStamp = 0;

  /** maximal number of local variables in a stored term/literal (always at least 1) */
  unsigned _maxVarCnt = 1;

  /** Legacy root: the first block. Null whenever @b _root is set. */
  CodeBlock* _entryPoint = nullptr;

  /**
   * PARTITIONED ROOT. One sub-tree per head symbol, selected by direct index.
   *
   * WHAT. Instead of a root block whose alternatives chain (and, past five of
   * them, a binary-searched SearchStruct) has to be walked to find the block
   * for the query's head symbol, the root IS a table: _root->targets[f] is the
   * head of the block chain for everything whose first op is CHECK_FUN f. f is
   * the function symbol for a TermCodeTree and the literal header (predicate
   * and polarity) for a ClauseCodeTree. Root ops that are not CHECK_FUN - a
   * variable-rooted term, the empty clause's SUCCESS - hang off
   * _root->landingOp.alternative() exactly as they would off any SearchStruct.
   *
   * WHY IT IS A SearchStruct KIND AND NOT A NEW MECHANISM. The root is then an
   * ordinary SEARCH_STRUCT op, and every walker in the tree - the interpreter,
   * the removing matcher and its firstsInBlocks stack, incorporate(),
   * optimizeMemoryAfterRemoval(), the destructor, ClauseCodeTree::matchCode -
   * already handles those through getTargetOp/getTargetOpPtr. The only things
   * that had to learn about FN_TABLE are getTargetOpPtr (insertion and
   * removal), the interpreter's doSearchStruct (retrieval - getTargetOp itself
   * is kept as committed, see there), the "is this SearchStruct now empty"
   * test in removal, and the JIT's choice of dispatch stub.
   *
   * WHAT IT DOES NOT CHANGE. Each partition is the same block chain the
   * legacy tree would have built for that symbol, in the same insertion
   * order, so retrieval yields the same results in the same order. The one
   * exception is a tree holding BOTH a variable-rooted entry and function-
   * rooted ones: the legacy chain interleaves them in insertion order, the
   * table always tries the function partition first. Demodulation left-hand
   * sides and clause literals are never variables, so neither index can
   * observe it - but it is the reason this is not claimed order-preserving
   * unconditionally.
   *
   * LIFETIME. Created by the first incorporate() and destroyed with the tree;
   * never freed on becoming empty, so a tree that drains and refills does not
   * churn the table. Set JIT_NO_ROOT_TABLE in the environment to keep the
   * legacy root - same binary, for A/B runs.
   */
  SearchStruct* _root;

  /**
   * Cache of computeEntryOp(): the op retrieval starts from, NULL IFF THE TREE
   * IS EMPTY. Read by isEmpty() and getEntryPoint() as a single load.
   *
   * Written only by refreshEntryOp() and the destructor. Valid between
   * mutations, which is the only time anything reads it: nothing inside
   * incorporate() or optimizeMemoryAfterRemoval() calls isEmpty() or
   * getEntryPoint() (insertion walks from structureEntry()).
   */
  CodeOp* _entryOp;

  /** Incoming edge for every reachable block head and SearchStruct landingOp.
   *
   *  Key:   a block head (&(*block)[0]) or a &ss->landingOp
   *  Value: the op referring to it - either an ordinary op whose _alternative
   *         is the key, or a &ss->landingOp meaning the key sits in that
   *         ss->targets[]. Distinguish with value->isSearchStruct(), exactly
   *         as optimizeMemoryAfterRemoval already branches.
   *
   *  _entryPoint's head has NO entry: entries re-read _mcode every call.
   *  Invariant (one incoming edge): at most one entry per key.
   */
  DHMap<CodeOp*, CodeOp*, FnvHash, PtrIdentityHash> _blockReferrer;

  /** Copy-and-patch JIT engine: replaces the old per-block asmjit compilation.
   *  Pointer because CopyPatchJit is an incomplete type in this header. */
  CopyPatchJit* _cpJit;

  //////// lazy JIT compilation //////////

  /** Called by the JIT lazy-compile stub when an uncompiled block
   *  is encountered during matching.  Compiles the block immediately
   *  and returns the fresh _mcode. */
  void* lazyCompileBlock(CodeOp* firstOp);
};

}

#endif // __CodeTree__