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
 * @file CopyPatchJit.hpp
 * Copy-and-patch JIT compiler for CodeTree matching.
 */

#ifndef __CopyPatchJit__
#define __CopyPatchJit__

#include <cstdint>
#include <cstddef>
#include <vector>

#include "Forwards.hpp"
#include "Kernel/FlatTerm.hpp"
#include "Kernel/Term.hpp"
#include "CodeTree.hpp"

namespace Indexing {

//  JitExecContext: the register-file bridge between C++ and JIT code
//  Hot fields are at small rbp-relative offsets
struct JitExecContext {
  FlatTerm::Entry* ftData;     // [rbp +  0]  -> r12
  size_t           tp;         // [rbp +  8]  -> r13
  TermList*        bindings;   // [rbp + 16]  -> r14
  //  Backtrack stack entries are 16-byte {size_t tp, CodeOp* alt} pairs -
  //  the same shape as the interpreter's BTPoint, so a suspended match can be
  //  read by either engine. The pop path resolves alt->_mcode (and lazily
  //  compiles it) rather than the push path.
  void*            btCursor;   // [rbp + 24]  -> r15  (in/out)
  void*            btEnd;      // [rbp + 32]  -> rbx
  void*            btBase;     // [rbp + 40]  (underflow check)
  size_t           curLInfo;   // [rbp + 48]  (loaded on demand)
  void*            op;         // [rbp + 56]  (CodeOp*-in/out)
  uint8_t          matched;    // [rbp + 64]  (out: 1=match, 0=fail)
  uint8_t          _pad[7];    // alignment

  // Handler addresses-loaded by the trampoline, used by stencils
  // via jmp qword ptr [rbp + offset]
  void*            backtrackHandler;  // [rbp + 72]
  void*            successHandler;    // [rbp + 80]
  void*            expandBtFunc;      // [rbp + 88]
  void*            expandStub;        // [rbp + 96] (JIT expand stub-called from pushAlt)

  // Literal iteration fields-used by totalFail handler
  void*            linfos;            // [rbp + 104] (LitInfo* array)
  size_t           linfoCnt;          // [rbp + 112] (number of LitInfos)
  void*            entryMcode;        // [rbp + 120] (entry point _mcode-tree root)
  void*            expandEntryFunc;   // [rbp + 128] (C helper: expand FUN_UNEXPANDED)
  void*            lazyCompileFunc;   // [rbp + 136] (C helper: lazy-compile uncompiled blocks)
  void*            codeTree;          // [rbp + 144] (CodeTree* for lazy compilation callbacks)
  void*            lazyCompileStub;   // [rbp + 152] (JIT stub that calls lazyCompileFunc)

  // PLT-style binding of jmpAlt sites
  void*            bindJmpAltFunc;    // [rbp + 160] (C helper: resolve target + patch site to jmp rel32)
  void*            bindJmpAltStub;    // [rbp + 168] (JIT stub called from initial-form jmpAlt sites)
  size_t           btPops;            // [rbp + 176] (out: backtrack pops during this invocation)

  // Data-driven SearchStruct dispatch
  void*            ssLookupFunc;      // [rbp + 184] (C helper: binary search over ss values[]/targets[])
  void*            ssDispatchStub;    // [rbp + 192] (shared JIT stub entered from 16-byte SS landing stubs)
  uint8_t          bailout;           // [rbp + 200] out: hard code budget hit
  uint8_t          _pad2[7];          // alignment ([rbp + 201..207])
  void*            exitHandler;       // [rbp + 208] trampoline epilogue
  //  Per-invocation accumulator for the block-entry weighted op count: every
  //  compiled block HEAD adds its own length here, so one add per block entry
  //  stands in for emitOpsExecInc's 13 bytes on every op. Drained into the
  //  global counters by recordBlockOps after the trampoline returns, exactly
  //  as btPops is. JIT_RATE_COUNTERS only.
  size_t           blockOps;          // [rbp + 216] (out: sum of block lengths over entries)
};

static_assert(offsetof(JitExecContext, ftData)           ==  0, "");
static_assert(offsetof(JitExecContext, tp)               ==  8, "");
static_assert(offsetof(JitExecContext, bindings)         == 16, "");
static_assert(offsetof(JitExecContext, btCursor)         == 24, "");
static_assert(offsetof(JitExecContext, btEnd)            == 32, "");
static_assert(offsetof(JitExecContext, btBase)           == 40, "");
static_assert(offsetof(JitExecContext, curLInfo)         == 48, "");
static_assert(offsetof(JitExecContext, op)               == 56, "");
static_assert(offsetof(JitExecContext, matched)          == 64, "");
static_assert(offsetof(JitExecContext, backtrackHandler) == 72, "");
static_assert(offsetof(JitExecContext, successHandler)   == 80, "");
static_assert(offsetof(JitExecContext, expandBtFunc)     == 88, "");
static_assert(offsetof(JitExecContext, expandStub)       == 96, "");
static_assert(offsetof(JitExecContext, linfos)           == 104, "");
static_assert(offsetof(JitExecContext, linfoCnt)         == 112, "");
static_assert(offsetof(JitExecContext, entryMcode)       == 120, "");
static_assert(offsetof(JitExecContext, expandEntryFunc)  == 128, "");
static_assert(offsetof(JitExecContext, lazyCompileFunc)  == 136, "");
static_assert(offsetof(JitExecContext, codeTree)         == 144, "");
static_assert(offsetof(JitExecContext, lazyCompileStub)  == 152, "");
static_assert(offsetof(JitExecContext, bindJmpAltFunc)   == 160, "");
static_assert(offsetof(JitExecContext, bindJmpAltStub)   == 168, "");
static_assert(offsetof(JitExecContext, btPops)           == 176, "");
static_assert(offsetof(JitExecContext, ssLookupFunc)     == 184, "");
static_assert(offsetof(JitExecContext, ssDispatchStub)   == 192, "");
static_assert(offsetof(JitExecContext, bailout)          == 200, "");
static_assert(offsetof(JitExecContext, exitHandler)      == 208, "");
static_assert(offsetof(JitExecContext, blockOps)         == 216, "");


// --------------------------------------------------------------------------
//  Hole: a patchable location within a compiled stencil.
// --------------------------------------------------------------------------
struct StencilHole {
  enum Kind : uint8_t {
    ALT_PTR,         // 8 bytes: CodeOp* alternative (for jmpAlt; site head is bindable)
    ALT_PTR_PUSH,    // 8 bytes: CodeOp* alternative (for pushAlt)
    FUNCTOR_IMM32,   // 4 bytes: functor/header number. Unused since CHECK_FUN
                     //   moved to the fused compare below; kept so the older
                     //   stencil can be reinstated without renumbering.
    //  4 bytes each: (functor << ENTRY_TAG_BITS) | FUN, and the same with
    //  FUN_UNEXPANDED. Compared against the whole low 32 bits of a
    //  FlatTerm::Entry in ONE instruction. Exactly equivalent to the old
    //  extract-tag/compare + extract-functor/compare pair, because the tag is
    //  Entry bits 0-2, _number is bits 3-31, and the old sequence already
    //  discarded bits 32-63. See compileStencilCheckFun.
    FUN_TAGGED_IMM32,
    FUN_UNEXP_TAGGED_IMM32,
    VAR_BYTE_OFS,    // 4 bytes: var * sizeof(TermList)  (multiple sites)
    GROUND_TERM_PTR, // 8 bytes: Term* for CHECK_GROUND_TERM
    OP_IMM_PTR,      // 8 bytes: CodeOp* for reading _content/writing op
    NEXT_REL32,      // 4 bytes: rel32 jump to next stencil (patched at layout)
    BLOCK_LEN_IMM32, // 4 bytes: this block's op count, for the head counter
  };
  Kind     kind;
  uint16_t offset;  // byte offset within stencil bytes
};

struct Stencil {
  std::vector<uint8_t>    code;
  std::vector<StencilHole> holes;

  // Quick access to the total number of ALT_PTR + ALT_PTR_PUSH holes
  // (needed to set up _altPatchOfs on the CodeOp after emission)
  uint8_t altHoleCount = 0;
};

struct EmittedBlock {
  void*    base    = nullptr;   // start of executable memory
  size_t   size    = 0;         // total bytes
  bool     dirty   = true;      // needs re-emission before next use
};

//  Process-wide code-budget counters. Declared here (rather than kept in the
//  .cpp) so the hot predicates above can be inlined at their call sites.
namespace JitBudget {
  extern size_t emittedTotal;   // bytes handed out by allocExec, process-wide
  extern size_t codeBudget;     // cap; see CopyPatchJit::setCodeBudget
}

class CopyPatchJit {
public:
  CopyPatchJit();
  ~CopyPatchJit();
  static void printJitStats(std::ostream& out);
  /** Accumulate the per-invocation backtrack-pop count read back from the
   *  JitExecContext into the global JITSTATS counters. Called from
   *  Matcher::executeMachineCode after the trampoline returns. */
  static void recordBtPops(size_t n);
  /** Accumulate the per-invocation block-entry weighted op count read back from
   *  the JitExecContext. Same contract as recordBtPops: called from
   *  Matcher::executeMachineCode after the trampoline returns. */
  static void recordBlockOps(size_t n);
  /** Count one soft-budget refusal (a JIT entry declined because this tree
   *  has emitted its full code budget). Called from CodeTree. */
  static void recordBudgetStop();
  static void recordBudgetStopLive();
  static bool budgetFixOn();

  //  Prefetch of the pushed alternative's _mcode line at every backtrack push
  //  Default on; JIT_NO_PREFETCH (any value) turns it off in the same binary.
  //  Read once at startup.
  static const bool s_prefetchOn;
  static bool prefetchOn() { return s_prefetchOn; }

  //  Block-base bookkeeping. CodeOp::_mcode is NOT a reliable block base: the
  //  out-of-line patch path repoints a head's _mcode at a standalone copy.
  static void* blockBase(const void* firstOp);
  static void forgetBlockBase(const void* firstOp);

  static void recordEntryNotHead();
  static void recordBackptrPeak(size_t liveEntries);
  static void recordBackptrSet();
  static void recordBackptrRemove();
  static void recordBackptrCheck();
  static void recordBackptrMismatch();
  static void recordEmptyTree();

  //  Partitioned root (CodeTree::_root). Structural and always on: they fire
  //  on insertion, never per retrieval. The per-retrieval root counters
  //  (root_stub_lookups/hits) are counted inside the dispatch stub itself,
  //  behind JIT_RATE_COUNTERS.
  static void recordRootTable();              // a tree built a root table
  static void recordRootGrow(size_t len);     // the table was reallocated to len slots
  static void recordRootLive(size_t live);    // a partition was added; live is the new count

    //  Re-emission of a block whose op acquired an alternative late (JIT_REEMIT).
  static bool     reemitOn();
  static bool     isNoAltTagged(const CodeTree::CodeOp* op);
  static unsigned noAltOpIndex(const CodeTree::CodeOp* op);
  static unsigned altIndexUnknown();
  static void     noteReemitQueued();
  static void     noteReemitFallback();
  static void     noteReemitNoReferrer();
  static void     noteReemitBlock(size_t bytes);
  static size_t reemitBlockOpCap();
  //  T2a residency probe: dead padding per emitted block, past the backtrack
  //  stub where nothing jumps. JIT_PAD_BYTES (fixed) and JIT_PAD_PCT (share of
  //  the block's own size) - 0 by default, so an unset environment is today's
  //  behaviour. See the comment above padBytesFixed in the .cpp for why it
  //  cannot live inside a stencil.
  static size_t padBytesFixed();
  static size_t padBytesPct();
  static void   noteReemitTooBig();

  // Non-copyable
  CopyPatchJit(const CopyPatchJit&) = delete;
  CopyPatchJit& operator=(const CopyPatchJit&) = delete;

  void initialize();
  void emitBlock(CodeTree::CodeBlock* block);
  void emitSearchStruct(CodeTree::SearchStruct* ss);
  void patchAlternative(CodeTree::CodeOp* op);

  /** Free a JIT allocation previously returned by allocExec.
   *  Called by CodeTree when a block or SearchStruct is removed from the tree.
   */
  void freeCode(void* mcodePtr);

  //  target: the code address to start at (a fresh retrieval: the entry op's
  //  _mcode), or nullptr to resume from the backtrack buffer.
  typedef void (*TrampolineFunc)(JitExecContext*, void* target);
  TrampolineFunc trampoline() const { return _trampoline; }

  void* backtrackHandler() const { return _backtrackHandler; }
  void* successHandler()   const { return _successHandler; }

  void initContext(JitExecContext& ctx) const {
    ctx.backtrackHandler = _backtrackHandler;
    ctx.successHandler   = _successHandler;
    ctx.expandBtFunc     = reinterpret_cast<void*>(&expandBtBufferHelper);
    ctx.expandStub       = _expandStub;
    ctx.expandEntryFunc  = reinterpret_cast<void*>(&expandEntryHelper);
    ctx.lazyCompileFunc  = reinterpret_cast<void*>(&lazyCompileHelper);
    ctx.lazyCompileStub  = _lazyCompileStub;
    ctx.bindJmpAltFunc   = reinterpret_cast<void*>(&bindJmpAltHelper);
    ctx.bindJmpAltStub   = _bindJmpAltStub;
    ctx.ssLookupFunc     = reinterpret_cast<void*>(&ssLookupHelper);
    ctx.ssDispatchStub   = _ssDispatchStub;
    ctx.bailout          = 0;
    ctx.exitHandler      = _exitHandler;
  }

  void releaseAll();
  bool isInitialized() const { return _initialized; }
  /** Process-unique id of this instance's current trampoline and stubs, set
   *  by initialize() (0 while uninitialised). A matcher's JitExecContext
   *  caches handler addresses; it is valid for a tree exactly while the
   *  serial it was filled from equals that tree's. Unlike comparing pointers,
   *  this cannot be fooled by a new instance or trampoline landing at a
   *  recycled address. */
  uint64_t serial() const { return _serial; }

  //  ---- emitted-code budget --------------------------------------------
  //  JIT slabs are mmap'd directly, so they are invisible to Vampire's own
  //  -m accounting: without a cap, a pathological code tree can emit
  //  multiple GB (11.3 GB observed on LCL651+1.001) and push the process
  //  into the memory limit - where an exception thrown through JIT frames
  //  (which carry no unwind info) crashes instead of unwinding.
  //
  //  Two thresholds, both against cumulative bytes handed out by allocExec:
  //    soft (outOfBudget)     - checked at executeMachineCode entry. Refuses
  //                             to ENTER JIT code, so no further compilation
  //                             can be triggered from anywhere; the tree
  //                             keeps working, interpreted, and the run
  //                             continues normally.
  //    hard (budgetExhausted) - checked inside the JIT-called helpers. Only
  //                             reachable if a single match doubles the
  //                             whole budget; sets ctx->bailout so that C++
  //                             (which has unwind info) can throw.
  //  Set from CodeTree's constructor as a fraction of -m; the default below
  //  applies when no limit is known.
  //  Both the budget and the exec region are PROCESS-WIDE, not per instance.
  //  Every CodeTree owns a CopyPatchJit, so per-instance state multiplied the
  //  cost by the number of live indexes: two trees meant two 2 GiB
  //  reservations (4 GiB of virtual charge before a single inference) and two
  //  independent budgets, letting the process emit 2 x the intended cap.
  //  Sharing them makes both quantities properties of the process, which is
  //  the unit Vampire's -m limit actually applies to.
  static constexpr size_t CODE_BUDGET_DEFAULT = size_t(1) << 30;   // 1 GiB
  static constexpr size_t EXEC_REGION_SIZE    = size_t(1) << 30;   // 1 GiB
  static void   setCodeBudget(size_t bytes);
  static size_t codeBudget()   { return JitBudget::codeBudget; }
  static size_t emittedTotal() { return JitBudget::emittedTotal; }
  //  These two MUST stay inline and header-visible. executeMachineCode calls
  //  outOfBudget() on every retrieval; with the definition in the .cpp it
  //  becomes a cross-TU call that cannot be inlined, and that alone measured
  //  ~3% of runtime on GRP767-1 (11.45 G -> 11.79 G cycles at unchanged
  //  instruction count and cache misses).
  static bool   outOfBudget()     { return JitBudget::emittedTotal >= JitBudget::codeBudget; }
  static bool   budgetExhausted() { return JitBudget::emittedTotal >= 2 * JitBudget::codeBudget; }
  void*  bailoutHandler()  const { return _bailoutHandler; }
  enum class JitMode : uint8_t { Off, ClauseOnly, TermOnly, Both };
  
  static constexpr JitMode JIT_MODE =
  #if   defined(JIT_MODE_OFF)
        JitMode::Off;          // interpreter everywhere (JIT built but dormant)
  #elif defined(JIT_MODE_CLAUSE_ONLY)
        JitMode::ClauseOnly;   // subsumption only  (ClauseCodeTree)
  #elif defined(JIT_MODE_TERM_ONLY)
        JitMode::TermOnly;     // demodulation only (TermCodeTree)
  #else
        JitMode::Both;
  #endif
    static const char* jitModeName();

  static void expandBtBufferHelper(JitExecContext* ctx);
  static void expandEntryHelper(FlatTerm::Entry* entry);
  static void* lazyCompileHelper(JitExecContext* ctx, CodeTree::CodeOp* alt);
  /** Resolve a jmpAlt dispatch: compile the alternative if needed and, when
   *  safe, patch the calling site into a direct 'jmp rel32' (PLT-style lazy
   *  binding). Returns the target mcode, or nullptr -> stub backtracks. */
  static void* bindJmpAltHelper(JitExecContext* ctx, CodeTree::CodeOp* alt, void* retAddr);
  /** Data-driven SearchStruct lookup: binary search over the (mutable)
   *  values[]/targets[] vectors. Called from the shared ssDispatchStub with
   *  the live register-file values of ftData/tp passed as arguments.
   *  Returns the matching target CodeOp* or nullptr(not found/not a fun). */
  static CodeTree::CodeOp* ssLookupHelper(JitExecContext* ctx, CodeTree::CodeOp* landingOp,
                                          FlatTerm::Entry* ftData, size_t tp);

private:
  void compileTrampoline();
  void compileStencilCheckFun(bool hasAlt, bool isHead);
  void compileStencilCheckGroundTerm(bool hasAlt, bool isHead);
  void compileStencilAssignVar(bool hasAlt, bool isHead);
  void compileStencilCheckVar(bool hasAlt, bool isHead);
  void compileStencilSuccessOrFail(bool hasAlt, bool isHead);
  void compileStencilLitEnd(bool hasAlt, bool isHead);
  void compileExpandStub();
  void compileLazyCompileStub();
  void compileBindJmpAltStub();
  void compileSsDispatchStub();
  void compileRootDispatchStub();
  void emitSsDispatchTail(void* asm_ptr);

  void emitPushAlt(void* assembler_ptr, Stencil& s, size_t baseOffset, bool hasAlt);
  void emitJmpAlt(void* assembler_ptr, Stencil& s, size_t baseOffset, bool hasAlt);
  void emitNextJump(void* assembler_ptr, Stencil& s, size_t baseOffset);
  void* allocExec(size_t userSize);
  void  freeExec(void* ptr);

  // TODO revise this strategy, i feel like this is not optimal
  // Segregated free-list allocator for executable memory
  //
  // Each JIT allocation is prepended with a 16-byte header storing the size-class bucket size.
  // On free, the header is read to determine the class and the block is pushed onto a per-class single-linked free list.
  // The next-pointer is stored in the (now-dead) user-data region.

  static constexpr size_t ALLOC_HEADER_SIZE = 16;   // prepended to every alloc

  // Size classes (total bytes including header)
  static constexpr size_t NUM_SIZE_CLASSES = 8;
  static constexpr size_t SIZE_CLASS_SIZES[NUM_SIZE_CLASSES] = {
    64, 128, 256, 512, 1024, 2048, 4096, 8192
  };

  static size_t sizeClassIndex(size_t totalSize);
  static size_t sizeClassBucket(size_t classIdx, size_t totalSize);

  struct FreeNode { FreeNode* next; };
  FreeNode* _freeLists[NUM_SIZE_CLASSES] = {};

  struct ExecSlab {
    void*  base;
    size_t capacity;
    size_t used;
    size_t liveCount;   // number of live (non-freed) allocations in this slab
    bool   inRegion;    // carved from the reserved exec region(not individually unmapped)
  };
  std::vector<ExecSlab> _slabs;
  static constexpr size_t SLAB_SIZE = 4 * 1024 * 1024;  // 4 MB per slab (2 MB-multiple for THP)

  // One large reserved RWX mapping (Linux): all slabs are carved from it so
  // every pair of code addresses is within +-2 GB, guaranteeing that bound
  // 'jmp rel32' sites can always reach their targets. MAP_NORESERVE: untouched
  // pages cost nothing. Non-Linux/mmap-failure falls back to per-slab
  // mappings; the binder then checks reachability per site and simply skips
  // binding when out of range(correct, just unbound).
  //  Region state lives in file-scope statics in CopyPatchJit.cpp; these
  //  helpers just reach it. Not thread-safe: Vampire's portfolio mode forks
  //  rather than threads, so there is never more than one prover per address
  //  space. If that ever changes, these need a mutex.
  static void ensureExecRegion();

  ExecSlab* findSlab(void* ptr);

  void* slabAlloc(size_t size);
  void  ensureSlabSpace(size_t size);

  bool _initialized = false;
  //  [hasAlt][isHead][instruction]. The isHead dimension carries the
  //  block-head counter INSIDE the stencil, which is why it is a variant
  //  rather than a prologue prepended in emitBlock: _mcode stays the stencil
  //  base, so _altPatchOfs[0..2] (stencil-relative, read as _mcode + ofs by
  //  patchAlternative) and _altPatchOfs[3] (offset to the successor) remain
  //  correct with no arithmetic anywhere. Compiled once at initialize().
  Stencil _stencils[2][2][7];

  TrampolineFunc _trampoline = nullptr;
  uint64_t _serial = 0;   // see serial()

  // Handler addresses within the trampoline
  void* _backtrackHandler  = nullptr;
  void* _successHandler    = nullptr;
  void* _totalFailHandler  = nullptr;

  // Trampoline executable memory
  void* _trampolineBase = nullptr;
  size_t _trampolineSize = 0;

  void* _expandStub = nullptr;
  void* _lazyCompileStub = nullptr;
  void* _bindJmpAltStub = nullptr;
  void* _ssDispatchStub = nullptr;
  //  Shared body of the root partition table's landing stub: the same job as
  //  _ssDispatchStub with the C call and the binary search replaced by an
  //  inline bounds check and indexed load. See compileRootDispatchStub.
  void* _rootDispatchStub = nullptr;
  void* _exitHandler = nullptr;   // trampoline's epilogue, target of the above
  void* _bailoutHandler = nullptr;

  uint8_t* emitOutOfLineOp(CodeTree::CodeOp& op, uint8_t* successor);

};

} // namespace Indexing

#endif // __CopyPatchJit__