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
 * @file CopyPatchJit.cpp
 * Copy-and-patch JIT compiler for CodeTree matching.
 */

#include "CopyPatchJit.hpp"

#include "Lib/Vector.hpp"
#include "Kernel/FlatTerm.hpp"
#include "Kernel/Term.hpp"

#include <asmjit/core/codeholder.h>
#include <asmjit/x86/x86assembler.h>
#include <asmjit/core.h>

#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <unordered_map>

#ifdef __linux__
  #include <sys/mman.h>
  #include <unistd.h>
#elif defined(_WIN32)
  #include <windows.h>
#elif defined(__APPLE__)
  #include <sys/mman.h>
  #include <unistd.h>
#endif
//  Diagnostics: perf map (JIT_PERF_MAP) and JITSTATS counters
#include <cstdio>
#include <cstdarg>
#include <unistd.h>
#include <ostream>

namespace {
inline void perfMapAdd(const void* addr, size_t size, const char* fmt, ...)
{
  static const bool enabled = std::getenv("JIT_PERF_MAP") != nullptr;
  if (!enabled) return;
  static FILE* f = [] {
    char path[64];
    std::snprintf(path, sizeof path, "/tmp/perf-%d.map", (int)getpid());
    return std::fopen(path, "w");
  }();
  if (!f) return;
  char name[128];
  va_list ap; va_start(ap, fmt);
  std::vsnprintf(name, sizeof name, fmt, ap);
  va_end(ap);
  std::fprintf(f, "%zx %zx %s\n", (size_t)addr, size, name);
  std::fflush(f);   // vampire may exit via the instruction-limit path
}
static unsigned long g_emitGen = 0;

//  _altPatchOfs[0] of an op emitted from the no-alt stencil variant, which has
//  no ALT holes; slot 1 then holds its index in the block and slot 3 its
//  emitted size. Distinct from ALT_PATCH_NONE and from any real hole offset.
static constexpr uint16_t ALT_NOALT_TAG = 0xFFFE;


//  Offset from the start of a jmpAlt site (the movabs) to the return address
//  pushed by its 'call [rbp+bindJmpAltStub]'. All sites share one layout, so it
//  is measured once in emitJmpAlt and asserted on every later emission.
static size_t s_jmpAltRetOfs = 0;

struct JitStats {
  size_t emitBlocks = 0, emitBytes = 0, emitOps = 0;
  size_t ssEmits = 0, ssBytes = 0;
  size_t ssLookups = 0, ssFound = 0;
  size_t ssDirectStubs = 0;    // landing stubs using the direct jmp rel32 form
  size_t ssIndirectStubs = 0;  // landing stubs left on jmp [rbp + ssDispatchStub]

  //  Partitioned root (CodeTree::_root).
  size_t rootTables = 0;       // trees that built a root table
  size_t rootGrows = 0;        // table reallocations, all trees
  size_t rootLenPeak = 0;      // longest table any tree reached, in slots (8 bytes each)
  size_t rootLivePeak = 0;     // most live partitions any ONE tree held at once
  size_t rootLandIndirect = 0; // root landing stubs that reach the dispatch stub
                               //   through rax (rel32 out of range). Expected 0.
  //  Counted in the root dispatch stub, JIT_RATE_COUNTERS only.
  size_t rootStubLookups = 0;
  size_t rootStubHits = 0;
  size_t frees = 0;
  size_t patchAltCalls = 0, patchAltStores = 0;
  size_t lazyCompiles = 0;
  size_t slabsMapped = 0, slabBytes = 0;
  size_t jitInstances = 0;     // CodeTrees that initialised the JIT

  size_t reemitQueued = 0;     // blocks queued for re-emission on a late alternative
  size_t reemitBlocks = 0;     // blocks actually re-emitted
  size_t reemitOps = 0;        // OPS re-emitted by the queue (not bytes)
  size_t reemitTooBig = 0;     // late alternatives on blocks over the op cap
  size_t reemitFallback = 0;   // late alternatives that fell back to the out-of-line patch
  size_t reemitNoReferrer = 0; // re-emitted blocks with no recorded referrer (entry point, or a gap)
  size_t entryNotHead = 0;     // calls whose entry op is not the tree's entry point and
                               //   has no code yet (ClauseCodeTree enters at
                               //   litEndOp+1); these run interpreted
  size_t backptrPeak = 0;      // largest live entry count any ONE tree reached
  size_t backptrRemoves = 0;   // keys dropped; should track frees, cf unbinds
  size_t backptrChecks = 0;    // removals that cross-checked map against scan
  size_t backptrMismatch = 0;  // TRIPWIRE: map disagreed with the scan. Must be 0.
  size_t backptrSets = 0;      // setReferrer calls, re-points included
  size_t treeEmpty = 0;        // calls on an empty tree

  // PLT-style binding of jmpAlt sites
  size_t bindCalls = 0;        // trips through the bind stub (once per site per bind epoch)
  size_t binds = 0;            // sites patched to direct 'jmp rel32'
  size_t unbinds = 0;          // bound sites restored to initial form by patchAlternative
  size_t bindUnreachable = 0;  // target outside +-2 GB: left unbound (fallback slabs only)

  size_t execRegionMB = 0;     // size of the reserved exec region actually obtained
  size_t budgetStops = 0;      // times the soft code budget refused a JIT entry
  size_t budgetStopsLive = 0;  // of those, the ones holding live JIT backtrack
                               // entries that had to be migrated

  //  Tripwires - all should stay 0 in a healthy run
  size_t funcTooWide = 0;      // functor >= 2^29: the fused CHECK_FUN immediate
                               //   would wrap (see taggedFunctorImm)
  size_t bindBadSite = 0;      // site head bytes unexpected: refused to patch
  size_t patchBadSite = 0;     // patchAlternative met unexpected head bytes: refused
  size_t budgetBailouts = 0;   // hard budget aborted a match mid-flight

  //  Execution counters: JIT_RATE_COUNTERS or JIT_GATE_COUNTERS builds only
  //  (opsExec: JIT_RATE_COUNTERS only).
  size_t btPops = 0;           // backtrack-stack pops resumed by the bt handler
  size_t opsExec = 0;          // entries into a compiled op
  size_t blockOps = 0;         // block length summed over block-head entries
                               //   (see emitBlockHeadCounter)

  size_t emitOpsByKind[7] = {0};
  size_t emitBytesByKind[7] = {0};
  size_t altNull = 0, altNonNull = 0;
  size_t altFirstAppear = 0;   // ops emitted null that later got an alternative
  size_t oolPatches = 0;       // out-of-line op copies installed
  size_t oolBytes = 0;         // bytes in those copies (NOT counted in emitBytes)
  size_t oolUnreachable = 0;   // copy or successor outside +-2 GB: UNSOUND (must stay 0)
  size_t oolFailed = 0;        // could not emit the copy: UNSOUND (must stay 0)
  size_t altLostPatch = 0;     // late alternative with nowhere to go: UNSOUND (must stay 0)
  size_t ssLenHist[7] = {0};
};

JitStats g_jitStats;

//  Process-wide executable-memory state. Every CodeTree owns a CopyPatchJit,
//  but the exec region (virtual size counts against -m) and the code budget
//  belong to the process. The budget counters are in Indexing::JitBudget
//  below, with external linkage for the header's inline predicates.
//
//  Not thread-safe. Vampire's portfolio mode forks; if it ever threads the
//  prover, these need a mutex.
char*  g_execRegionBase   = nullptr;
size_t g_execRegionSize   = 0;
size_t g_execRegionUsed   = 0;
bool   g_execRegionFailed = false;

//  Slabs released by a destroyed CodeTree, for reuse: the region's bump
//  pointer never rewinds.
struct FreeSlabRec { void* base; size_t capacity; };
std::vector<FreeSlabRec> g_freeSlabs;
}

static_assert(sizeof(Kernel::TermList) == 8, "JIT assumes sizeof(TermList) == 8");
static_assert(sizeof(Kernel::FlatTerm::Entry) == 8, "JIT assumes sizeof(FlatTerm::Entry) == 8");

// Layout assumptions used by the trampoline's literal iteration code.
// FlatTerm: { size_t _length; Entry _data[1]; } -> _data at offset 8.
// LitInfo:  { unsigned liIndex; unsigned litIndex; FlatTerm* ft; bool opposite; }
static_assert(sizeof(Indexing::CodeTree::LitInfo) == 24,
    "JIT literal iteration assumes sizeof(LitInfo) == 24");
static_assert(offsetof(Indexing::CodeTree::LitInfo, ft) == 8,
    "JIT literal iteration assumes LitInfo::ft at offset 8");


namespace Indexing {

using namespace asmjit;
using namespace asmjit::x86;

//  Process-wide code budget (declared in CopyPatchJit.hpp). Starts at the
//  default so the inline predicates never have to test for "unset"; the
//  CodeTree constructor lowers it once the -m limit is known.
namespace JitBudget {
  size_t emittedTotal = 0;
  size_t codeBudget   = CopyPatchJit::CODE_BUDGET_DEFAULT;
}

//  Allocation base of every compiled block, keyed on its first op. CodeOp::_mcode
//  cannot serve: the out-of-line patch in patchAlternative repoints a head's
//  _mcode at its standalone copy. Anything that frees or relocates a block reads
//  this. Erased by forgetBlockBase (from freeJitBlock).
static std::unordered_map<const void*, void*> g_blockBase;

//  The backtrack handler pops {tp, CodeOp*} and loads the CodeOp's _mcode, a
//  line not touched since the push. Both push sites (emitPushAlt and the SS
//  dispatch tail) prefetch it, one instruction on the CodeOp* already in rcx.
//  JIT_NO_PREFETCH (any value) turns it off; JITSTATS prints prefetch=1|0.
const bool CopyPatchJit::s_prefetchOn = std::getenv("JIT_NO_PREFETCH") == nullptr;

void CopyPatchJit::printJitStats(std::ostream& out)
{
  const JitStats& s = g_jitStats;
  if (!s.emitBlocks && !s.ssEmits && !s.slabsMapped) return;
  out << "% JITSTATS"
      << " emit_blocks=" << s.emitBlocks
      << " emit_bytes=" << s.emitBytes
      << " emit_ops=" << s.emitOps
      << " ss_emits=" << s.ssEmits
      << " ss_bytes=" << s.ssBytes
      << " ss_lookups=" << s.ssLookups
      << " ss_found=" << s.ssFound
      << " entry_not_head=" << s.entryNotHead
      << " backptr_peak=" << s.backptrPeak
      << " backptr_removes=" << s.backptrRemoves
      << " backptr_checks=" << s.backptrChecks
      << " backptr_mismatch=" << s.backptrMismatch
      << " backptr_sets=" << s.backptrSets
      << " tree_empty=" << s.treeEmpty
      << " jit_instances=" << s.jitInstances
      << " frees=" << s.frees
      << " patch_alt_calls=" << s.patchAltCalls
      << " patch_alt_stores=" << s.patchAltStores
      << " lazy_compiles=" << s.lazyCompiles
      << " slabs=" << s.slabsMapped
      << " slab_bytes=" << s.slabBytes
      << " prefetch=" << (CopyPatchJit::prefetchOn() ? 1 : 0)
      << " bind_calls=" << s.bindCalls
      << " binds=" << s.binds
      << " unbinds=" << s.unbinds
      << " bind_unreachable=" << s.bindUnreachable
      << " bind_badsite=" << s.bindBadSite
      << " func_too_wide=" << s.funcTooWide
      << " patch_badsite=" << s.patchBadSite
      << " exec_region_mb=" << s.execRegionMB
      << " code_budget_mb=" << (CopyPatchJit::codeBudget() >> 20)
      << " emitted_total_mb=" << (CopyPatchJit::emittedTotal() >> 20)
      << " budget_stops=" << s.budgetStops
      << " budget_stops_live=" << s.budgetStopsLive
      << " budget_bailouts=" << s.budgetBailouts
      << " bt_pops=" << s.btPops
      << " ops_exec=" << s.opsExec
      << " block_ops=" << s.blockOps
      << " reemit_queued=" << s.reemitQueued
      << " reemit_blocks=" << s.reemitBlocks
      << " reemit_ops=" << s.reemitOps
      << " reemit_toobig=" << s.reemitTooBig
      << " reemit_fallback=" << s.reemitFallback
      << " reemit_noreferrer=" << s.reemitNoReferrer;

  {
    static const char* kindName[7] = {"sof","cgt","lend","cfun","avar","cvar","ss"};
    for (unsigned i = 0; i < 7; i++) {
      if (!s.emitOpsByKind[i]) continue;
      out << " ops_" << kindName[i] << "=" << s.emitOpsByKind[i]
          << " bytes_" << kindName[i] << "=" << s.emitBytesByKind[i];
    }
  }
  out << " alt_null=" << s.altNull << " alt_nonnull=" << s.altNonNull
      << " alt_first_appear=" << s.altFirstAppear
      << " ool_patches=" << s.oolPatches
      << " ool_bytes=" << s.oolBytes
      << " ool_unreachable=" << s.oolUnreachable
      << " ool_failed=" << s.oolFailed
      << " alt_lost_patch=" << s.altLostPatch;

  out << " ss_direct_stubs=" << s.ssDirectStubs
      << " ss_indirect_stubs=" << s.ssIndirectStubs;
  out << " root_tables=" << s.rootTables
      << " root_grows=" << s.rootGrows
      << " root_len_peak=" << s.rootLenPeak
      << " root_live_peak=" << s.rootLivePeak
      << " root_land_indirect=" << s.rootLandIndirect
      << " root_stub_lookups=" << s.rootStubLookups
      << " root_stub_hits=" << s.rootStubHits;
  out << " ss_len_hist=";
  for (unsigned i = 0; i < 7; i++) out << (i ? "," : "") << s.ssLenHist[i];

  out << std::endl;
}

//  Block-base bookkeeping. See g_blockBase for why _mcode will not do.
void* CopyPatchJit::blockBase(const void* firstOp)
{
  auto it = g_blockBase.find(firstOp);
  return it == g_blockBase.end() ? nullptr : it->second;
}

void CopyPatchJit::forgetBlockBase(const void* firstOp)
{
  g_blockBase.erase(firstOp);
}

//  Is this op in the no-alt tagged form, i.e. emitted with no ALT hole at all?
bool CopyPatchJit::isNoAltTagged(const CodeTree::CodeOp* op)
{
  return op->_altPatchOfs[0] == ALT_NOALT_TAG;
}

//  A no-alt op's index within its block (slot 1), or ALT_PATCH_NONE if it did
//  not fit; the caller then falls back to the out-of-line patch.
unsigned CopyPatchJit::noAltOpIndex(const CodeTree::CodeOp* op)
{
  return op->_altPatchOfs[1];
}

unsigned CopyPatchJit::altIndexUnknown() { return CodeTree::CodeOp::ALT_PATCH_NONE; }

void   CopyPatchJit::noteReemitTooBig() { g_jitStats.reemitTooBig++; }

void CopyPatchJit::noteReemitQueued()      { g_jitStats.reemitQueued++; }
void CopyPatchJit::noteReemitFallback()    { g_jitStats.reemitFallback++; }
void CopyPatchJit::noteReemitNoReferrer()  { g_jitStats.reemitNoReferrer++; }
void CopyPatchJit::noteReemitBlock(size_t nOps)
{ g_jitStats.reemitBlocks++; g_jitStats.reemitOps += nOps; }

void CopyPatchJit::recordBtPops(size_t n)
{
  #if defined(JIT_RATE_COUNTERS) || defined(JIT_GATE_COUNTERS)
  g_jitStats.btPops += n;
  #else
    (void)n;
  #endif
}

void CopyPatchJit::recordBlockOps(size_t n)
{
  #if defined(JIT_RATE_COUNTERS) || defined(JIT_GATE_COUNTERS)
  g_jitStats.blockOps += n;
  #else
    (void)n;
  #endif
}

void CopyPatchJit::recordBudgetStop()
{
  g_jitStats.budgetStops++;
}

void CopyPatchJit::recordBudgetStopLive()
{
  g_jitStats.budgetStopsLive++;
}

void CopyPatchJit::recordEntryNotHead()   { g_jitStats.entryNotHead++; }
void CopyPatchJit::recordBackptrPeak(size_t liveEntries)
{ if (liveEntries > g_jitStats.backptrPeak) g_jitStats.backptrPeak = liveEntries; }
void CopyPatchJit::recordBackptrRemove()   { g_jitStats.backptrRemoves++; }
void CopyPatchJit::recordBackptrCheck()    { g_jitStats.backptrChecks++; }
void CopyPatchJit::recordBackptrMismatch() { g_jitStats.backptrMismatch++; }
void CopyPatchJit::recordBackptrSet() { g_jitStats.backptrSets++; }
void CopyPatchJit::recordEmptyTree()  { g_jitStats.treeEmpty++; }

void CopyPatchJit::recordRootTable()
{
  g_jitStats.rootTables++;
  //  A table that never grows never reaches recordRootGrow, so seed the peak
  //  with the length every table starts at.
  if (g_jitStats.rootLenPeak < CodeTree::FnTableStruct::INIT_LEN) {
    g_jitStats.rootLenPeak = CodeTree::FnTableStruct::INIT_LEN;
  }
}
void CopyPatchJit::recordRootGrow(size_t len)
{
  g_jitStats.rootGrows++;
  if (len > g_jitStats.rootLenPeak) { g_jitStats.rootLenPeak = len; }
}
void CopyPatchJit::recordRootLive(size_t live)
{
  if (live > g_jitStats.rootLivePeak) { g_jitStats.rootLivePeak = live; }
}

void CopyPatchJit::setCodeBudget(size_t bytes)
{
  //  Called by every CodeTree constructor; the budget only ever goes down.
  size_t b = bytes ? bytes : CODE_BUDGET_DEFAULT;

  //  JIT_BUDGET_LIMIT=<bytes> lowers it further, so that the budget-stop paths
  //  can be tested on small problems.
  static const size_t envLimit = [] {
    const char* s = std::getenv("JIT_BUDGET_LIMIT");
    return s ? strtoull(s, nullptr, 10) : size_t(0);
  }();
  if (envLimit && envLimit < b) { b = envLimit; }

  if (b < JitBudget::codeBudget) { JitBudget::codeBudget = b; }
}

//  expand the backtrack buffer when full
void CopyPatchJit::expandBtBufferHelper(JitExecContext* ctx) {
  auto base   = static_cast<char*>(ctx->btBase);
  auto cursor = static_cast<char*>(ctx->btCursor);
  auto end    = static_cast<char*>(ctx->btEnd);
  size_t used    = static_cast<size_t>(cursor - base);
  size_t oldSize = static_cast<size_t>(end - base);
  size_t newSize = oldSize * 2;
  auto newBuf = static_cast<char*>(realloc(base, newSize));
  ctx->btBase   = newBuf;
  ctx->btCursor = newBuf + used;
  ctx->btEnd    = newBuf + newSize;
}

void CopyPatchJit::expandEntryHelper(FlatTerm::Entry* entry) {
  entry->expand();
}

void* CopyPatchJit::lazyCompileHelper(JitExecContext* ctx, CodeTree::CodeOp* alt) {
  if (!alt) return nullptr;
  auto* tree = static_cast<CodeTree*>(ctx->codeTree);
  //  Hard budget only (the soft one is checked on entry to executeMachineCode).
  //  Past it, set bailout so C++ aborts the match: nullptr alone would read as
  //  "no alternative" and silently drop a branch.
  if (budgetExhausted()) {
    g_jitStats.budgetBailouts++;
    ctx->bailout = 1;
    return nullptr;
  }
  g_jitStats.lazyCompiles++;
  return tree->lazyCompileBlock(alt);
}

/*
 * bindJmpAltHelper - the resolver behind PLT-style lazy binding of jmpAlt
 * dispatch sites.
 *
 * A jmpAlt site has two states:
 *
 *   initial:  movabs rax, <CodeOp*> ; test ; jz .bt ; call [rbp+bindJmpAltStub]
 *   bound:    jmp rel32 <target mcode>   (overwrites the first 5 movabs bytes;
 *             bytes +5..+9 become dead, the rest of the site is unreachable
 *             but intact so patchAlternative can restore the initial form)
 */
void* CopyPatchJit::bindJmpAltHelper(JitExecContext* ctx, CodeTree::CodeOp* alt, void* retAddr)
{
  g_jitStats.bindCalls++;
  if (!alt) return nullptr;
  auto* tree = static_cast<CodeTree*>(ctx->codeTree);
  if (budgetExhausted()) {                 // see lazyCompileHelper
    g_jitStats.budgetBailouts++;
    ctx->bailout = 1;
    return nullptr;
  }
  void* target = alt->_mcode;
  if (!target) {
    g_jitStats.lazyCompiles++;
    target = tree->lazyCompileBlock(alt);
  }
  if (!target) return nullptr;
  //  SearchStruct targets are bindable too: a landing stub lives as long as its
  //  SS, and every path that destroys one repoints and patchAlternatives the
  //  incoming op before JIT code runs again.

  uint8_t* siteHead = static_cast<uint8_t*>(retAddr) - s_jmpAltRetOfs;
  // Defensive: only patch if the site head is the movabs we emitted.
  if (siteHead[0] != 0x48 || siteHead[1] != 0xB8) {
    g_jitStats.bindBadSite++;
    return target;
  }
  intptr_t rel = static_cast<char*>(target) - reinterpret_cast<char*>(siteHead + 5);
  if (rel < static_cast<intptr_t>(INT32_MIN) || rel > static_cast<intptr_t>(INT32_MAX)) {
    g_jitStats.bindUnreachable++;
    return target;
  }
  uint8_t patch[5];
  patch[0] = 0xE9;
  int32_t r32 = static_cast<int32_t>(rel);
  memcpy(patch + 1, &r32, 4);
  memcpy(siteHead, patch, 5);   // single-threaded; x86 I/D caches are coherent
  g_jitStats.binds++;
  return target;
}

/*
 * ssLookupHelper - the data side of data-driven SearchStructs.
 * The shared dispatch stub passes the live register-file ftData/tp as
 * arguments (ctx copies are stale during JIT execution). getTargetOp is the
 * same routine the interpreter uses: isFun check, then binary search over the
 * mutable values[] vector. A wrong-slot result is harmless - targets are
 * CHECK ops that re-verify the functor/term themselves and route to
 * backtrack on mismatch, exactly as in the interpreter.
 */
CodeTree::CodeOp* CopyPatchJit::ssLookupHelper(JitExecContext* /*ctx*/, CodeTree::CodeOp* landingOp,
                                               FlatTerm::Entry* ftData, size_t tp)
{
  CodeTree::SearchStruct* ss = landingOp->getSearchStruct();
  #ifdef JIT_RATE_COUNTERS
    {
      size_t len = ss->length();
      unsigned b = len <= 2 ? 0 : len <= 4 ? 1 : len <= 8 ? 2
                : len <= 16 ? 3 : len <= 32 ? 4 : len <= 64 ? 5 : 6;
      g_jitStats.ssLenHist[b]++;
    }
  #endif
#ifdef JIT_RATE_COUNTERS
  g_jitStats.ssLookups++;
#endif
  CodeTree::CodeOp* target = ss->getTargetOp(ftData + tp);
#ifdef JIT_RATE_COUNTERS
  if (target) g_jitStats.ssFound++;
#endif
  return target;
}

//  bit patterns used as immediates in stencil compilation.  After compiling a stencil with asmjit, we scan
//  for these patterns to locate the holes that need patching at emission.
//
//  Every placeholder is chosen so that:
//    (a) it won't appear in normal instruction encodings, and
//    (b) 8-byte placeholders are forced via raw 'embed()' to avoid
//        asmjit optimizing 'mov rax,0' -> 'xor eax,eax'

static constexpr uint64_t PH_ALT1     = 0xAA00'0000'0000'0001ULL;
static constexpr uint64_t PH_ALT2     = 0xAA00'0000'0000'0002ULL;
static constexpr uint32_t PH_FUNC     = 0xBB00'0001U;
static constexpr uint32_t PH_VAROFS   = 0xDD00'0001U;
static constexpr uint64_t PH_GTERM    = 0xEE00'0000'0000'0001ULL;
static constexpr uint64_t PH_OPPTR    = 0xFF00'0000'0000'0001ULL;
// For the jmp-to-next-stencil, we use a raw rel32 placeholder:
static constexpr int32_t  PH_NEXT32   = 0x7766'5544;
static constexpr uint32_t PH_BLOCKLEN = 0xCC00'0001U;

//  Helper: emit 'movabs rax, imm64' as 10 raw bytes (REX.W + B8 + imm)
//  Prevents asmjit from optimizing zero values to 'xor eax,eax'
static size_t emitMovAbsRax(Assembler& a, uint64_t val) {
  size_t immOfs = a.offset() + 2;   // +2 skips REX.W(0x48) + opcode(0xB8)
  uint8_t buf[10] = { 0x48, 0xB8 };
  memcpy(buf + 2, &val, 8);
  a.embed(buf, 10);
  return immOfs;
}

static size_t emitMovAbsRcx(Assembler& a, uint64_t val) {
  size_t immOfs = a.offset() + 2;   // +2 skips REX.W(0x48) + opcode(0xB9)
  uint8_t buf[10] = { 0x48, 0xB9 };
  memcpy(buf + 2, &val, 8);
  a.embed(buf, 10);
  return immOfs;
}

static size_t emitMovAbsRdx(Assembler& a, uint64_t val) {
  size_t immOfs = a.offset() + 2;   // +2 skips REX.W(0x48) + opcode(0xBA)
  uint8_t buf[10] = { 0x48, 0xBA };
  memcpy(buf + 2, &val, 8);
  a.embed(buf, 10);
  return immOfs;
}

/*
 * emitBlockHeadCounter - 'add qword [rbp + blockOps], <block length>'
 * (48 81 85 disp32 imm32, 11 bytes) at the top of every block-head stencil, the
 * length patched through a BLOCK_LEN_IMM32 hole. JIT_RATE_COUNTERS or
 * JIT_GATE_COUNTERS builds only; with neither, head and non-head stencils are
 * identical.
 *
 * It is compiled into a head variant rather than prepended in emitBlock so that
 * _mcode stays the stencil base: patchAlternative reads _mcode +
 * _altPatchOfs[3] for the successor and _mcode + _altPatchOfs[0..2] for holes.
 *
 * It counts the whole block on every head entry, so it over-counts ops when a
 * match fails mid-block. It misses entries that start mid-block and heads
 * overwritten by an out-of-line patch.
 */
static void emitBlockHeadCounter(Assembler& a, Stencil& s, size_t base)
{
#if defined(JIT_RATE_COUNTERS) || defined(JIT_GATE_COUNTERS)
  size_t ofs = a.offset() - base;
  uint8_t buf[11] = { 0x48, 0x81, 0x85 };   // REX.W ADD r/m64, imm32; [rbp+disp32]
  uint32_t disp = static_cast<uint32_t>(offsetof(JitExecContext, blockOps));
  memcpy(buf + 3, &disp, 4);
  memcpy(buf + 7, &PH_BLOCKLEN, 4);
  a.embed(buf, 11);
  //  The hole is the 4-byte immediate, 7 bytes into the instruction.
  s.holes.push_back({StencilHole::BLOCK_LEN_IMM32,
                     static_cast<uint16_t>(ofs + 7)});
#else
  (void)a; (void)s; (void)base;
#endif
}

//  emitOpsExecInc - increments opsExec at the top of every stencil, where rax
//  is dead (13 bytes per op). JIT_RATE_COUNTERS only.
static void emitOpsExecInc(Assembler& a)
{
#ifdef JIT_RATE_COUNTERS
  emitMovAbsRax(a, reinterpret_cast<uint64_t>(&g_jitStats.opsExec));
  a.inc(qword_ptr(rax));
#else
  (void)a;
#endif
}

//  taggedFunctorImm - the immediate of the fused CHECK_FUN compare,
//  (functor << ENTRY_TAG_BITS) | tag. Shared by both hole switches
//  (emitBlock, emitOutOfLineOp) so the tripwire cannot be missed in one.
static uint32_t taggedFunctorImm(CodeTree::CodeOp& op, StencilHole::Kind kind)
{
  static_assert(sizeof(unsigned) == 4,
                "Entry::_number is CHAR_BIT * sizeof(unsigned) - ENTRY_TAG_BITS wide, "
                "so the 29 below is only right when unsigned is 32 bits");
  constexpr uint32_t NUMBER_BITS = 32u - FlatTerm::ENTRY_TAG_BITS;   // 29

  uint32_t f = static_cast<uint32_t>(op._arg());

  //  TRIPWIRE. For f >= 2^29 the shift wraps and the immediate could equal
  //  another functor's entry. Such a functor does not fit Entry::_number either,
  //  so this cannot happen. Must stay 0.
  if (f >= (1u << NUMBER_BITS)) { g_jitStats.funcTooWide++; }

  const uint32_t tag = (kind == StencilHole::FUN_TAGGED_IMM32)
                       ? static_cast<uint32_t>(FlatTerm::FUN)
                       : static_cast<uint32_t>(FlatTerm::FUN_UNEXPANDED);
  return (f << FlatTerm::ENTRY_TAG_BITS) | tag;
}



//  Shared JitRuntime
static JitRuntime& sharedRuntime() {
  static JitRuntime rt;
  return rt;
}

//  Extract raw machine code bytes from a CodeHolder. All internal relative jumps are already resolved by the Assembler
static std::vector<uint8_t> extractCode(CodeHolder& code) {
  void* ptr = nullptr;
  Error err = sharedRuntime().add(&ptr, &code);
  (void)err;
  ASS(err == Error::kOk && "asmjit add() failed during stencil extraction");
  size_t sz = code.code_size();
  std::vector<uint8_t> buf(sz);
  memcpy(buf.data(), ptr, sz);
  sharedRuntime().release(ptr);
  return buf;
}


//  Executable memory management
//
//  Fallback path only: slabs are normally carved from the reserved exec
//  region (see ensureExecRegion). This is used when the region could not be
//  mapped or is exhausted; sites binding across mappings then rely on the
//  rel32 reachability guard in bindJmpAltHelper.

static void* mapExecPages(size_t size) {
#ifdef __linux__
  const size_t TWO_MB = size_t(2) << 20;
  ASS((size & (TWO_MB - 1)) == 0);
  size_t over = size + TWO_MB;
  char* p = (char*)mmap(nullptr, over, PROT_READ | PROT_WRITE | PROT_EXEC,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) return nullptr;
  char* aligned = (char*)(((uintptr_t)p + TWO_MB - 1) & ~(uintptr_t)(TWO_MB - 1));
  ASS(((uintptr_t)aligned & (TWO_MB - 1)) == 0);
  if (size_t head = size_t(aligned - p)) munmap(p, head);
  if (size_t tail = over - size_t(aligned - p) - size) munmap(aligned + size, tail);
  madvise(aligned, size, MADV_HUGEPAGE);
  return aligned;
#elif defined(__APPLE__)
  void* p = mmap(nullptr, size, PROT_READ | PROT_WRITE | PROT_EXEC,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
  return (p == MAP_FAILED) ? nullptr : p;
#elif defined(_WIN32)
  return VirtualAlloc(nullptr, size, MEM_COMMIT | MEM_RESERVE,
                      PAGE_EXECUTE_READWRITE);
#else
  // Fallback
  return aligned_alloc(4096, (size + 4095) & ~4095UL);
#endif
}

static void unmapExecPages(void* ptr, size_t size) {
#ifdef __linux__
  munmap(ptr, size);
#elif defined(__APPLE__)
  munmap(ptr, size);
#elif defined(_WIN32)
  VirtualFree(ptr, 0, MEM_RELEASE);
#else
  free(ptr);
#endif
}

/*
 * Reserve one large RWX mapping up front (Linux). All slabs are carved from
 * it by bumping, which guarantees any two code addresses are within +-2 GB of
 * each other - the precondition for binding jmpAlt sites to direct
 * 'jmp rel32'. MAP_NORESERVE + never touching unused pages keeps the cost of
 * the reservation at zero. 2 MB-aligned so carved slabs are THP-eligible.
 * On failure the size is halved down to 256 MB before giving up; without a
 * region everything still works via per-slab mappings, just with fewer sites
 * bindable (bind_unreachable counts them).
 */
void CopyPatchJit::ensureExecRegion() {
  if (g_execRegionBase || g_execRegionFailed) return;
#ifndef __linux__
  g_execRegionFailed = true;
  return;
#else
  const size_t TWO_MB = size_t(2) << 20;
  size_t want = EXEC_REGION_SIZE;
  while (want >= (size_t(256) << 20)) {
    size_t over = want + TWO_MB;
    char* p = (char*)mmap(nullptr, over, PROT_READ | PROT_WRITE | PROT_EXEC,
                          MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p != MAP_FAILED) {
      char* aligned = (char*)(((uintptr_t)p + TWO_MB - 1) & ~(uintptr_t)(TWO_MB - 1));
      if (size_t head = size_t(aligned - p)) munmap(p, head);
      if (size_t tail = over - size_t(aligned - p) - want) munmap(aligned + want, tail);
      g_execRegionBase = aligned;
      g_execRegionSize = want;
      g_execRegionUsed = 0;
      g_jitStats.execRegionMB = want >> 20;
      return;
    }
    want >>= 1;
  }
  g_execRegionFailed = true;
#endif
}

void CopyPatchJit::ensureSlabSpace(size_t size) {
  if (!_slabs.empty() && _slabs.back().used + size <= _slabs.back().capacity) return;

  const size_t TWO_MB = size_t(2) << 20;
  size_t cap = std::max(SLAB_SIZE, size);
  cap = (cap + TWO_MB - 1) & ~(TWO_MB - 1);   // THP: whole 2 MiB units

  //  Prefer a slab released by a previously destroyed tree over new space.
  for (size_t i = 0; i < g_freeSlabs.size(); i++) {
    if (g_freeSlabs[i].capacity >= cap) {
      ExecSlab s{g_freeSlabs[i].base, g_freeSlabs[i].capacity, 0, 0, true};
      g_freeSlabs[i] = g_freeSlabs.back();
      g_freeSlabs.pop_back();
      _slabs.push_back(s);
      return;   // already counted in slabsMapped/slabBytes when first mapped
    }
  }

  ensureExecRegion();
  void* p = nullptr;
  bool inRegion = false;
  if (g_execRegionBase && g_execRegionUsed + cap <= g_execRegionSize) {
    p = g_execRegionBase + g_execRegionUsed;
    g_execRegionUsed += cap;
    inRegion = true;
#ifdef __linux__
    madvise(p, cap, MADV_HUGEPAGE);
#endif
  } else {
    //  Region exhausted (or unavailable): fall back to an individual mapping.
    //  Correct, but it does add virtual footprint and its sites may be out of
    //  rel32 range ie bind_unreachable counts those.
    p = mapExecPages(cap);
  }
  ASS(p);
  _slabs.push_back({p, cap, 0, 0, inRegion});
  g_jitStats.slabsMapped++; g_jitStats.slabBytes += cap;
}

void* CopyPatchJit::slabAlloc(size_t size) {
  // Align to 16 bytes for instruction cache efficiency
  size = (size + 15) & ~15UL;
  ensureSlabSpace(size);
  ExecSlab& slab = _slabs.back();
  void* ptr = static_cast<char*>(slab.base) + slab.used;
  slab.used += size;
  slab.liveCount++;
  return ptr;
}

size_t CopyPatchJit::sizeClassIndex(size_t totalSize) {
  // Find the smallest class that fits totalSize
  for (size_t i = 0; i < NUM_SIZE_CLASSES; i++) {
    if (totalSize <= SIZE_CLASS_SIZES[i]) return i;
  }
  return NUM_SIZE_CLASSES; // oversized
}

size_t CopyPatchJit::sizeClassBucket(size_t classIdx, size_t totalSize) {
  if (classIdx < NUM_SIZE_CLASSES) return SIZE_CLASS_SIZES[classIdx];
  // Oversized: round up to 16-byte alignment
  return (totalSize + 15) & ~15UL;
}

CopyPatchJit::ExecSlab* CopyPatchJit::findSlab(void* ptr) {
  auto p = static_cast<char*>(ptr);
  for (auto& slab : _slabs) {
    auto base = static_cast<char*>(slab.base);
    if (p >= base && p < base + slab.capacity) {
      return &slab;
    }
  }
  return nullptr;
}

void* CopyPatchJit::allocExec(size_t userSize) {
  size_t totalSize = userSize + ALLOC_HEADER_SIZE;
  //  Budget: every allocation counts, recycled or not, and frees are never
  //  credited back, so churn and re-emission count too (the safe direction).
  JitBudget::emittedTotal += totalSize;

  uint8_t* raw = nullptr;

  size_t classIdx = sizeClassIndex(totalSize);
  size_t bucket   = sizeClassBucket(classIdx, totalSize);

  // Try the free list for this size class
  if (classIdx < NUM_SIZE_CLASSES && _freeLists[classIdx]) {
    FreeNode* node  = _freeLists[classIdx];
    _freeLists[classIdx] = node->next;
    // The node pointer is the user-data region
    raw = reinterpret_cast<uint8_t*>(node) - ALLOC_HEADER_SIZE;
    // Re-mark the owning slab as having one more live allocation
    ExecSlab* slab = findSlab(raw);
    ASS(slab);
    slab->liveCount++;
  } else {
    // Bump-allocate from slab (slabAlloc increments liveCount)
    raw = static_cast<uint8_t*>(slabAlloc(bucket));
  }

  // Write the bucket size into the header so freeExec can find the class
  memcpy(raw, &bucket, sizeof(size_t));

  return raw + ALLOC_HEADER_SIZE;
}

void CopyPatchJit::freeExec(void* userPtr) {
  if (!userPtr) return;
  g_jitStats.frees++;

  uint8_t* raw = static_cast<uint8_t*>(userPtr) - ALLOC_HEADER_SIZE;

  // Read the bucket size from the header
  size_t bucket;
  memcpy(&bucket, raw, sizeof(size_t));

  // Decrement the owning slab's live count
  ExecSlab* slab = findSlab(raw);
  ASS(slab);
  ASS(slab->liveCount > 0);
  slab->liveCount--;

  // If the slab is completely dead, we could madvise it here.
  // For now we just let it sit-the free lists reclaim the space
  // for future allocations, and releaseAll() handles final cleanup.

  // Push onto the free list for the matching size class
  size_t classIdx = sizeClassIndex(bucket);
  if (classIdx < NUM_SIZE_CLASSES) {
    FreeNode* node = static_cast<FreeNode*>(userPtr);
    node->next = _freeLists[classIdx];
    _freeLists[classIdx] = node;
  }
  // Oversized allocations (classIdx == NUM_SIZE_CLASSES) are not
  // recycled individually-they contribute to slab-level reclamation
}

CopyPatchJit::CopyPatchJit() = default;

CopyPatchJit::~CopyPatchJit() {
  releaseAll();
}

void CopyPatchJit::releaseAll() {
  // Clear the free lists first (they point into the slabs we're about to unmap)
  for (size_t i = 0; i < NUM_SIZE_CLASSES; i++) {
    _freeLists[i] = nullptr;
  }

  for (auto& slab : _slabs) {
    if (slab.inRegion) {
      //  Hand it back to the shared pool rather than unmapping: the region is
      //  process-wide and other trees may still be using other parts of it.
      g_freeSlabs.push_back({slab.base, slab.capacity});
    } else {
      unmapExecPages(slab.base, slab.capacity);
    }
  }
  _slabs.clear();
  //  The shared region itself is never unmapped - it outlives every
  //  CopyPatchJit and costs nothing beyond untouched address space.
  if (_trampolineBase) {
    sharedRuntime().release(_trampolineBase);
    _trampolineBase = nullptr;
  }
  _trampoline = nullptr;
  _backtrackHandler = nullptr;
  _successHandler = nullptr;
  _expandStub = nullptr;
  _lazyCompileStub = nullptr;
  _bindJmpAltStub = nullptr;
  _ssDispatchStub = nullptr;
  _rootDispatchStub = nullptr;
  _exitHandler = nullptr;
  _serial = 0;
  //  JitBudget::emittedTotal is deliberately NOT reset: it is the process-wide budget
  //  counter, and space handed back here goes to g_freeSlabs rather than
  //  disappearing. Resetting it would let a run that churns trees emit
  //  without bound.
  _initialized = false;
}

void CopyPatchJit::freeCode(void* mcodePtr) {
  freeExec(mcodePtr);
}

//  ONE-TIME INITIALIZATION
void CopyPatchJit::initialize() {
  if (_initialized) return;

  compileTrampoline();
  compileExpandStub();
  compileLazyCompileStub();
  compileBindJmpAltStub();
  compileSsDispatchStub();
  //  The root dispatch stub is compiled on first use (emitSearchStruct), so a
  //  tree without a root table never builds it.

  //  [hasAlt]: the no-alt variant has no pushAlt and a bare backtrack jump for
  //  each jmpAlt; emitBlock picks per op on op.alternative(). [isHead]: the
  //  block-head variant, which differs only in counter builds.
  for (unsigned v = 0; v < 2; v++) {
    const bool hasAlt = (v != 0);
    for (unsigned hd = 0; hd < 2; hd++) {
      const bool isHead = (hd != 0);
      compileStencilSuccessOrFail(hasAlt, isHead);
      compileStencilCheckGroundTerm(hasAlt, isHead);
      compileStencilLitEnd(hasAlt, isHead);
      compileStencilCheckFun(hasAlt, isHead);
      compileStencilAssignVar(hasAlt, isHead);
      compileStencilCheckVar(hasAlt, isHead);
    }
  }
  // _stencils[*][*][SEARCH_STRUCT] is left empty-SearchStructs are handled
  // differently (they're compiled individually, not via stencils).
  //  JIT_DUMP_STENCILS: hex dump of every stencil to stderr, once.
  static bool dumped = false;
  if (!dumped && std::getenv("JIT_DUMP_STENCILS")) {
    dumped = true;
    static const char* nm[7] = {
      "SUCCESS_OR_FAIL", "CHECK_GROUND_TERM", "LIT_END",
      "CHECK_FUN", "ASSIGN_VAR", "CHECK_VAR", "SEARCH_STRUCT"
    };
    for (unsigned v = 0; v < 2; v++)
    for (unsigned hd = 0; hd < 2; hd++)
    for (unsigned i = 0; i < 7; i++) {
      const Stencil& st = _stencils[v][hd][i];
      if (st.code.empty()) continue;
      int trail = -1;
      for (const auto& h : st.holes)
        if (h.kind == StencilHole::NEXT_REL32 && size_t(h.offset) + 4 == st.code.size())
          trail = static_cast<int>(h.offset);
      std::fprintf(stderr,
        "%% STENCIL %-18s alt=%u head=%u bytes=%zu holes=%zu alt_holes=%u trailing_jmp_at=%d\n",
        nm[i], v, hd, st.code.size(), st.holes.size(),
        static_cast<unsigned>(st.altHoleCount), trail);
      for (size_t b = 0; b < st.code.size(); b++)
        std::fprintf(stderr, "%02x%c", st.code[b], ((b + 1) % 16) ? ' ' : '\n');
      std::fprintf(stderr, "\n");
    }
  }

  //  A new serial for every initialisation: any JitExecContext filled from an
  //  earlier one (or from another instance) is refilled before its next use.
  static uint64_t lastSerial = 0;
  _serial = ++lastSerial;
  _initialized = true;
  g_jitStats.jitInstances++;
}



//  TRAMPOLINE: entry stub + backtrack loop + success/fail handlers
//
//  Called as:  trampoline(JitExecContext* ctx, void* target)
//  The trampoline saves callee-saved regs, loads the JIT register file
//  from ctx, jumps to target (or, if it is null, resumes from the backtrack
//  buffer), and returns when a success or total-failure handler fires.


void CopyPatchJit::compileTrampoline() {
  // We use asmjit for this one-time compilation.
  auto& rt = sharedRuntime();
  CodeHolder code;
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);

  Label entryL       = a.new_label();
  Label successL     = a.new_label();
  Label backtrackL   = a.new_label();
  Label totalFailL   = a.new_label();
  Label exitL        = a.new_label();
  Label bailoutL     = a.new_label();

  // --- Entry ---
  a.bind(entryL);
  // Save callee-saved registers (6 pushes + 1 scratch = 7 -> 16-byte aligned)
  a.push(rbp);
  a.push(rbx);
  a.push(r12);
  a.push(r13);
  a.push(r14);
  a.push(r15);
  a.push(rdi);          // save ctx pointer (scratch, but we need it after)
  a.mov(rbp, rdi);      // rbp = ctx

  // Load hot registers from JitExecContext
  a.mov(r12, qword_ptr(rbp, offsetof(JitExecContext, ftData)));
  a.mov(r13, qword_ptr(rbp, offsetof(JitExecContext, tp)));
  a.mov(r14, qword_ptr(rbp, offsetof(JitExecContext, bindings)));
  a.mov(r15, qword_ptr(rbp, offsetof(JitExecContext, btCursor)));
  a.mov(rbx, qword_ptr(rbp, offsetof(JitExecContext, btEnd)));

  // Jump to the target passed in rsi (a fresh retrieval's entry code), or, if
  // it is null, resume from the backtrack stack.
  a.test(rsi, rsi);
  a.jz(backtrackL);
  a.jmp(rsi);

  // --- Success handler ---
  // op is already stored in ctx by the stencil.
  a.bind(successL);
  a.mov(byte_ptr(rbp, offsetof(JitExecContext, matched)), 1);
  a.jmp(exitL);

  // --- Backtrack handler ---
  //  Pop a {tp, CodeOp*} pair and resume at the op's code, compiling it first
  //  if needed, so an alternative is compiled only if it is resumed.
  Label btHaveMcode = a.new_label();
  a.bind(backtrackL);
  a.cmp(byte_ptr(rbp, offsetof(JitExecContext, bailout)), 0);
  a.jnz(bailoutL);
  a.cmp(r15, qword_ptr(rbp, offsetof(JitExecContext, btBase)));
  a.je(totalFailL);
  a.sub(r15, 16);
  a.mov(r13, qword_ptr(r15, 0));    // tp
  a.mov(rcx, qword_ptr(r15, 8));    // alternative CodeOp*
  a.test(rcx, rcx);
  a.jz(backtrackL);                  // null entry -> keep backtracking
  //  Counter builds only: a normal build must not pay for this on every pop.
  #if defined(JIT_RATE_COUNTERS) || defined(JIT_GATE_COUNTERS)
  a.inc(qword_ptr(rbp, offsetof(JitExecContext, btPops)));
  #endif
  a.mov(rax, qword_ptr(rcx, offsetof(CodeTree::CodeOp, _mcode)));
  a.test(rax, rax);
  a.jnz(btHaveMcode);
  //  Not compiled yet: rcx already holds the CodeOp*, which is the
  //  lazyCompileStub's argument convention. A null result means the block
  //  could not be compiled (budget), so keep backtracking rather than
  //  treating it as a match failure.
  a.call(qword_ptr(rbp, offsetof(JitExecContext, lazyCompileStub)));
  a.test(rax, rax);
  a.jz(backtrackL);
  a.bind(btHaveMcode);
  a.jmp(rax);

  // --- Bailout: the hard code budget was hit mid-match. Report "no match"
  //     and leave immediately; executeMachineCode sees ctx->bailout and
  //     throws from C++ frames, which (unlike these) have unwind info. ---
  a.bind(bailoutL);
  a.mov(byte_ptr(rbp, offsetof(JitExecContext, matched)), 0);
  a.jmp(exitL);

  // --- Total failure: try next literal or exit ---
  // Layout assumptions (look at static asserts at the start for validation):
  //   sizeof(LitInfo) == 24
  //   offsetof(LitInfo, ft) == 8
  //   FlatTerm::_data is at offset 8 from FlatTerm*
  a.bind(totalFailL);

  Label realFailL = a.new_label();

  // Increment curLInfo and check bounds
  a.mov(rax, qword_ptr(rbp, offsetof(JitExecContext, curLInfo)));
  a.inc(rax);
  a.mov(qword_ptr(rbp, offsetof(JitExecContext, curLInfo)), rax);
  a.cmp(rax, qword_ptr(rbp, offsetof(JitExecContext, linfoCnt)));
  a.jae(realFailL);

  // Compute ftData = &(linfos[curLInfo].ft->_data[0])
  //   rcx = linfos + curLInfo * sizeof(LitInfo)
  //   rcx = rcx->ft                               (FlatTerm*)
  //   r12 = rcx + 8                                (&_data[0])
  static constexpr int32_t SIZEOF_LITINFO = 24;
  static constexpr int32_t OFS_LITINFO_FT = 8;
  static constexpr int32_t OFS_FLATTERM_DATA = 8;

  a.imul(rcx, rax, SIZEOF_LITINFO);
  a.add(rcx, qword_ptr(rbp, offsetof(JitExecContext, linfos)));
  a.mov(rcx, qword_ptr(rcx, OFS_LITINFO_FT));
  a.lea(r12, ptr(rcx, OFS_FLATTERM_DATA));

  // Reset tp = 0
  a.xor_(r13, r13);

  // Reset btCursor to btBase (empty backtrack stack for new literal)
  a.mov(r15, qword_ptr(rbp, offsetof(JitExecContext, btBase)));

  // Jump to tree entry point-start matching the new literal
  a.mov(rax, qword_ptr(rbp, offsetof(JitExecContext, entryMcode)));
  a.jmp(rax);

  // --- Real failure: all literals exhausted ---
  a.bind(realFailL);
  a.mov(byte_ptr(rbp, offsetof(JitExecContext, matched)), 0);

  // --- Exit: store state back to ctx, restore regs, ret ---
  //  btCursor: the next call resumes from it.
  //  ftData: the total-fail handler may have moved to another literal, and a
  //  resumed call starts from ctx->ftData as it is.
  //  tp is not stored: a resumed call restores it from the entry it pops (or
  //  zeroes it for the next literal), and so does the interpreter.
  a.bind(exitL);
  a.mov(qword_ptr(rbp, offsetof(JitExecContext, btCursor)), r15);
  a.mov(qword_ptr(rbp, offsetof(JitExecContext, ftData)), r12);
  a.pop(rdi);
  a.pop(r15);
  a.pop(r14);
  a.pop(r13);
  a.pop(r12);
  a.pop(rbx);
  a.pop(rbp);
  a.ret();

  // --- Extract and install ---
  // The trampoline lives in JitRuntime-managed executable memory.
  void* ptr = nullptr;
  Error err = sharedRuntime().add(&ptr, &code);
  (void)err;
  ASS(err == Error::kOk);
  _trampolineBase = ptr;
  _trampolineSize = code.code_size();

  auto base = static_cast<char*>(ptr);
  _trampoline       = reinterpret_cast<TrampolineFunc>(base + code.label_offset(entryL));
  _backtrackHandler = base + code.label_offset(backtrackL);
  _successHandler   = base + code.label_offset(successL);
  _exitHandler      = base + code.label_offset(exitL);

  // perf map: split the trampoline into its four regions so profiles
  // separate entry glue from backtrack/success/totalFail dispatch.
  {
    struct { size_t ofs; const char* name; } regs[] = {
      { code.label_offset(entryL),     "jit_tramp_entry"        },
      { code.label_offset(backtrackL), "jit_bt_handler"         },
      { code.label_offset(successL),   "jit_success_handler"    },
      { code.label_offset(totalFailL), "jit_totalfail_handler"  },
    };
    std::sort(std::begin(regs), std::end(regs),
              [](auto& x, auto& y) { return x.ofs < y.ofs; });
    for (size_t i = 0; i < 4; i++) {
      size_t end = (i + 1 < 4) ? regs[i+1].ofs : _trampolineSize;
      perfMapAdd(base + regs[i].ofs, end - regs[i].ofs, "%s", regs[i].name);
    }
  }
}

void CopyPatchJit::compileExpandStub() {
  auto& rt = sharedRuntime();
  CodeHolder code;
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);

  // On entry: rsp is 8 mod 16 (from caller's 'call')
  // save rdx, r10 because ASSIGN_VAR/CHECK_GROUND_TERM
  // keep them live across pushAlt (which contains this call site)
  a.push(rcx);    // save mcode
  a.push(rdx);    // save (live in ASSIGN_VAR)
  a.push(r10);    // save (live in ASSIGN_VAR/CHECK_GROUND_TERM) + align

  // store btCursor into ctx so C helper can see it
  a.mov(qword_ptr(rbp, offsetof(JitExecContext, btCursor)), r15);

  // call expandBtBufferHelper(ctx)
  a.mov(rdi, rbp);
  a.call(qword_ptr(rbp, offsetof(JitExecContext, expandBtFunc)));

  a.pop(r10);     // restore
  a.pop(rdx);     // restore
  a.pop(rcx);     // restore

  // reload r15, rbx-buffer may have been reallocated
  a.mov(r15, qword_ptr(rbp, offsetof(JitExecContext, btCursor)));
  a.mov(rbx, qword_ptr(rbp, offsetof(JitExecContext, btEnd)));

  a.ret();

  auto bytes = extractCode(code);
  void* dest = allocExec(bytes.size());
  memcpy(dest, bytes.data(), bytes.size());
  _expandStub = dest;
  perfMapAdd(dest, bytes.size(), "jit_expand_stub");
}

/*
 * compileLazyCompileStub- called from pushAlt and the shared SS dispatch stub
 * when a CodeOp has null _mcode. Bridges into the C++ lazyCompileHelper.
 * (jmpAlt sites no longer use this stub, they go through bindJmpAltStub.)
 *
 * On entry from stencil:
 *   rcx = CodeOp* (the uncompiled alternative)
 *   rsp is 8 mod 16 (from caller's 'call' instruction)
 *
 * On return:
 *   rax = _mcode (non-null if compiled) or nullptr
 *   rdx, r10 preserved
 *   rcx clobbered
 */
void CopyPatchJit::compileLazyCompileStub() {
  auto& rt = sharedRuntime();
  CodeHolder code;
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);

  // On entry: rsp is 8 mod 16 (from caller's 'call')
  // 3 pushes->rsp goes to (8+24) mod 16 = 0 mod 16->aligned for inner call
  a.push(rcx);     // save CodeOp*
  a.push(rdx);     // save (live in ASSIGN_VAR)
  a.push(r10);     // save (live in ASSIGN_VAR/CHECK_GROUND_TERM) + aligns stack

  // Set up args for lazyCompileHelper(ctx, codeOp*)
  a.mov(rsi, rcx);    // arg2 = CodeOp*
  a.mov(rdi, rbp);    // arg1 = ctx
  a.call(qword_ptr(rbp, offsetof(JitExecContext, lazyCompileFunc)));   // stack: 0 mod 16

  a.pop(r10);      // restore
  a.pop(rdx);      // restore
  a.pop(rcx);      // restore

  a.ret();

  auto bytes = extractCode(code);
  void* dest = allocExec(bytes.size());
  memcpy(dest, bytes.data(), bytes.size());
  _lazyCompileStub = dest;
  perfMapAdd(dest, bytes.size(), "jit_lazy_compile_stub");
}

/*
 * compileBindJmpAltStub - the PLT-style binder entered from initial-form
 * jmpAlt sites via 'call [rbp + bindJmpAltStub]'.
 *
 * On entry:
 *   rax   = CodeOp* alternative (non-null; the site's jz filtered null)
 *   [rsp] = return address = siteHead + s_jmpAltRetOfs (identifies the site)
 *   rsp is 8 mod 16
 *
 * The stub never returns to the site: it calls bindJmpAltHelper (which
 * compiles the target if needed and patches the site to 'jmp rel32' when
 * safe), discards the return address, and tail-jumps to the target - or to
 * the backtrack handler if the helper yields nullptr. rdx/r10 are preserved
 * for symmetry with lazyCompileStub; nothing else is live across a taken
 * jmpAlt (the target block rederives everything from the register file).
 */
void CopyPatchJit::compileBindJmpAltStub() {
  auto& rt = sharedRuntime();
  CodeHolder code;
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);

  // 3 pushes: 8 - 24 = -16 == 0 mod 16 -> aligned for the inner call
  a.push(rcx);
  a.push(rdx);
  a.push(r10);

  a.mov(rsi, rax);                       // arg2 = CodeOp* alternative
  a.mov(rdx, qword_ptr(rsp, 24));        // arg3 = return address (under the 3 pushes)
  a.mov(rdi, rbp);                       // arg1 = ctx
  a.call(qword_ptr(rbp, offsetof(JitExecContext, bindJmpAltFunc)));

  a.pop(r10);
  a.pop(rdx);
  a.pop(rcx);
  a.add(rsp, 8);                         // discard return address - we never return

  a.test(rax, rax);
  Label toBt = a.new_label();
  a.jz(toBt);
  a.jmp(rax);
  a.bind(toBt);
  a.jmp(qword_ptr(rbp, offsetof(JitExecContext, backtrackHandler)));

  auto bytes = extractCode(code);
  void* dest = allocExec(bytes.size());
  memcpy(dest, bytes.data(), bytes.size());
  _bindJmpAltStub = dest;
  perfMapAdd(dest, bytes.size(), "jit_bind_stub");
}

/*
 * emitSsDispatchTail - everything after the lookup, shared by the SS and root
 * dispatch stubs. Entry: rdi = &ss->landingOp, rax = target CodeOp* or 0.
 *   found:     push {tp, alternative} if landingOp has one, then jump to the
 *              target's code (which re-checks the key itself)
 *   not found: jump to the alternative directly, or backtrack if there is none
 * The interpreter pushes first and pops on a miss; the effect is the same.
 * Never returns.
 */
void CopyPatchJit::emitSsDispatchTail(void* asm_ptr)
{
  auto& a = *static_cast<Assembler*>(asm_ptr);

  Label notFound = a.new_label();
  Label doPush   = a.new_label();
  Label dispatch = a.new_label();
  Label go       = a.new_label();
  Label goAlt    = a.new_label();
  Label bt       = a.new_label();

  a.test(rax, rax);
  a.jz(notFound);

  // --- FOUND: rax = target CodeOp* ---
  a.mov(rdx, rax);          // rdx = target (survives lazyCompileStub/expandStub)
  a.mov(rax, qword_ptr(rdi, offsetof(CodeTree::CodeOp, _alternative)));
  a.test(rax, rax);
  a.jz(dispatch);
  a.mov(rcx, rax);
  //  Same prefetch as emitPushAlt (see s_prefetchOn).
  if (CopyPatchJit::prefetchOn()) {
    a.prefetcht0(ptr(rcx, offsetof(CodeTree::CodeOp, _mcode)));
  }
  a.cmp(r15, rbx);
  a.jb(doPush);
  a.call(qword_ptr(rbp, offsetof(JitExecContext, expandStub)));
  a.bind(doPush);
  a.mov(qword_ptr(r15, 0), r13);
  a.mov(qword_ptr(r15, 8), rcx);
  a.add(r15, 16);
  a.bind(dispatch);
  a.mov(rax, qword_ptr(rdx, offsetof(CodeTree::CodeOp, _mcode)));
  a.test(rax, rax);
  a.jnz(go);
  a.mov(rcx, rdx);
  a.call(qword_ptr(rbp, offsetof(JitExecContext, lazyCompileStub)));
  a.test(rax, rax);
  a.jz(bt);                 // pushed alt (if any) is popped by backtrack
  a.bind(go);
  a.jmp(rax);

  // --- NOT FOUND: nothing pushed -> alternative directly, or backtrack ---
  a.bind(notFound);
  a.mov(rax, qword_ptr(rdi, offsetof(CodeTree::CodeOp, _alternative)));
  a.test(rax, rax);
  a.jz(bt);
  a.mov(rcx, rax);
  a.mov(rax, qword_ptr(rax, offsetof(CodeTree::CodeOp, _mcode)));
  a.test(rax, rax);
  a.jnz(goAlt);
  a.call(qword_ptr(rbp, offsetof(JitExecContext, lazyCompileStub)));
  a.test(rax, rax);
  a.jz(bt);
  a.bind(goAlt);
  a.jmp(rax);

  a.bind(bt);
  a.jmp(qword_ptr(rbp, offsetof(JitExecContext, backtrackHandler)));
}

/*
 * compileSsDispatchStub - shared body of every searched SearchStruct, compiled
 * once. Entered by 'jmp' from a per-SS landing stub with rdi = &ss->landingOp
 * and rsp 0 mod 16; the lookup is a call to ssLookupHelper.
 */
void CopyPatchJit::compileSsDispatchStub() {
  auto& rt = sharedRuntime();
  CodeHolder code;
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);

  // --- lookup: rax = ssLookupHelper(ctx, landingOp, ftData, tp) ---
  // Steady-state rsp is 0 mod 16; two pushes keep it 0 mod 16 at the call.
  // The second push doubles as the save slot for rdi (landingOp*).
  a.push(rdi);
  a.push(rdi);
  a.mov(rdx, r12);          // arg3 = ftData   (live register, ctx copy is stale)
  a.mov(rcx, r13);          // arg4 = tp
  a.mov(rsi, rdi);          // arg2 = landingOp
  a.mov(rdi, rbp);          // arg1 = ctx
  a.call(qword_ptr(rbp, offsetof(JitExecContext, ssLookupFunc)));
  a.pop(rdi);
  a.pop(rdi);               // rdi = landingOp again

  emitSsDispatchTail(&a);

  auto bytes = extractCode(code);
  void* dest = allocExec(bytes.size());
  memcpy(dest, bytes.data(), bytes.size());
  _ssDispatchStub = dest;
  perfMapAdd(dest, bytes.size(), "jit_ss_dispatch_stub");
}

/*
 * compileRootDispatchStub - shared body of the root partition table
 * (CodeTree::_root, SearchStruct::FN_TABLE), entered like the SS stub. The
 * table is indexed by symbol number, so the lookup is inline:
 *
 *     mov   eax, [r12 + r13*8]        ; low 32 bits of ft[tp]
 *     shr   eax, 3                    ; Entry::_number - the symbol
 *     cmp   rax, [rdi + tabLen]       ; bounds
 *     jae   .miss                     ; out of line, after the tail
 *     mov   rdx, [rdi + tabData]
 *     mov   rax, [rdx + rax*8]        ; partition head, or 0
 *                                     ; falls through into emitSsDispatchTail
 *
 * Relies on the Entry layout described in compileStencilCheckFun.
 *
 * There is no tag test. A non-function entry whose number is a live symbol
 * enters that symbol's partition, whose head is CHECK_FUN for that symbol and
 * compares the whole tagged dword, so it fails there; the untyped root
 * alternative, pushed by the tail, is then popped exactly where a miss would
 * have gone. Results and their order are unchanged. The interpreter's
 * tableLookup keeps its isFun() test.
 *
 * The entry is not expanded here; the partition head's CHECK_FUN does that.
 * tabData and tabLen are re-read on every pass, so growing the table needs no
 * patching. Misses are mostly filtered before the query is built (see
 * CodeTree::rootMayMatch).
 */
void CopyPatchJit::compileRootDispatchStub() {
  auto& rt = sharedRuntime();
  CodeHolder code;
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);

  using SS = CodeTree::SearchStruct;
  //  Both relative to &landingOp, which is what rdi holds.
  const int32_t dData = static_cast<int32_t>(offsetof(SS, tabData))
                      - static_cast<int32_t>(offsetof(SS, landingOp));
  const int32_t dLen  = static_cast<int32_t>(offsetof(SS, tabLen))
                      - static_cast<int32_t>(offsetof(SS, landingOp));
  static_assert(sizeof(FlatTerm::Entry) == 8, "root dispatch indexes ft[] with scale 8");
  static_assert(sizeof(CodeTree::CodeOp*) == 8, "root table slots are 8 bytes");
  static_assert(sizeof(size_t) == 8, "tabLen is compared as a qword");

  Label miss = a.new_label();
  Label tail = a.new_label();

#ifdef JIT_RATE_COUNTERS
  emitMovAbsRax(a, reinterpret_cast<uint64_t>(&g_jitStats.rootStubLookups));
  a.inc(qword_ptr(rax));
#endif

  a.mov(eax, dword_ptr(r12, r13, 3));
  //  rax now holds the zero-extended symbol number: the 32-bit mov and shr
  //  both clear bits 32-63, so the qword compare and the scaled index are
  //  sound. No tag test - see the comment above this function.
  a.shr(eax, static_cast<uint32_t>(FlatTerm::ENTRY_TAG_BITS));
  a.cmp(rax, qword_ptr(rdi, dLen));
  //  Not short_(): miss is bound after the tail, which is longer than rel8
  //  can be relied on to reach. Taken only on an out-of-range symbol.
  a.jae(miss);
  a.mov(rdx, qword_ptr(rdi, dData));
  a.mov(rax, qword_ptr(rdx, rax, 3));
#ifdef JIT_RATE_COUNTERS
  {
    //  rcx is free here and the tail loads it itself before use. test/jz
    //  re-derives the flags the tail starts with.
    Label noHit = a.new_label();
    a.test(rax, rax);
    a.short_().jz(noHit);
    emitMovAbsRcx(a, reinterpret_cast<uint64_t>(&g_jitStats.rootStubHits));
    a.inc(qword_ptr(rcx));
    a.bind(noHit);
  }
#endif
  //  A hit falls straight into the tail - no jmp. The out-of-range miss pays
  //  for that with one jump back, below.
  a.bind(tail);
  //  rdi = &landingOp, rax = partition head or 0: the tail's entry contract.
  emitSsDispatchTail(&a);

  //  Every path through the tail ends in a jump, so nothing falls into this.
  a.bind(miss);
  a.xor_(eax, eax);
  a.jmp(tail);

  auto bytes = extractCode(code);
  void* dest = allocExec(bytes.size());
  memcpy(dest, bytes.data(), bytes.size());
  _rootDispatchStub = dest;
  perfMapAdd(dest, bytes.size(), "jit_root_dispatch_stub");
}

/*
 * pushAlt - push {tp, alternative CodeOp*} onto the backtrack stack:
 *
 *   movabs rcx, <CodeOp* alt>   ; ALT_PTR_PUSH hole
 *   test   rcx, rcx
 *   jz     .noPush
 *   prefetcht0 [rcx + _mcode]   ; unless JIT_NO_PREFETCH
 *   cmp    r15, rbx             ; btCursor >= btEnd?
 *   jb     .doPush
 *   call   [rbp + expandStub]   ; cold: grow the buffer, reload r15/rbx
 * .doPush:
 *   mov    [r15+0], r13         ; tp
 *   mov    [r15+8], rcx         ; alternative CodeOp*
 *   add    r15, 16
 * .noPush:
 *
 * Clobbers rcx, and on the expand path the C helper's scratch registers;
 * rdx and r10 survive (the expand stub saves them), rax and r11 do not.
 *
 * The CodeOp* is pushed, not its _mcode, so the entry is also an interpreter
 * BTPoint and the alternative is resolved and compiled only if it is popped.
 * Not bound like jmpAlt: the pushed value lives only within one match.
 */
void CopyPatchJit::emitPushAlt(void* asm_ptr, Stencil& s, size_t base, bool hasAlt) {
  auto& a = *static_cast<Assembler*>(asm_ptr);

  //  No-alt variant: nothing to push.
  if (!hasAlt) return;

  size_t immOfs = emitMovAbsRcx(a, PH_ALT2) - base;
  s.holes.push_back({StencilHole::ALT_PTR_PUSH, static_cast<uint16_t>(immOfs)});
  s.altHoleCount++;

  Label noPush = a.new_label();
  Label doPush = a.new_label();

  a.test(rcx, rcx);
  a.jz(noPush);

  //  The line the backtrack handler loads _mcode from when it pops this entry
  //  (see s_prefetchOn). Before the capacity check, so the expand path gets it
  //  too.
  if (CopyPatchJit::prefetchOn()) {
    a.prefetcht0(ptr(rcx, offsetof(CodeTree::CodeOp, _mcode)));
  }

  a.cmp(r15, rbx);
  a.jb(doPush);

  a.call(qword_ptr(rbp, offsetof(JitExecContext, expandStub)));

  a.bind(doPush);
  a.mov(qword_ptr(r15, 0), r13);     // tp
  a.mov(qword_ptr(r15, 8), rcx);     // alternative CodeOp*
  a.add(r15, 16);

  a.bind(noPush);
}

/*
 * jmpAlt site - PLT-style lazily bound alternative dispatch.
 *
 * INITIAL form (as emitted; site start == movabs start):
 *   +0   movabs rax, <CodeOp* alt>        ; 10 bytes; ALT_PTR hole at +2
 *   +10  test   rax, rax
 *        jz     .bt                        ; null alternative -> backtrack
 *        call   [rbp + bindJmpAltStub]     ; never returns: binds site, jumps on
 *   .bt: jmp    [rbp + backtrackHandler]
 *
 * BOUND form (installed by bindJmpAltHelper):
 *   +0   jmp rel32 <target mcode>          ; overwrites the movabs head;
 *                                          ; resolved at decode - no BTB, no
 *                                          ; dependent loads, fetch streams on
 *   (+5..+9 dead imm tail; rest of the site unreachable but intact)
 *
 * patchAlternative restores the initial head (48 B8) whenever the op's
 * alternative changes, so index mutation never reasons about bound sites.
 *
 * Clobbers (either form/path): rax, rcx, rdi, rsi.
 */
void CopyPatchJit::emitJmpAlt(void* asm_ptr, Stencil& s, size_t base, bool hasAlt) {
  auto& a = *static_cast<Assembler*>(asm_ptr);

  //  No-alt variant: the site is just the backtrack jump (the whole fail path).
  if (!hasAlt) {
    a.jmp(qword_ptr(rbp, offsetof(JitExecContext, backtrackHandler)));
    return;
  }

  size_t siteStart = a.offset();
  size_t immOfs = emitMovAbsRax(a, PH_ALT1) - base;
  s.holes.push_back({StencilHole::ALT_PTR, static_cast<uint16_t>(immOfs)});
  s.altHoleCount++;

  Label bt = a.new_label();
  a.test(rax, rax);
  a.jz(bt);
  a.call(qword_ptr(rbp, offsetof(JitExecContext, bindJmpAltStub)));
  size_t retOfs = a.offset() - siteStart;
  if (s_jmpAltRetOfs == 0) {
    s_jmpAltRetOfs = retOfs;
  }
  ASS_EQ(s_jmpAltRetOfs, retOfs);   // all sites must share one byte layout
  a.bind(bt);
  a.jmp(qword_ptr(rbp, offsetof(JitExecContext, backtrackHandler)));
}

/*
 * emitNextJump-jmp rel32 to the next stencil
 * The rel32 is a PLACEHOLDER that gets patched at layout time
 */
void CopyPatchJit::emitNextJump(void* asm_ptr, Stencil& s, size_t base) {
  auto& a = *static_cast<Assembler*>(asm_ptr);
  // Emit: E9 <rel32>  (5 bytes total)
  // The rel32 placeholder will be overwritten at layout time.
  size_t jmpOfs = a.offset() - base;
  uint8_t jmpBuf[5] = { 0xE9 };
  memcpy(jmpBuf + 1, &PH_NEXT32, 4);
  a.embed(jmpBuf, 5);
  // Record the hole at offset+1 (the 4-byte immediate after the E9 opcode)
  s.holes.push_back({StencilHole::NEXT_REL32, static_cast<uint16_t>(jmpOfs + 1)});
}

void CopyPatchJit::compileStencilCheckFun(bool hasAlt, bool isHead) {
  Stencil& s = _stencils[hasAlt][isHead][CodeTree::CHECK_FUN];
  CodeHolder code;
  auto& rt = sharedRuntime();
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);
  size_t base = a.offset();
  if (isHead) emitBlockHeadCounter(a, s, base);
  emitOpsExecInc(a);

  Label fast = a.new_label();
  Label miss = a.new_label();

  //  Fused tag + functor compare: an Entry's tag is bits 0-2 and _number bits
  //  3-31 of its low dword (_content at offset 0, little-endian), so comparing
  //  that dword with (functor << 3) | FUN checks both at once.
  a.cmp(dword_ptr(r12, r13, 3), PH_FUNC);
  s.holes.push_back({StencilHole::FUN_TAGGED_IMM32,
                     static_cast<uint16_t>(a.offset() - 4 - base)});
  //  Branches internal to a stencil are short (rel8): asmjit does not relax
  //  forward jumps. The trailing next-jump stays rel32, it is a patched hole.
  a.short_().je(fast);

  //  Otherwise the only match is the same functor still FUN_UNEXPANDED, which
  //  needs Entry::expand() first.
  a.cmp(dword_ptr(r12, r13, 3), PH_FUNC);
  s.holes.push_back({StencilHole::FUN_UNEXP_TAGGED_IMM32,
                     static_cast<uint16_t>(a.offset() - 4 - base)});
  a.short_().jne(miss);

  //  expandEntryHelper(&ft[tp]), the address recomputed here so the fast path
  //  uses no register but r13.
  a.lea(rdi, ptr(r12, r13, 3));
  a.call(qword_ptr(rbp, offsetof(JitExecContext, expandEntryFunc)));
  a.short_().jmp(fast);

  // --- Mismatch: jmpAlt ---
  a.bind(miss);
  emitJmpAlt(&a, s, base, hasAlt);

  // --- Match ---
  //  Last, so its emitNextJump is the trailing NEXT_REL32 that emitBlock
  //  elides for non-final ops. Nothing falls in from 'miss': both emitJmpAlt
  //  variants end in an unconditional jump.
  a.bind(fast);
  emitPushAlt(&a, s, base, hasAlt);
  a.add(r13, FlatTerm::FUNCTION_ENTRY_COUNT);
  emitNextJump(&a, s, base);

  s.code = extractCode(code);
}

void CopyPatchJit::compileStencilCheckGroundTerm(bool hasAlt, bool isHead) {
  Stencil& s = _stencils[hasAlt][isHead][CodeTree::CHECK_GROUND_TERM];
  CodeHolder code;
  auto& rt = sharedRuntime();
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);
  size_t base = a.offset();
  if (isHead) emitBlockHeadCounter(a, s, base);
  emitOpsExecInc(a);

  // Load ft[tp]
  a.lea(rax, ptr(r12, r13, 3));
  a.mov(r11, qword_ptr(rax));
  a.mov(rdx, r11);
  a.and_(rdx, 7);
  Label tagOk = a.new_label();
  Label notFun = a.new_label();
  a.cmp(rdx, FlatTerm::FUN);
  a.short_().je(tagOk);
  a.cmp(rdx, FlatTerm::FUN_UNEXPANDED);
  a.short_().jne(notFun);
  a.bind(tagOk);

  // Compare Term* at ft[tp+1] with the target term
  // Target term is an 8-byte immediate, patchable
  size_t termOfs = emitMovAbsRdx(a, PH_GTERM) - base;
  s.holes.push_back({StencilHole::GROUND_TERM_PTR, static_cast<uint16_t>(termOfs)});

  a.cmp(rdx, qword_ptr(rax, 8));     // compare with FUN_TERM_PTR entry
  Label matched = a.new_label();
  a.short_().je(matched);

  a.bind(notFun);
  emitJmpAlt(&a, s, base, hasAlt);

  a.bind(matched);
  // Load FUN_RIGHT_OFS: (ft[tp+2]._content >> 3) & 0x1FFFFFFF
  a.mov(r10, qword_ptr(rax, 16));
  a.shr(r10, 3);
  a.and_(r10d, 0x1FFFFFFFu);
  emitPushAlt(&a, s, base, hasAlt);
  a.add(r13, r10);
  emitNextJump(&a, s, base);

  s.code = extractCode(code);
}

void CopyPatchJit::compileStencilAssignVar(bool hasAlt, bool isHead) {
  Stencil& s = _stencils[hasAlt][isHead][CodeTree::ASSIGN_VAR];
  CodeHolder code;
  auto& rt = sharedRuntime();
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);
  size_t base = a.offset();
  if (isHead) emitBlockHeadCounter(a, s, base);
  emitOpsExecInc(a);

  // Load ft[tp]
  a.lea(rax, ptr(r12, r13, 3));
  a.mov(r11, qword_ptr(rax));
  a.mov(rdx, r11);
  a.and_(rdx, 7);
  Label funCase = a.new_label();
  a.cmp(rdx, FlatTerm::VAR);
  a.short_().jne(funCase);

  // ---- Variable case ----
  // Construct TermList for var: (number << 2) | 1

  a.mov(rdx, r11);
  a.shr(rdx, 3);
  a.and_(edx, 0x1FFFFFFFu);
  a.shl(rdx, 2);
  a.or_(rdx, 1);

  emitPushAlt(&a, s, base, hasAlt);

  // Store to bindings[var].  The byte offset is a 4-byte immediate.
  // We use 'mov [r14 + disp32], rdx'-the disp32 is patchable.
  // Encoding: REX.W + 89 + ModRM(10,rdx,r14) + SIB(none) + disp32
  //   = 49 89 96 <disp32>
  {
    size_t varOfs = a.offset() - base + 3;  // disp32 starts at byte 3 of the instruction
    uint8_t inst[7] = { 0x49, 0x89, 0x96 };
    uint32_t ph = PH_VAROFS;
    memcpy(inst + 3, &ph, 4);
    a.embed(inst, 7);
    s.holes.push_back({StencilHole::VAR_BYTE_OFS, static_cast<uint16_t>(varOfs)});
  }

  a.inc(r13);
  // Jump over the fun-case to the next stencil
  emitNextJump(&a, s, base);

  // ---- Function case ----
  a.bind(funCase);
  // Load Term* from ft[tp+1] and FUN_RIGHT_OFS from ft[tp+2] BEFORE pushAlt
  // (pushAlt clobbers rax, rcx)
  a.mov(rdx, qword_ptr(rax, 8));      // Term* (FUN_TERM_PTR)
  a.mov(r10, qword_ptr(rax, 16));
  a.shr(r10, 3);
  a.and_(r10d, 0x1FFFFFFFu);          // FUN_RIGHT_OFS

  emitPushAlt(&a, s, base, hasAlt);

  // Store binding (rdx and r10 survive pushAlt-only rax,rcx clobbered)
  {
    size_t varOfs = a.offset() - base + 3;
    uint8_t inst[7] = { 0x49, 0x89, 0x96 };
    uint32_t ph = PH_VAROFS;
    memcpy(inst + 3, &ph, 4);
    a.embed(inst, 7);
    s.holes.push_back({StencilHole::VAR_BYTE_OFS, static_cast<uint16_t>(varOfs)});
  }

  a.add(r13, r10);
  // Fall through to next stencil
  emitNextJump(&a, s, base);

  s.code = extractCode(code);
}

void CopyPatchJit::compileStencilCheckVar(bool hasAlt, bool isHead) {
  Stencil& s = _stencils[hasAlt][isHead][CodeTree::CHECK_VAR];
  CodeHolder code;
  auto& rt = sharedRuntime();
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);
  size_t base = a.offset();
  if (isHead) emitBlockHeadCounter(a, s, base);
  emitOpsExecInc(a);

  // Load the existing binding from bindings[var]
  {
    // mov rdx, [r14 + disp32]  ->  49 8B 96 <disp32>
    size_t varOfs = a.offset() - base + 3;
    uint8_t inst[7] = { 0x49, 0x8B, 0x96 };
    uint32_t ph = PH_VAROFS;
    memcpy(inst + 3, &ph, 4);
    a.embed(inst, 7);
    s.holes.push_back({StencilHole::VAR_BYTE_OFS, static_cast<uint16_t>(varOfs)});
  }

  // Load ft[tp]
  a.lea(rax, ptr(r12, r13, 3));
  a.mov(r11, qword_ptr(rax));
  a.mov(r10, r11);
  a.and_(r10, 7);
  Label funCase = a.new_label();
  a.cmp(r10, FlatTerm::VAR);
  a.short_().jne(funCase);

  // ---- Variable case ----
  // Construct TermList for var and compare with binding
  a.mov(r10, r11);
  a.shr(r10, 3);
  a.and_(r10d, 0x1FFFFFFFu);
  a.shl(r10, 2);
  a.or_(r10, 1);
  Label varMatched = a.new_label();
  a.cmp(r10, rdx);
  a.short_().je(varMatched);
  // Mismatch
  emitJmpAlt(&a, s, base, hasAlt);
  a.bind(varMatched);
  emitPushAlt(&a, s, base, hasAlt);
  a.inc(r13);
  emitNextJump(&a, s, base);

  // ---- Function case ----
  a.bind(funCase);
  a.mov(r10, qword_ptr(rax, 8));      // Term*
  Label funMatched = a.new_label();
  a.cmp(r10, rdx);
  a.short_().je(funMatched);
  emitJmpAlt(&a, s, base, hasAlt);
  a.bind(funMatched);
  // Load FUN_RIGHT_OFS into r10 before pushAlt
  a.mov(r10, qword_ptr(rax, 16));
  a.shr(r10, 3);
  a.and_(r10d, 0x1FFFFFFFu);
  emitPushAlt(&a, s, base, hasAlt);
  a.add(r13, r10);
  emitNextJump(&a, s, base);

  s.code = extractCode(code);
}

void CopyPatchJit::compileStencilSuccessOrFail(bool hasAlt, bool isHead) {
  Stencil& s = _stencils[hasAlt][isHead][CodeTree::SUCCESS_OR_FAIL];
  CodeHolder code;
  auto& rt = sharedRuntime();
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);
  size_t base = a.offset();
  if (isHead) emitBlockHeadCounter(a, s, base);
  emitOpsExecInc(a);

  // Load op._content via op pointer
  size_t opOfs = emitMovAbsRax(a, PH_OPPTR) - base;
  s.holes.push_back({StencilHole::OP_IMM_PTR, static_cast<uint16_t>(opOfs)});

  a.mov(rdx, qword_ptr(rax, 0));      // rdx = _content
  Label isSuccess = a.new_label();
  a.test(rdx, rdx);
  a.short_().jnz(isSuccess);

  // Fail: jmpAlt
  emitJmpAlt(&a, s, base, hasAlt);

  // Success:
  a.bind(isSuccess);
  // Check curLInfo == 0
  a.mov(rcx, qword_ptr(rbp, offsetof(JitExecContext, curLInfo)));
  Label notFirstRound = a.new_label();
  a.test(rcx, rcx);
  a.short_().jnz(notFirstRound);

  // First round: pushAlt, then yield success
  emitPushAlt(&a, s, base, hasAlt);

  // Store op ptr into ctx
  size_t opOfs2 = emitMovAbsRax(a, PH_OPPTR) - base;
  s.holes.push_back({StencilHole::OP_IMM_PTR, static_cast<uint16_t>(opOfs2)});
  a.mov(qword_ptr(rbp, offsetof(JitExecContext, op)), rax);
  a.jmp(qword_ptr(rbp, offsetof(JitExecContext, successHandler)));

  // Not first round? ->backtrack
  a.bind(notFirstRound);
  emitJmpAlt(&a, s, base, hasAlt);

  s.code = extractCode(code);
}

void CopyPatchJit::compileStencilLitEnd(bool hasAlt, bool isHead) {
  Stencil& s = _stencils[hasAlt][isHead][CodeTree::LIT_END];
  CodeHolder code;
  auto& rt = sharedRuntime();
  code.init(rt.environment(), rt.cpu_features());
  Assembler a(&code);
  size_t base = a.offset();
  if (isHead) emitBlockHeadCounter(a, s, base);
  emitOpsExecInc(a);

  size_t opOfsChk = emitMovAbsRax(a, PH_OPPTR) - base;
  s.holes.push_back({StencilHole::OP_IMM_PTR, static_cast<uint16_t>(opOfsChk)});
  a.mov(rdx, qword_ptr(rax, 0));
  Label notFail = a.new_label();
  a.test(rdx, rdx);
  a.short_().jnz(notFail);
  emitJmpAlt(&a, s, base, hasAlt);

  a.bind(notFail);

  emitPushAlt(&a, s, base, hasAlt);

  // Store op ptr into ctx
  size_t opOfs = emitMovAbsRax(a, PH_OPPTR) - base;
  s.holes.push_back({StencilHole::OP_IMM_PTR, static_cast<uint16_t>(opOfs)});
  a.mov(qword_ptr(rbp, offsetof(JitExecContext, op)), rax);
  a.jmp(qword_ptr(rbp, offsetof(JitExecContext, successHandler)));

  s.code = extractCode(code);
}

//  --- BLOCK EMISSION ---
//
//  For each op in the block:
//    1. memcpy the stencil bytes to the output buffer, ELIDING the
//       trailing jmp-to-next for non-last ops (zero-cost fall-through)
//    2. Patch all holes with actual values
//    3. Record _mcode and _altPatchOfs on the CodeOp
//

void CopyPatchJit::emitBlock(CodeTree::CodeBlock* block) {
  ASS(_initialized);

  size_t nOps = block->length();
  if (nOps == 0) return;

  //  Which stencil variant an op takes. Phases 1 (sizing) and 3 (copying)
  //  must agree or the block is corrupt; op.alternative() cannot change here.
  auto variantOf = [](CodeTree::CodeOp& o) -> unsigned {
    return o.alternative() != nullptr ? 1u : 0u;
  };

  //  Offset of a stencil's trailing NEXT_REL32 hole (the highest one), or -1.
  auto findTrailingNextOfs = [](const Stencil& st) -> int {
    int maxOfs = -1;
    for (const auto& h : st.holes) {
      if (h.kind == StencilHole::NEXT_REL32 && static_cast<int>(h.offset) > maxOfs) {
        maxOfs = static_cast<int>(h.offset);
      }
    }
    return maxOfs;
  };

  // --- Phase 1: calculate total code size ---
  // For non-last ops, the trailing 5-byte jmp (E9 rel32) is elided because
  // the next stencil is laid out contiguously
  // Only the last op keeps its trailing jmp (to the BT stub)
  static constexpr size_t BT_STUB_SIZE = 6;

  size_t totalSize = BT_STUB_SIZE;
  for (size_t i = 0; i < nOps; i++) {
    CodeTree::CodeOp& op = (*block)[i];
    unsigned instr = op._instruction();
    ASS(instr != CodeTree::SEARCH_STRUCT);
    const Stencil& st = _stencils[variantOf(op)][i == 0][instr];
    size_t sz = st.code.size();
    if (i + 1 < nOps) {
      // Elide trailing jmp if present
      int trailOfs = findTrailingNextOfs(st);
      if (trailOfs >= 0) {
        sz = static_cast<size_t>(trailOfs) - 1;  // exclude E9 byte and rel32
      }
    }
    totalSize += sz;
  }

  // --- Phase 2: allocate contiguous executable memory ---
  uint8_t* buf = static_cast<uint8_t*>(allocExec(totalSize));
  size_t cursor = 0;
  g_jitStats.emitBlocks++; g_jitStats.emitBytes += totalSize;
  g_jitStats.emitOps += nOps;

  //  The block's allocation base (see g_blockBase).
  g_blockBase[&(*block)[0]] = buf;

  // --- Phase 3: copy-and-patch each op ---
  for (size_t i = 0; i < nOps; i++) {
    CodeTree::CodeOp& op = (*block)[i];
    unsigned instr = op._instruction();
    const unsigned var = variantOf(op);
    //  i == 0 picks the head variant; must match phase 1.
    const Stencil& st = _stencils[var][i == 0][instr];
    bool isLast = (i + 1 == nOps);
 
    // Determine the trailing NEXT_REL32 offset and copy size.
    int trailingNextOfs = findTrailingNextOfs(st);
    size_t copySize;
    if (!isLast && trailingNextOfs >= 0) {
      // Elide trailing jmp: copy up to (but not including) the E9 opcode
      copySize = static_cast<size_t>(trailingNextOfs) - 1;
    } else {
      copySize = st.code.size();
    }
 
    // (a) Copy stencil bytes
    uint8_t* dest = buf + cursor;
    memcpy(dest, st.code.data(), copySize);
    g_jitStats.emitOpsByKind[instr]++;
    g_jitStats.emitBytesByKind[instr] += copySize;
 
    // Record _mcode
    op._mcode = dest;
 
    // Reset patch offsets
    for (int j = 0; j < 4; j++) {
      op._altPatchOfs[j] = CodeTree::CodeOp::ALT_PATCH_NONE;
    }

    //  No-alt variant, no ALT holes: tag slot 0 and record the emitted size in
    //  slot 3 (patchAlternative finds the successor with it, ops being
    //  contiguous) and the op's index in slot 1 (queueForReemit finds the block
    //  head with it). An index that collides with the two sentinels is
    //  recorded as unknown, and that op gets the out-of-line patch instead.
    if (var == 0) {
      op._altPatchOfs[0] = ALT_NOALT_TAG;
      op._altPatchOfs[3] = static_cast<uint16_t>(copySize);
      op._altPatchOfs[1] = (i <= 0xFFFDu)
                             ? static_cast<uint16_t>(i)
                             : CodeTree::CodeOp::ALT_PATCH_NONE;
    }

    // (b) Patch holes
    int altPatchIdx = 0;
    for (const auto& hole : st.holes) {
      // Skip the trailing NEXT_REL32 hole if we elided it
      if (hole.kind == StencilHole::NEXT_REL32
          && static_cast<int>(hole.offset) == trailingNextOfs
          && !isLast) {
        continue;
      }

      // Skip any hole whose offset falls outside the copied region
      if (hole.offset >= copySize && hole.kind != StencilHole::NEXT_REL32) {
        continue;
      }

      uint8_t* target = dest + hole.offset;

      switch (hole.kind) {
        case StencilHole::ALT_PTR:
        case StencilHole::ALT_PTR_PUSH: {
          // Patch with the CodeOp* pointer
          // jmpAlt sites are emitted in INITIAL form (movabs head intact) and
          // bind themselves to a direct jmp rel32 on first execution via the
          // bind stub; pushAlt dereferences _mcode at push time.
          uintptr_t altVal = reinterpret_cast<uintptr_t>(op.alternative());
          memcpy(target, &altVal, 8);
          if (altVal) g_jitStats.altNonNull++; else g_jitStats.altNull++;
          // Record for future binary patching
          if (altPatchIdx < 4) {
            op._altPatchOfs[altPatchIdx++] = hole.offset;
          }
          break;
        }

        case StencilHole::FUN_TAGGED_IMM32:
        case StencilHole::FUN_UNEXP_TAGGED_IMM32: {
          uint32_t imm = taggedFunctorImm(op, hole.kind);
          memcpy(target, &imm, 4);
          break;
        }

        case StencilHole::BLOCK_LEN_IMM32: {
          //  Head variant only, so i == 0: the block's length.
          uint32_t len = static_cast<uint32_t>(nOps);
          memcpy(target, &len, 4);
          break;
        }

        case StencilHole::VAR_BYTE_OFS: {
          uint32_t byteOfs = static_cast<uint32_t>(op._arg() * sizeof(TermList));
          memcpy(target, &byteOfs, 4);
          break;
        }

        case StencilHole::GROUND_TERM_PTR: {
          uintptr_t termPtr = reinterpret_cast<uintptr_t>(op.getTargetTerm());
          memcpy(target, &termPtr, 8);
          break;
        }

        case StencilHole::OP_IMM_PTR: {
          uintptr_t opPtr = reinterpret_cast<uintptr_t>(&op);
          memcpy(target, &opPtr, 8);
          break;
        }

        case StencilHole::NEXT_REL32: {
          //  To the successor: the next op, or the backtrack stub after the
          //  last op.
          uintptr_t ipAfterJmp = reinterpret_cast<uintptr_t>(target) + 4;
          uintptr_t destAddr;
          if (isLast) {
            destAddr = reinterpret_cast<uintptr_t>(buf + totalSize - BT_STUB_SIZE);
          } else {
            destAddr = reinterpret_cast<uintptr_t>(buf + cursor + copySize);
          }
          int32_t rel = static_cast<int32_t>(destAddr - ipAfterJmp);
          memcpy(target, &rel, 4);
          break;
        }
      }
    }

    cursor += copySize;
  }

  // --- Phase 4: emit the backtrack stub ---
  // jmp [rbp + offsetof(JitExecContext, backtrackHandler)]
  // Encoding: FF /4 mod=10 rm=101(rbp) -> FF A5 <disp32>
  {
    uint8_t* stub = buf + totalSize - BT_STUB_SIZE;
    stub[0] = 0xFF;
    stub[1] = 0xA5;  // ModRM: mod=10, reg=100(/4), rm=101(rbp)
    uint32_t disp = static_cast<uint32_t>(offsetof(JitExecContext, backtrackHandler));
    memcpy(stub + 2, &disp, 4);
  }
  perfMapAdd(buf, totalSize, "cb_%p_g%lu_n%zu", (void*)block, ++g_emitGen, nOps);

}



//  SEARCH STRUCT EMISSION
//
//  The lookup runs over the SearchStruct's own vectors in a shared dispatch
//  stub, so the only per-SS code is a landing stub, emitted once for the SS's
//  lifetime:
//
//     movabs rdi, <&ss->landingOp>    ; 48 BF imm64  (stable address)
//     jmp    <dispatch stub>          ; E9 rel32, or FF A5 [rbp + ssDispatchStub]
//
//  Insertions and removals change only the vectors, and since landing stubs
//  never change, jmpAlt sites may bind to them like to any block.

void CopyPatchJit::emitSearchStruct(CodeTree::SearchStruct* ss) {
  ASS(_initialized);
  if (ss->landingOp._mcode) return;   // one-time; mutation needs no re-emission

  static constexpr size_t LANDING_STUB_SIZE = 16;
  //  The root's is 24: room for the absolute fallback below.
  static constexpr size_t ROOT_LANDING_STUB_SIZE = 24;
  const bool isRoot = (ss->kind == CodeTree::SearchStruct::FN_TABLE);
  const size_t stubSize = isRoot ? ROOT_LANDING_STUB_SIZE : LANDING_STUB_SIZE;
  //  Compiled on first use, before the landing stub that jumps to it.
  if (isRoot && !_rootDispatchStub) { compileRootDispatchStub(); }
  uint8_t* dest = static_cast<uint8_t*>(allocExec(stubSize));
  dest[0] = 0x48; dest[1] = 0xBF;                        // movabs rdi, imm64
  uintptr_t lp = reinterpret_cast<uintptr_t>(&ss->landingOp);
  memcpy(dest + 2, &lp, 8);
  //  Jump to the shared body directly when it is in rel32 range. A root stub
  //  never falls back to the generic stub (getTargetOp does not handle
  //  FN_TABLE); out of range it jumps to its own body through rax, which is
  //  dead here (root_land_indirect counts these).
  void* const body = isRoot ? _rootDispatchStub : _ssDispatchStub;
  bool direct = false;
  if (body) {
    int64_t rel = static_cast<int64_t>(reinterpret_cast<uintptr_t>(body))
                - static_cast<int64_t>(reinterpret_cast<uintptr_t>(dest) + 15);
    if (rel >= INT32_MIN && rel <= INT32_MAX) {
      int32_t r32 = static_cast<int32_t>(rel);
      dest[10] = 0xE9;                                   // jmp rel32
      memcpy(dest + 11, &r32, 4);
      memset(dest + 15, 0x90, stubSize - 15);            // pad
      direct = true;
    }
  }
  if (!direct && isRoot) {
    ASS(body);
    dest[10] = 0x48; dest[11] = 0xB8;                    // movabs rax, imm64
    uintptr_t bp = reinterpret_cast<uintptr_t>(body);
    memcpy(dest + 12, &bp, 8);
    dest[20] = 0xFF; dest[21] = 0xE0;                    // jmp rax
    memset(dest + 22, 0x90, stubSize - 22);              // pad
  } else if (!direct) {
    dest[10] = 0xFF; dest[11] = 0xA5;                    // jmp [rbp + disp32]
    uint32_t disp = static_cast<uint32_t>(offsetof(JitExecContext, ssDispatchStub));
    memcpy(dest + 12, &disp, 4);
  }
  ss->landingOp._mcode = dest;
  //  Two calls, not one with a chosen format: perfMapAdd is printf-checked.
  if (isRoot) { perfMapAdd(dest, stubSize, "root_%p_n%zu", (void*)ss, ss->length()); }
  else        { perfMapAdd(dest, stubSize, "ss_%p_n%zu", (void*)ss, ss->length()); }
  g_jitStats.ssEmits++; g_jitStats.ssBytes += stubSize;
  if (direct) g_jitStats.ssDirectStubs++; else g_jitStats.ssIndirectStubs++;
  if (isRoot && !direct) g_jitStats.rootLandIndirect++;
}


/*
 * emitOutOfLineOp - a standalone hasAlt copy of one op, for an op emitted from
 * the no-alt variant that later gets an alternative and is not re-emitted with
 * its block. The op's first five bytes become a jmp to the copy, which
 * continues at the op's successor. Unlike emitBlock: always the hasAlt
 * non-head variant, no trailing-jmp elision, and every NEXT_REL32 targets
 * `successor`.
 *
 * op._altPatchOfs is rewritten only once every hole is filled, so a failure
 * leaves the op as it was; op._mcode is left to the caller. Bytes count in
 * oolBytes, not emitBytes (sum of bytes_* == emit_bytes - 6 per block).
 */
uint8_t* CopyPatchJit::emitOutOfLineOp(CodeTree::CodeOp& op, uint8_t* successor)
{
  unsigned instr = op._instruction();
  if (instr == CodeTree::SEARCH_STRUCT) return nullptr;
  //  Non-head: the E9 over a head op bypasses its counter anyway, and there is
  //  no BLOCK_LEN_IMM32 to patch here.
  const Stencil& st = _stencils[1][0][instr];
  if (st.code.empty()) return nullptr;

  const size_t copySize = st.code.size();
  uint8_t* dest = static_cast<uint8_t*>(allocExec(copySize));
  if (!dest) return nullptr;
  memcpy(dest, st.code.data(), copySize);

  //  Staged: the NEXT_REL32 case can still fail after some holes are filled,
  //  and the op must then stay tagged and described by its in-block code.
  uint16_t staged[4] = { CodeTree::CodeOp::ALT_PATCH_NONE,
                         CodeTree::CodeOp::ALT_PATCH_NONE,
                         CodeTree::CodeOp::ALT_PATCH_NONE,
                         CodeTree::CodeOp::ALT_PATCH_NONE };

  int altPatchIdx = 0;
  for (const auto& hole : st.holes) {
    uint8_t* target = dest + hole.offset;

    switch (hole.kind) {
      case StencilHole::ALT_PTR:
      case StencilHole::ALT_PTR_PUSH: {
        uintptr_t altVal = reinterpret_cast<uintptr_t>(op.alternative());
        memcpy(target, &altVal, 8);
        if (altVal) g_jitStats.altNonNull++; else g_jitStats.altNull++;
        if (altPatchIdx < 4) {
          staged[altPatchIdx++] = hole.offset;
        }
        break;
      }

      case StencilHole::FUN_TAGGED_IMM32:
      case StencilHole::FUN_UNEXP_TAGGED_IMM32: {
        uint32_t imm = taggedFunctorImm(op, hole.kind);
        memcpy(target, &imm, 4);
        break;
      }

      case StencilHole::VAR_BYTE_OFS: {
        uint32_t byteOfs = static_cast<uint32_t>(op._arg() * sizeof(TermList));
        memcpy(target, &byteOfs, 4);
        break;
      }

      case StencilHole::GROUND_TERM_PTR: {
        uintptr_t termPtr = reinterpret_cast<uintptr_t>(op.getTargetTerm());
        memcpy(target, &termPtr, 8);
        break;
      }

      case StencilHole::OP_IMM_PTR: {
        uintptr_t opPtr = reinterpret_cast<uintptr_t>(&op);
        memcpy(target, &opPtr, 8);
        break;
      }

      case StencilHole::BLOCK_LEN_IMM32: {
        //  Unreachable: only head variants carry this hole. Listed so that
        //  -Wswitch covers this switch too; patched to 0, not the placeholder.
        ASS(false);
        uint32_t zero = 0;
        memcpy(target, &zero, 4);
        break;
      }

      case StencilHole::NEXT_REL32: {
        int64_t ipAfterJmp = static_cast<int64_t>(reinterpret_cast<uintptr_t>(target) + 4);
        int64_t rel = static_cast<int64_t>(reinterpret_cast<uintptr_t>(successor)) - ipAfterJmp;
        if (rel < INT32_MIN || rel > INT32_MAX) {
          g_jitStats.oolUnreachable++;
          //  Nothing points at the copy yet, so give the space back.
          freeExec(dest);
          return nullptr;
        }
        int32_t r = static_cast<int32_t>(rel);
        memcpy(target, &r, 4);
        break;
      }
    }
  }

  //  Commit. From here the op is described by the copy, so later changes to its
  //  alternative patch the copy through the ordinary immediate-rewrite path.
  for (int j = 0; j < 4; j++) { op._altPatchOfs[j] = staged[j]; }

  //  Counted only on success: ool_bytes is live out-of-line code.
  g_jitStats.oolBytes += copySize;

  return dest;
}

/*
 * patchAlternative - called whenever op->_alternative changes on an op that
 * has compiled code. Two jobs:
 *
 *   1. For jmpAlt sites: restore the INITIAL head (movabs rax = 48 B8),
 *      undoing any bound 'jmp rel32' - the unbind side of the PLT protocol.
 *   2. For every ALT hole: overwrite the 8-byte CodeOp* immediate.
 *
 * The hole kind is recovered from the SITE'S OWN BYTES at ofs-2, which are
 * fully determined by our own writers and nothing else:
 *     48 B8  movabs rax  -> jmpAlt site, initial form
 *     E9 ..  jmp rel32   -> jmpAlt site, bound form (unbind first)
 *     48 B9  movabs rcx  -> pushAlt site (immediate rewrite only)
 * Anything else means the site is not what we think it is: refuse to touch
 * it and count patch_badsite (must stay 0).
 */
void CopyPatchJit::patchAlternative(CodeTree::CodeOp* op) {
  if (!op->_mcode) return;
  if (op->isSearchStruct()) return;
  g_jitStats.patchAltCalls++;
  uintptr_t alt = reinterpret_cast<uintptr_t>(op->alternative());
  auto base = static_cast<uint8_t*>(op->_mcode);

  //  No-alt form (reached when the block is not re-emitted): there is no ALT
  //  hole, so the op's first five bytes become a jmp to a full out-of-line
  //  copy that continues at this op's successor. Safe because no stencil
  //  branches into its own first five bytes and the other holes are written
  //  only at emission. Assumes index mutation never interleaves with matching;
  //  the backtrack stack holds CodeOp*, not code addresses.
  if (op->_altPatchOfs[0] == ALT_NOALT_TAG) {
    if (!alt) return;                       // still null: nothing to do
    g_jitStats.altFirstAppear++;

    uint8_t* successor = base + op->_altPatchOfs[3];
    uint8_t* copy = emitOutOfLineOp(*op, successor);
    if (!copy) {
      //  UNSOUND if this ever fires: the alternative is unreachable from
      //  compiled code and the match set is incomplete. Must stay 0.
      g_jitStats.oolFailed++;
      return;
    }

    int64_t rel = static_cast<int64_t>(reinterpret_cast<uintptr_t>(copy))
                - static_cast<int64_t>(reinterpret_cast<uintptr_t>(base) + 5);
    if (rel < INT32_MIN || rel > INT32_MAX) {
      //  Also unsound: entries via _mcode reach the copy but fall-through from
      //  the previous op in the block does not. Must stay 0.
      g_jitStats.oolUnreachable++;
      op->_mcode = copy;
      return;
    }

    int32_t r32 = static_cast<int32_t>(rel);
    base[0] = 0xE9;
    memcpy(base + 1, &r32, 4);
    op->_mcode = copy;
    g_jitStats.oolPatches++;
    return;
  }

  //  Residual safety net: a non-null alternative on an op that is neither
  //  tagged nor carries a hole would be silently lost. Must stay 0.
  {
    bool hasHole = false;
    for (int j = 0; j < 4; j++) {
      if (op->_altPatchOfs[j] != CodeTree::CodeOp::ALT_PATCH_NONE) { hasHole = true; break; }
    }
    if (alt && !hasHole) { g_jitStats.altLostPatch++; return; }
  }

  for (int j = 0; j < 4; j++) {
    auto ofs = op->_altPatchOfs[j];
    if (ofs == CodeTree::CodeOp::ALT_PATCH_NONE) continue;
    uint8_t* head = base + ofs - 2;
    if (head[0] == 0xE9) { g_jitStats.unbinds++; head[0] = 0x48; head[1] = 0xB8; }
    else if (head[0] == 0x48 && (head[1] == 0xB8 || head[1] == 0xB9)) { /* initial form */ }
    else { g_jitStats.patchBadSite++; continue; }
    memcpy(base + ofs, &alt, sizeof(uintptr_t));
    g_jitStats.patchAltStores++;
  }
}


} // namespace Indexing