/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */


#ifndef __TimeProfiling__
#define __TimeProfiling__

#if VTIME_PROFILING
// only needed when profiling is on: these are expensive to parse (<chrono> especially)
// and this header is included nearly everywhere, so don't pay for them otherwise
#include "Lib/MacroUtils.hpp"
#include <atomic>
#include <chrono>
#include <ostream>
#include <memory>
#include <tuple>
#include <vector>
#endif

namespace Shell {

#if VTIME_PROFILING

/**
 * Enables the runtime of the current block to be measured.
 * Time traces are stored in a tree starting with a root node that measures the runtime of the whole
 * probram execution, and subtrees that correspond to calls to TIME_TRACE.
 * The parameter \param name is a human-readable name to be presented when the time trace is being
 * outputted.
 * If you want two blocks to contribute to the same node in the tree, they have to occur in the same
 * subtree, and have to have the same const char* name. Note that just specifying the same literal
 * twice does not guarantee that const char* are the same, even though that is the case for some
 * compilers. Therefore one should use one static const char* for these kind of measurements.
 *
 * In addition to the time profiling tree a flattened version of the tree is being outputted at the
 * end of a program execution, that presents the sum of all the runtimes a node was encountered on
 * any branch of the tree.
 *
 * It is important to note that calls to this macro may perform allocations (i.e. the first time
 * when it is called on a certain level of the trace tree). Therefore it should be avoided in
 * recursive functions.
 * Further it should be noted that the macro introduces some overhead, hence it should also be
 * avoided to be used in parts of the codebase that are called very often and only perform short
 * tasks.
 * ```
 */
#define TIME_TRACE(name)                                                                            \
  Shell::TimeTrace::ScopedTimer CONCAT_IDENTS(__time_trace_, __LINE__) (name);

/**
 * same as TIME_TRACE, but measures the time it takes for an expression to be evaluated. the
 * arguments ... are the expression to be time profiled.
 */
#define TIME_TRACE_EXPR(name, ...)                                                                  \
  [&](){ TIME_TRACE(name); return __VA_ARGS__; }()

/**
 * sets a new node as the root of the time trace. this is useful when launching child process.
 * The subtree will be set to the original root, when the call of TIME_TRACE_NEW_ROOT goes out of
 * scope.  Therefore the statistics must be outputted before that to see any effect of this call.
 */
#define TIME_TRACE_NEW_ROOT(name)                                                                   \
  TIME_TRACE(name)                                                                                  \
  Shell::TimeTrace::ScopedChangeRoot CONCAT_IDENTS(__change_root_, __LINE__);

#else // !VTIME_PROFILING

#define TIME_TRACE(name) {}
#define TIME_TRACE_EXPR(name, ...) __VA_ARGS__
#define TIME_TRACE_NEW_ROOT(name)

#endif // VTIME_PROFILING

#if VTIME_PROFILING

/**
 * A class to trace time for particular blocks. this class shall never be used directly,
 * as it is preprocessed away when the flag VTIME_PROFILING is set to false.
 * Use the macros TIME_TRACE, TIME_TRACE_EXPR, and TIME_TRACE_NEW_ROOT instead.
 */
class TimeTrace
{
public:
  // Let's fake a big enum like the one we used to have using a bunch of constexpr's
  // (NB: TimeTrace can only group TIME_TRACE calls with identical identifiers as pointers
  //  so always going through one place to declare a TIME_TRACE-able call site sounds like a nice routine)
  static constexpr const char* const CLAUSE_GENERATION = "clause generation";
  static constexpr const char* const CONSEQUENCE_FINDING = "consequence finding";
  static constexpr const char* const FMB_DEFINITION_INTRODUCTION = "fmb definition introduction";
  static constexpr const char* const FMB_MONOTONICITY = "fmb monotonicity";
  static constexpr const char* const HYPER_SUP = "hyper superposition";
  static constexpr const char* const LITERAL_ORDER_AFTERCHECK = "literal order aftercheck";
  static constexpr const char* const PARSING = "parsing";
  static constexpr const char* const PASSIVE_CONTAINER_MAINTENANCE = "passive container maintenance";
  static constexpr const char* const PREPROCESSING = "preprocessing";
  static constexpr const char* const PROPERTY_EVALUATION = "property evaluation";
  static constexpr const char* const AVATAR_SAT_SOLVER = "SAT solver";
  static constexpr const char* const SPLITTING = "splitting";
  static constexpr const char* const SHUFFLING = "shuffling things";
  static constexpr const char* const SINE_SELECTION = "sine selection";
  static constexpr const char* const TERM_SHARING = "term sharing";

private:
  using Clock = std::chrono::steady_clock;
  using Duration = typename Clock::duration;
  using TimePoint = typename Clock::time_point;

  TimeTrace(TimeTrace     &&) = delete;
  TimeTrace(TimeTrace const&) = delete;

  class Measurements {
    Duration _sum;
    unsigned _cnt;
    // user-space instructions retired inside the measured blocks; 0 when the
    // hardware counter is unavailable (see Lib/PerfInstructions.hpp)
    long long _instrSum;

  public:
    void add(Duration d, long long instr) {
      _cnt += 1;
      _sum += d;
      _instrSum += instr;
    }
    void remove(Duration d, long long instr) {
      _cnt -= 1;
      _sum -= d;
      _instrSum -= instr;
    }
    Duration sum() const { return _sum; }
    unsigned cnt() const { return _cnt; }
    long long instr() const { return _instrSum; }
    Duration avg() const { return sum() / cnt(); }
    void extend(Measurements other) {
      _sum += other._sum;
      _cnt += other._cnt;
      _instrSum += other._instrSum;
    }
  };


  // NB: deliberately *not* USE_ALLOCATOR, and std::vector rather than Lib::Stack.
  // The whole trace is walked and (in flatten()) rebuilt by the timer thread when a
  // resource limit is reached, while the main thread is still proving. Vampire's
  // GLOBAL_SMALL_OBJECT_ALLOCATOR is plain free lists with no synchronisation, so
  // anything here that allocated through it would corrupt the prover's heap.
  struct Node {
    const char* name;
    std::vector<std::unique_ptr<Node>> children;
    Measurements measurements;
    Node(const char* name) : name(name), children(), measurements() {}
    struct NodeFormatOpts ;
    void printPrettyRec(std::ostream& out, NodeFormatOpts& opts);
    void printPrettySelf(std::ostream& out, NodeFormatOpts& opts);
    void serialize(std::ostream& out);
    Duration totalDuration() const;

    Node clone() const;

    Node flatten();
    void _focus(const char* name, Node& newRoot);
    Node focus(const char* name);
    void extendWith(Node const& n);
    struct FlattenState;
    void flatten_(FlattenState&);
  };

  friend std::ostream& operator<<(std::ostream& out, Duration const& self);
  TimeTrace();

public:
  static TimeTrace _instance;
  static TimeTrace& instance() { return _instance; }

  class ScopedTimer {
    TimeTrace& _trace;
    // whether this timer actually pushed a node. Must be remembered rather than
    // re-testing _enabled in the destructor: the flag can be cleared in between (see
    // setEnabled), and skipping only the pop would unbalance _stack and mis-attribute
    // every subsequent scope.
    bool _active;
#if VDEBUG
    TimePoint _start;
    const char* _name;
#endif
  public:
    ScopedTimer(const char* name);
    ScopedTimer(TimeTrace& trace, const char* name);
    ~ScopedTimer();
  };


  class ScopedChangeRoot {
    TimeTrace& _trace;
  public:
    ScopedChangeRoot();
    ScopedChangeRoot(TimeTrace& trace);
    ~ScopedChangeRoot();
  };

  void printPretty(std::ostream& out);
  void serialize(std::ostream& out);
  /**
   * Enable or disable time tracing.
   *
   * Clearing the flag *freezes* the trace: no further node is created and no further
   * measurement is recorded, including by scopes that are already open. That is what
   * makes it safe(ish) for the timer thread to print the trace out from under a still
   * running main thread -- see Lib/Timer.cpp, limitReached().
   */
  void setEnabled(bool);

  /**
   * Re-base the instruction-counter readings of the currently open scopes -- in
   * practice just [root], which is entered before the counter exists at all.
   *
   * Called by Timer::reinitialise() once the perf event has been opened and reset,
   * so that [root] measures instructions from the counter's own origin rather than
   * reporting none.
   */
  void rebaseInstructionCounters();
private:

  Node _root;
  std::vector<Node*> _tmpRoots;
  // node, and the time / instruction-counter readings taken when it was entered
  // (the instruction reading is -1 when the hardware counter is unavailable)
  std::vector<std::tuple<Node*, TimePoint, long long>> _stack;
  // read on every TIME_TRACE scope and written by the timer thread
  std::atomic<bool> _enabled;
};

#endif // VTIME_PROFILING

} // namespace Shell

#endif // __TimeProfiling__
