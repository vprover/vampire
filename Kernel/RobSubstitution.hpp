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
 * @file RobSubstitution.hpp
 * Defines class RobSubstitution.
 *
 */

#ifndef __RobSubstitution__
#define __RobSubstitution__


#include <bit>
#include <cstdint>
#include <memory>
#include <type_traits>

#include "Forwards.hpp"
#include "Lib/Backtrackable.hpp"
#include "Lib/Recycled.hpp"
#include "Term.hpp"
#include "Lib/Hash.hpp"
#include "Lib/Map.hpp"
#include "Lib/Metaiterators.hpp"
#include "Kernel/BottomUpEvaluation.hpp"
#include "Lib/Environment.hpp"
#include "Kernel/TypedTermList.hpp"

#if VDEBUG
#include <iostream>
#endif


const int GLUE_INDEX=-2;
const int UNBOUND_INDEX=-1;

namespace Kernel
{

struct VarSpec
{
  VarSpec() {}
  VarSpec(TermList var, int index) : _self(var), index(index) { ASS(var.isVar()) }

  friend std::ostream& operator<<(std::ostream& out, VarSpec const& self);

  TermList _self;
  /** index of variable bank */
  int index;
  bool special() const { return _self.isSpecialVar(); }
  unsigned var() const { return _self.var(); }
  TermList varAsTermlist() const { return TermList::var(var(), special()); }

  auto asTuple() const { return std::tie(_self, index); }
  IMPL_COMPARISONS_FROM_TUPLE(VarSpec)
};

struct TermSpec {
  TermSpec() {}

  TermSpec(TermList t, int i) : term(t), index(t.isTerm() && t.term()->shared() && t.ground() ? 0 : i) {}
  TermSpec(VarSpec v) : term(v.varAsTermlist()), index(v.index) {}

  auto asTuple() const -> decltype(auto) { return std::tie(term, index); }
  IMPL_COMPARISONS_FROM_TUPLE(TermSpec)

  TermList term;
  int index;
  bool sameTermContent(const TermSpec& ts) const
  {
    bool termSameContent=term.sameContent(&ts.term);
    if(!termSameContent && term.isTerm() && term.term()->isLiteral() &&
      ts.term.isTerm() && ts.term.term()->isLiteral()) {
      const Literal* l1=static_cast<const Literal*>(term.term());
      const Literal* l2=static_cast<const Literal*>(ts.term.term());
      if(l1->functor()==l2->functor() && l1->arity()==0) {
        return true;
      }
    }
    if(!termSameContent) {
      return false;
    }
    return index==ts.index || term.isSpecialVar() ||
      (term.isTerm() && (
  (term.term()->shared() && term.term()->ground()) ||
   term.term()->arity()==0 ));
  }

  TermSpec sort() const { return TermSpec(SortHelper::getResultSort(term.term()), index); }

  friend std::ostream& operator<<(std::ostream& out, TermSpec const& self);

  bool isVar() const { return term.isVar(); }
  VarSpec varSpec() const { return VarSpec(term, index); }
  bool isTerm() const { return term.isTerm(); }

  TermSpec termArgSort(unsigned i) const { return TermSpec(SortHelper::getTermArgSort(term.term(), i), index); }
  TermSpec anyArgSort(unsigned i) const { return TermSpec(SortHelper::getArgSort(term.term(), i), index); }

  unsigned nTypeArgs() const { return term.term()->numTypeArguments(); }
  unsigned nTermArgs() const { return term.term()->numTermArguments(); }
  unsigned nAllArgs() const { return term.term()->arity(); }

  // TODO remove unnecessary function call
  TermSpec termArg(unsigned i) const { return TermSpec(this->term.term()->termArg(i), this->index); }
  TermSpec typeArg(unsigned i) const { return TermSpec(this->term.term()->typeArg(i), this->index); }
  TermSpec anyArg (unsigned i) const { return TermSpec(*this->term.term()->nthArgument(i), this->index); }

  auto typeArgs() const { return range(0, nTypeArgs()).map([this](auto i) { return typeArg(i); }); }
  auto termArgs() const { return range(0, nTermArgs()).map([this](auto i) { return termArg(i); }); }
  auto allArgs()  const { return range(0, nAllArgs()).map([this](auto i) { return anyArg(i); }); }

  bool deepEqCheck(const TermSpec& t2) const {
    TermSpec const& t1 = *this;
    if (t1.term.sameContent(t2.term)) {
      return t1.isVar() ? t1.index == t2.index 
                        : (t1.index == t2.index || t1.term.term()->ground());
    } else {
      if (t1.isTerm() != t2.isTerm()) return false;
      if (t1.isVar()) {
        ASS(t2.isVar() && (t1.term.var() != t2.term.var() || t1.term.isSpecialVar() != t2.term.isSpecialVar()))
        return false;
      }
      return t1.functor() == t2.functor() 
        && t1.allArgs().zip(t2.allArgs()).all([](auto pair) { return pair.first.deepEqCheck(pair.second); });
    }
  }


  TermList::Top top() const { return this->term.top(); }
  unsigned functor() const { return term.term()->functor(); }

  TermList toTerm(Kernel::RobSubstitution& s) const;
  TermList toGluedTerm(Kernel::RobSubstitution& s) const;


  bool isSort() const
  { return this->term.term()->isSort(); }

  bool sortIsBoolOrVar() const
  { 
    if (!isTerm()) return false;
    auto fun = env.signature->getFunction(functor());
    auto op = fun->type();
    TermList res = op->result();
    return res.isVar() || res == AtomicSort::boolSort();
  }

  bool isNumeral() const { return theory->isInterpretedNumber(this->term); }

  bool definitelyGround() const 
  { return this->term.isTerm() 
        && this->term.term()->shared() 
        && this->term.term()->ground(); }

  unsigned groundWeight() const 
  {
    ASS(definitelyGround())
    return this->term.weight();
  }

  template<class Deref>
  static int compare(TermSpec const& lhs, TermSpec const& rhs, Deref deref) {
    Recycled<Stack<std::pair<TermSpec, TermSpec>>> todo;
    todo->push(std::make_pair(lhs,rhs));
    while (todo->isNonEmpty()) {
      auto lhs_ = std::move(todo->top().first);
      auto rhs_ =           todo->pop().second;
      auto& lhs = deref(lhs_);
      auto& rhs = deref(rhs_);

      if (lhs.isTerm() != rhs.isTerm()) {
        return lhs.isVar() ? -1 : 1;

      } else {
        if (lhs.isTerm()) {
          if (lhs.functor() != rhs.functor()) {
            return lhs.functor() < rhs.functor() ? -1 : 1;
          } else {
            todo->loadFromIterator(lhs.allArgs().zip(rhs.allArgs()));
          }
        } else {
          ASS(lhs.isVar() && rhs.isVar())
          auto v1 = lhs.varSpec();
          auto v2 = rhs.varSpec();
          if (v1 != v2) {
            return v1.asTuple() < v2.asTuple() ? -1 : 1;
          }
        }
      }
    }
    return 0;
  }
};

// hash a VarSpec by combining the variable's content word with its bank index
struct VarSpecHash {
  static unsigned hash(VarSpec v) { return HashUtils::combine(v._self.content(), v.index); }
};

// hash a TermSpec by its term and its bank index
struct TermSpecHash {
  static unsigned hash(TermSpec const& s)
  { return TupleHash<TermListHash, FnvHash>::hash(s.asTuple()); }
};

/** A wrapper around TermSpec that automatically dereferences the TermSpec with respect to some RobSubstition when 
 * used with BottomUpEvaluation.  This means for example if we evaluate some TermSpec * `g(X, Y)` in a context 
 * `{ X -> a, Y -> f(X) }` it behaves as if we would evaluate `g(a,f(a))`.  */
struct AutoDerefTermSpec
{
  TermSpec term;

  AutoDerefTermSpec(TermSpec const& t, RobSubstitution const* s);
  explicit AutoDerefTermSpec(AutoDerefTermSpec const& other) : term(other.term) {}
  AutoDerefTermSpec(AutoDerefTermSpec && other) = default;
  friend std::ostream& operator<<(std::ostream& out, AutoDerefTermSpec const& self);

  struct Context 
  { RobSubstitution const* subs; };
};

// Only shared terms have stable contents for the lifetime of the substitution.
template<class Result>
class SharedTermMemo
{
  Map<TermSpec, Result, TermSpecHash> _memo;
public:
  SharedTermMemo(SharedTermMemo &&) = default;
  SharedTermMemo& operator=(SharedTermMemo &&) = default;
  SharedTermMemo() : _memo() {}

  auto memoKey(AutoDerefTermSpec const& arg) -> Option<TermSpec>
  { 
    const auto t = arg.term.term;
    if (t.isTerm() && t.term()->shared()) {
      return some(arg.term);
    } else {
      return {};
    }
  }

  Option<Result> get(AutoDerefTermSpec const& arg)
  { 
    auto key = memoKey(arg);
    return key.isSome()
       ? _memo.tryGet(*key).toOwned()
       : Option<Result>(); 
  }

  template<class Init> Result getOrInit(AutoDerefTermSpec const& orig, Init init)
  { 
    auto key = memoKey(orig);
    return key.isSome() ? _memo.getOrInit(*key, init)
                        : init(); 
  }
  void reset() { _memo.reset(); }
  bool isEmpty() const { return _memo.isEmpty(); }
};

class UnificationConstraint
{
  TermSpec _t1;
  TermSpec _t2;
  TermSpec _sort;
public:
  UnificationConstraint() {}
  USE_ALLOCATOR(UnificationConstraint)
  auto asTuple() const -> decltype(auto) { return std::tie(_t1, _t2, _sort); }
  IMPL_COMPARISONS_FROM_TUPLE(UnificationConstraint);

  UnificationConstraint(TermSpec t1, TermSpec t2, TermSpec sort)
  : _t1(std::move(t1)), _t2(std::move(t2)), _sort(std::move(sort))
  {}

  Option<const Literal*> toLiteral(RobSubstitution& s);

  TermSpec const& lhs() const { return _t1; }
  TermSpec const& rhs() const { return _t2; }
  TermSpec const& sort() const { return _sort; }

  friend std::ostream& operator<<(std::ostream& out, UnificationConstraint const& self)
  { return out << self._t1 << " ?= " << self._t2; }
};

using namespace Lib;

/**
 * Direct-indexed variable map for dense ordinary (bank, var) pairs, with an
 * overflow Map<VarSpec, T, VarSpecHash> for larger indices, higher banks,
 * negative banks (e.g. GLUE_INDEX / UNBOUND_INDEX), and special variables.
 *
 * Dense ordinary variables in [0..FAST_BANKS) x [0..FAST_VARS) are stored in
 * an inline array guarded by a 64-bit occupancy bitmask: O(1) single-probe
 * hits and misses with no hashing, no linear probing, and O(1) reset().
 */
template<class T>
class DirectVarMap
{
public:
  static constexpr unsigned FAST_BANKS = 4;
  static constexpr unsigned FAST_VARS = 16;
  static constexpr unsigned FAST_SLOTS = FAST_BANKS * FAST_VARS;
  static_assert(FAST_SLOTS <= 64);

private:
  union Slot {
    unsigned char raw;
    T val;
    Slot() {}
    ~Slot() requires std::is_trivially_destructible_v<T> = default;
    ~Slot() {}
  };

  uint64_t _fastOcc = 0;
  mutable bool _overflowUsed = false;
  mutable Map<VarSpec, T, VarSpecHash> _overflow;
  Slot _fastSlots[FAST_SLOTS];

  void destroyFastSlots()
  {
    if constexpr (!std::is_trivially_destructible_v<T>) {
      uint64_t m = _fastOcc;
      while (m) {
        unsigned i = static_cast<unsigned>(std::countr_zero(m));
        m &= m - 1;
        std::destroy_at(&_fastSlots[i].val);
      }
    }
    _fastOcc = 0;
  }

  void moveFrom(DirectVarMap&& other) noexcept
  {
    _overflow = std::move(other._overflow);
    _overflowUsed = other._overflowUsed;
    other._overflowUsed = false;
    uint64_t m = other._fastOcc;
    while (m) {
      unsigned i = static_cast<unsigned>(std::countr_zero(m));
      m &= m - 1;
      std::construct_at(&_fastSlots[i].val, std::move(other._fastSlots[i].val));
      if constexpr (!std::is_trivially_destructible_v<T>) {
        std::destroy_at(&other._fastSlots[i].val);
      }
      _fastOcc |= (uint64_t(1) << i);
    }
    other._fastOcc = 0;
  }

public:
  DirectVarMap() = default;
  ~DirectVarMap() { destroyFastSlots(); }

  DirectVarMap(const DirectVarMap&) = delete;
  DirectVarMap& operator=(const DirectVarMap&) = delete;

  DirectVarMap(DirectVarMap&& other) noexcept { moveFrom(std::move(other)); }
  DirectVarMap& operator=(DirectVarMap&& other) noexcept
  {
    if (this != &other) {
      destroyFastSlots();
      moveFrom(std::move(other));
    }
    return *this;
  }

  static inline bool fastSlot(VarSpec v, unsigned& slot)
  {
    unsigned bank = static_cast<unsigned>(v.index);
    unsigned var = v.var();
    if (__builtin_expect((bank < FAST_BANKS) & (var < FAST_VARS) & !v.special(), 1)) {
      slot = (bank << 4) | var;
      return true;
    }
    return false;
  }

  inline T* getFastPtr(unsigned slot) const
  {
    return (_fastOcc & (uint64_t(1) << slot)) ? const_cast<T*>(&_fastSlots[slot].val) : nullptr;
  }

  inline T* getPtr(VarSpec v) const
  {
    unsigned slot;
    if (__builtin_expect(fastSlot(v, slot), 1)) {
      return (_fastOcc & (uint64_t(1) << slot)) ? const_cast<T*>(&_fastSlots[slot].val) : nullptr;
    }
    return _overflow.getPtr(v);
  }

  Option<T&> find(VarSpec v)
  {
    T* p = getPtr(v);
    return p ? Option<T&>(*p) : Option<T&>();
  }

  Option<const T&> find(VarSpec v) const
  {
    const T* p = getPtr(v);
    return p ? Option<const T&>(*p) : Option<const T&>();
  }

  void insertFresh(VarSpec v, T val)
  {
    unsigned slot;
    if (__builtin_expect(fastSlot(v, slot), 1)) {
      ASS_EQ(_fastOcc & (uint64_t(1) << slot), 0u);
      std::construct_at(&_fastSlots[slot].val, std::move(val));
      _fastOcc |= (uint64_t(1) << slot);
      return;
    }
    ALWAYS(_overflow.insert(v, std::move(val)));
    _overflowUsed = true;
  }

  bool findOrInsert(VarSpec v, T& out, T initial)
  {
    unsigned slot;
    if (__builtin_expect(fastSlot(v, slot), 1)) {
      uint64_t bit = uint64_t(1) << slot;
      if (_fastOcc & bit) {
        out = _fastSlots[slot].val;
        return false;
      }
      std::construct_at(&_fastSlots[slot].val, std::move(initial));
      _fastOcc |= bit;
      out = _fastSlots[slot].val;
      return true;
    }
    bool inserted = _overflow.findOrInsert(v, out, std::move(initial));
    if (inserted) {
      _overflowUsed = true;
    }
    return inserted;
  }

  bool remove(VarSpec v)
  {
    unsigned slot;
    if (__builtin_expect(fastSlot(v, slot), 1)) {
      uint64_t bit = uint64_t(1) << slot;
      if (!(_fastOcc & bit)) {
        return false;
      }
      std::destroy_at(&_fastSlots[slot].val);
      _fastOcc &= ~bit;
      return true;
    }
    bool erased = _overflow.erase(v);
    if (erased && _overflow.isEmpty()) {
      _overflowUsed = false;
    }
    return erased;
  }

  void reset()
  {
    destroyFastSlots();
    if (_overflowUsed) {
      _overflow.reset();
      _overflowUsed = false;
    }
  }

  unsigned size() const { return static_cast<unsigned>(std::popcount(_fastOcc)) + _overflow.size(); }
  bool isEmpty() const { return _fastOcc == 0 && _overflow.isEmpty(); }
  bool keepRecycled() const { return _overflow.keepRecycled(); }

  void loadFromMap(const DirectVarMap& other)
  {
    if (this == &other) {
      return;
    }
    reset();
    uint64_t m = other._fastOcc;
    while (m) {
      unsigned i = static_cast<unsigned>(std::countr_zero(m));
      m &= m - 1;
      std::construct_at(&_fastSlots[i].val, other._fastSlots[i].val);
      _fastOcc |= (uint64_t(1) << i);
    }
    if (other._overflowUsed) {
      _overflow.loadFromMap(other._overflow);
      _overflowUsed = !_overflow.isEmpty();
    }
  }

  friend std::ostream& operator<<(std::ostream& out, DirectVarMap const& self)
  {
    out << "{";
    bool first = true;
    uint64_t m = self._fastOcc;
    while (m) {
      unsigned i = static_cast<unsigned>(std::countr_zero(m));
      m &= m - 1;
      if (!first) {
        out << ", ";
      }
      VarSpec vs(TermList::var(i & (FAST_VARS - 1)), static_cast<int>(i >> 4));
      out << vs << " -> " << self._fastSlots[i].val;
      first = false;
    }
    if (self._overflowUsed && !self._overflow.isEmpty()) {
      auto it = self._overflow.iter();
      while (it.hasNext()) {
        if (!first) {
          out << ", ";
        }
        out << it.next();
        first = false;
      }
    }
    return out << "}";
  }
};

class AbstractingUnifier;
class UnificationConstraint;

class RobSubstitution
:public Backtrackable
{
  friend class AbstractingUnifier;
  friend class UnificationConstraint;

  DirectVarMap<TermSpec> _bindings;
  mutable DirectVarMap<unsigned> _outputVarBindings;
  mutable bool _startedBindingOutputVars;
  mutable unsigned _nextUnboundAvailable;
  mutable unsigned _nextGlueAvailable;
  Map<TermSpec, unsigned, TermSpecHash> _gluedTerms;
  mutable SharedTermMemo<TermList> _applyMemo;

public:
  USE_ALLOCATOR(RobSubstitution);
  
  RobSubstitution() 
    : _startedBindingOutputVars(false)
    , _nextUnboundAvailable(0) 
    , _nextGlueAvailable(0) 
    , _gluedTerms() 
  {}

  SubstIterator matches(const Literal* base, int baseIndex,
	  const Literal* instance, int instanceIndex, bool complementary);
  SubstIterator unifiers(const Literal* l1, int l1Index, const Literal* l2, int l2Index, bool complementary);

  bool unify(TermList t1,int index1, TermList t2, int index2);
  bool match(TermList base,int baseIndex, TermList instance, int instanceIndex);

  bool unifyArgs(const Term* t1,int index1, const Term* t2, int index2);
  bool matchArgs(const Term* base,int baseIndex, const Term* instance, int instanceIndex);

  void denormalize(const Renaming& normalizer, int normalIndex, int denormalizedIndex);
  bool isUnbound(VarSpec v) const;

  /** introduces a new "glue" variable, and binds it to forTerm. 
   * Glue variables live in their own namespace that is only used within this rob substitution. They are used only to represent subterms of other terms in the substitution.
   * This is useful in cases where we want to create terms that contain two subterms of different variable banks in e.g. Unification with Abstraction:
   *
   * Say we want to unify
   * x + f(y)    <- var bank 0
   * and   
   * f(y)        <- var bank 1
   *
   * Then an mgu is x -> -f(y/0) + f(y/1)
   * This cannot be directly represented in vampire as our TermSpec can only hold 1 variable bank per term, and not multiple per subterm. So what we want to do instead 
   * is introduce two new "glue" variables variables G0, G1
   *
   * G0 -> -f(y)/0
   * G1 ->  f(y)/1
   *
   * and return as mgu
   * {x -> G0 + G1, G0 -> -f(y)/0, G1 -> f(y)/1}
   */
  VarSpec introGlueVar(TermSpec forTerm);
  unsigned nextGlueVar() const { return _nextGlueAvailable; }

  /* TODO */
  TermSpec createTerm(unsigned functor)
  { return TermSpec(TermList(Term::create(functor, 0, nullptr)), /* index */ 0); }


  /* TODO */
  template<class Iter>
  TermSpec createTermFromIter(unsigned functor, Iter iter)
  {
    TermSpec out;
    if (!iter.hasNext()) {
      return TermSpec(TermList(Term::create(functor, 0, nullptr)), /* index */ 0);
    }
    Recycled<Stack<TermList>> args;
    Option<int> index;
    while (iter.hasNext()) {
      auto arg = iter.next();
      if (// ground term
          (!arg.term.isVar() && arg.term.term()->shared() && arg.term.ground())
          ) {
        args->push(arg.term);

      } else if (index.isNone()) {
        args->push(arg.term);
        index = some(arg.index);

      } else if (*index == GLUE_INDEX) {
        args->push(arg.index == GLUE_INDEX 
                    ? arg.term 
                    : introGlueVar(arg).varAsTermlist());
      } else {
        if (arg.index == *index) {
          args->push(arg.term);
        } else {
          // two different indices present
          for (auto i : range(0, args->size())) {
            (*args)[i] = introGlueVar(TermSpec((*args)[i], *index)).varAsTermlist();
          }
          index = some(GLUE_INDEX);
          args->push(introGlueVar(arg).varAsTermlist());
        }
      }
    }
    return TermSpec(TermList(Term::create(functor, args->size(), args->begin())), index.unwrapOr(0));
  }

  /* creates a new TermSpec with the given arguments `args` which all need to be of type `TermSpec`. If any of the arguments have different variable banks "glue" variable are introduced. See the function `introGlueVar` for that. */
  template<class... Args>
  TermSpec createTerm(unsigned functor, Args... args)
  {
    return createTermFromIter(functor, iterItems(args...));
  }

  void reset()
  {
    _bindings.reset();
    _outputVarBindings.reset();
    _startedBindingOutputVars = false;
    _nextUnboundAvailable=0;
    _nextGlueAvailable=0;
    if (!_gluedTerms.isEmpty()) {
      _gluedTerms.reset();
    }
    if (!_applyMemo.isEmpty()) {
      _applyMemo.reset();
    }
  }
  bool keepRecycled() const { return _bindings.keepRecycled() || _outputVarBindings.keepRecycled(); }
  void copy(const RobSubstitution& other) {
    reset();
    _bindings.loadFromMap(other._bindings);
    _outputVarBindings.loadFromMap(other._outputVarBindings);
    _startedBindingOutputVars = other._startedBindingOutputVars;
    _nextUnboundAvailable = other._nextUnboundAvailable;
    _nextGlueAvailable = other._nextGlueAvailable;
    if (!other._gluedTerms.isEmpty()) {
      _gluedTerms.loadFromMap(other._gluedTerms);
    }
    // we are probably ok without _applyMemo
  }

  /**
   * Bind special variable to a specified term
   *
   * Calls to this method must happen before calls to any
   * other methods. Also no special variables can occur in
   * binding term, as no occur-check is performed.
   */
  void bindSpecialVar(unsigned var, unsigned internalBank, TermList t, int index)
  {
    VarSpec vs(TermList::var(var, /* special */ true), internalBank);
    ASS(!_bindings.find(vs));
    bind(vs, TermSpec(t,index));
  }

  TermList::Top getSpecialVarTop(unsigned specialVar, unsigned index) const;
  TermList apply(TermList t, int index) const;
  TermList applyGlue(TermList t, int index);
  const Literal* apply(const Literal* lit, int index) const;
  TypedTermList apply(TypedTermList t, int index) const { return TypedTermList(apply(TermList(t), index), apply(t.sort(), index)); }
  LiteralStack apply(LiteralStack cl, int index) const;
  size_t getApplicationResultWeight(TermList t, int index) const;
  size_t getApplicationResultWeight(const Literal* lit, int index) const;

  bool isEmpty() const { return _bindings.isEmpty() && _outputVarBindings.isEmpty(); }

  friend std::ostream& operator<<(std::ostream& out, RobSubstitution const& self);
  std::ostream& output(std::ostream& out, bool deref) const;

  friend std::ostream& operator<<(std::ostream& out, VarSpec const& self)
  {
    if(self.index == GLUE_INDEX) {
      return out << "G" << (self.special() ? "S" : "") << self.var();

    } else if(self.index == UNBOUND_INDEX) {
      return out << "U" << (self.special() ? "S" : "") << self.var();

    } else {
      return out << (self.special() ? "S" : "X") << self.var() << "/" << self.index;
    }
  }


  RobSubstitution(RobSubstitution&& obj) = default;
  RobSubstitution& operator=(RobSubstitution&& obj) = default;

  inline TermSpec const& derefBound(TermSpec const& v) const
  {
    TermSpec const* t = &v;
    for (;;) {
      if (t->isTerm()) {
        return *t;
      }
      TermSpec* binding = _bindings.getPtr(t->varSpec());
      if (!binding) {
        return *t;
      }
      t = binding;
    }
  }

  inline unsigned findOrIntroduceOutputVariable(VarSpec v) const
  {
    unsigned slot;
    if (_startedBindingOutputVars && DirectVarMap<unsigned>::fastSlot(v, slot)) {
      if (unsigned* existing = _outputVarBindings.getFastPtr(slot)) {
        return *existing;
      }
    }
    return findOrIntroduceOutputVariableSlow(v);
  }
private:
  unsigned findOrIntroduceOutputVariableSlow(VarSpec v) const;
  TermList apply(TermSpec);
  RobSubstitution(const RobSubstitution& obj) = delete;
  RobSubstitution& operator=(const RobSubstitution& obj) = delete;

  template<class T>
  void bind(DirectVarMap<T>& map, const VarSpec& v, T b);
  void bind(const VarSpec& v, TermSpec b);
  void bindVar(const VarSpec& var, const VarSpec& to);
  bool match(TermSpec base, TermSpec instance);
  bool unify(TermSpec t1, TermSpec t2);
  bool occurs(VarSpec const& vs, TermSpec const& ts);

  friend std::ostream& operator<<(std::ostream& out, RobSubstitution const& self)
  { return out << "(" << self._bindings << ", " << self._outputVarBindings << ")"; }

  template<class Fn>
  SubstIterator getAssocIterator(RobSubstitution* subst,
    const Literal* l1, int l1Index, const Literal* l2, int l2Index, bool complementary);

  template<class Fn>
  struct AssocContext;
  template<class Fn>
  class AssocIterator;

  struct MatchingFn;
  struct UnificationFn;

};

inline AutoDerefTermSpec::AutoDerefTermSpec(TermSpec const& t, RobSubstitution const* s) : term(s->derefBound(t)) {}

};

namespace Lib {
  template<>
  struct BottomUpChildIter<Kernel::AutoDerefTermSpec>
  {
    using Item = Kernel::AutoDerefTermSpec;
    Item _self;
    unsigned _arg;

    BottomUpChildIter(Item const& self, Kernel::AutoDerefTermSpec::Context c) : _self(Item(self)), _arg(0) {}
 
    Item const& self() { return _self; }

    Item next(Kernel::AutoDerefTermSpec::Context c)
    { return Kernel::AutoDerefTermSpec(_self.term.anyArg(_arg++), c.subs); }

    bool hasNext(Kernel::AutoDerefTermSpec::Context c)
    { return _self.term.isTerm() && _arg < _self.term.nAllArgs(); }

    unsigned nChildren(Kernel::AutoDerefTermSpec::Context c)
    { return _self.term.isTerm() ? _self.term.nAllArgs() : 0; }
  };

} // namespace Lib

#endif /*__RobSubstitution__*/
