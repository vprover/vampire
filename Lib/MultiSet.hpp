/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#ifndef __MultiSet__
#define __MultiSet__

#include "Map.hpp"

namespace Lib {

template<class Val, class Hash = std::hash<Val>, class Equal = std::equal_to<Val>>
class MultiSet
{
  using Counts = Map<Val, unsigned, Hash, Equal>;
  Counts _counts;
  unsigned _size = 0;

public:
  MultiSet() = default;
  MultiSet(const MultiSet&) = default;
  // Moving the map empties it. Reset the source's total to match.
  MultiSet(MultiSet&& other) noexcept
    : _counts(std::move(other._counts)), _size(std::exchange(other._size, 0)) {}

  MultiSet& operator=(const MultiSet&) = default;
  MultiSet& operator=(MultiSet&& other) noexcept
  {
    _counts = std::move(other._counts);
    _size = std::exchange(other._size, 0);
    return *this;
  }

  unsigned size() const { return _size; }
  bool isEmpty() const { return !_size; }
  bool find(const Val& val) const { return _counts.find(val); }
  unsigned multiplicity(const Val& val) const { return _counts.get(val, 0); }
  Val getOneValue() const { return _counts.getOneKey(); }

  void reset()
  {
    _counts.reset();
    _size = 0;
  }

  unsigned insert(Val val, unsigned count = 1)
  {
    if (!count) {
      return multiplicity(val);
    }
    if (count > std::numeric_limits<unsigned>::max() - _size) {
      throw Exception("MultiSet size exceeded");
    }
    auto& n = _counts.getOrInit(std::move(val));
    _size += count;
    return n += count;
  }

  /** Remove one occurrence and return the previous multiplicity. */
  unsigned getMultiplicityAndRemove(const Val& val)
  {
    auto n = _counts.getPtr(val);
    if (!n) {
      return 0;
    }
    unsigned old = *n;
    if (old == 1) {
      // Leave the count intact if hashing or comparison throws during erase.
      ALWAYS(_counts.erase(val));
    } else {
      --*n;
    }
    --_size;
    return old;
  }

  bool remove(const Val& val) { return getMultiplicityAndRemove(val) != 0; }

  template<class It>
  void loadFromIterator(It it)
  {
    while (it.hasNext()) {
      insert(it.next());
    }
  }

  class SetIterator {
    typename Counts::ConstIterator _it;
  public:
    explicit SetIterator(const MultiSet& set) : _it(set._counts) {}
    bool hasNext() { return _it.hasNext(); }
    Val next() { return _it.nextKey(); }
    Val next(unsigned& count)
    {
      const auto& entry = _it.next();
      count = entry.value();
      return entry.key();
    }
  };

  class Iterator {
    typename Counts::ConstIterator _it;
    const Val* _value = nullptr;
    unsigned _left = 0;
  public:
    explicit Iterator(const MultiSet& set) : _it(set._counts) {}
    bool hasNext() { return _left || _it.hasNext(); }
    Val next()
    {
      if (!_left) {
        const auto& entry = _it.next();
        _left = entry.value();
        _value = &entry.key();
      }
      --_left;
      return *_value;
    }
  };
};

} // namespace Lib

#endif // __MultiSet__
