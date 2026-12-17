/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#ifndef __Set__
#define __Set__

#include "Map.hpp"
#include "Metaiterators.hpp"

namespace Lib {

template<typename Val, class Hash, class Equal>
class Set
{
  using Storage = Map<Val, EmptyStruct, Hash, Equal>;
  Storage _map;

public:
  USE_ALLOCATOR(Set);

  void reset() { _map.reset(); }
  bool keepRecycled() const { return _map.keepRecycled(); }
  unsigned size() const { return _map.size(); }
  bool isEmpty() const { return _map.isEmpty(); }
  Val getOneKey() const { return _map.getOneKey(); }

  bool contains(const Val& val) const { return _map.findKey(val) != nullptr; }
  bool find(const Val& val) const { return contains(val); }

  template<class Key>
  bool find(const Key& key, Val& out) const
  {
    if (auto stored = _map.findKey(key)) {
      out = *stored;
      return true;
    }
    return false;
  }

  bool insert(Val val) { return _map.insert(std::move(val), {}); }
  bool remove(const Val& val) { return _map.erase(val); }

  const Val& findOrInsert(Val val)
  {
    auto code = Storage::hashCode(val);
    return rawFindOrInsert([&]() -> Val&& { return std::move(val); }, code,
        [&](const Val& stored) { return Equal{}(stored, val); });
  }

  // Term sharing can probe with the arguments of a term before allocating it.
  template<class Create, class Matches>
  const Val& rawFindOrInsert(Create create, unsigned code, Matches matches, bool& inserted)
  { return _map.rawFindOrInsert(std::move(create), code, std::move(matches), inserted); }

  template<class Create, class Matches>
  const Val& rawFindOrInsert(Create create, unsigned code, Matches matches)
  {
    bool inserted;
    return rawFindOrInsert(std::move(create), code, std::move(matches), inserted);
  }

  template<class It>
  void loadFromIterator(It it)
  {
    while (it.hasNext()) {
      insert(it.next());
    }
  }

  template<class It>
  void removeIteratorElements(It it)
  {
    while (it.hasNext()) {
      ALWAYS(remove(it.next()));
    }
  }

  class Iterator {
    typename Storage::ConstIterator _it;
  public:
    using ElementType = Val;
    Iterator() = default;
    explicit Iterator(const Set& set) : _it(set._map) {}
    bool hasNext() { return _it.hasNext(); }
    Val next() { return _it.nextKey(); }
  };

  VirtualIterator<Val> iterator() const { return _map.domain(); }
  auto iter() const { return iterTraits(Iterator(*this)); }

  friend std::ostream& operator<<(std::ostream& out, const Set& set)
  {
    out << "{";
    Iterator it(set);
    while (it.hasNext()) {
      out << it.next();
      if (it.hasNext()) {
        out << ", ";
      }
    }
    return out << "}";
  }
};

} // namespace Lib

#endif // __Set__
