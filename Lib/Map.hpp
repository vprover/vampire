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
 * @file Map.hpp
 * Open addressing with linear probing. Equal keys must have equal hashes.
 * Insertion can rehash and invalidate all references and iterators. Erasing
 * an entry only invalidates that entry. Reset destroys all owned objects.
 */

#ifndef __Map__
#define __Map__

#include <cstdint>
#include <limits>
#include <memory>
#include <type_traits>
#include <utility>

#include "Forwards.hpp"
#include "Exception.hpp"
#include "Hash.hpp"
#include "Option.hpp"
#include "VirtualIterator.hpp"

namespace Lib {

template<typename Key, typename Val, class Hash, class Equal>
class Map
{
  struct Data {
    Key key;
    [[no_unique_address]] Val value;
  };

public:
  using HashFn = Hash;
  using Item = std::pair<Key const&, Val const&>;

  class Entry {
    friend class Map;

    // Live generations are odd. The following even number marks an erased
    // slot in the same probe chain. Other generations end the search.
    unsigned _generation = 0;
    unsigned _code;
    union { Data _data; };

    void destroy()
    {
      _data.~Data();
      ++_generation;
    }

  public:
    Entry() {}
    Entry(const Entry&) = delete;
    // A trivial destructor lets delete[] skip the array length and the loop.
    ~Entry() requires std::is_trivially_destructible_v<Data> = default;
    ~Entry() {
      if (_generation & 1) {
        _data.~Data();
      }
    }

    const Key& key() const { return _data.key; }
    Val& value() { return _data.value; }
    const Val& value() const { return _data.value; }

    friend std::ostream& operator<<(std::ostream& out, const Entry& entry)
    { return out << entry.key() << " -> " << entry.value(); }
  };

private:
  std::unique_ptr<Entry[]> _entries;
  unsigned _capacity = 0;
  unsigned _size = 0;
  unsigned _used = 0;
  unsigned _generation = 1;

public:
  // Vampire hashers provide a static hash(). std::hash and other function objects use operator().
  template<class K>
  static unsigned hashCode(const K& key)
  {
    if constexpr (requires { Hash::hash(key); }) {
      return Hash::hash(key);
    } else {
      return Hash{}(key);
    }
  }

private:
  // Only insertion needs to remember the first tombstone. Both searches
  // must look past it for a matching key.
  template<bool Insert, class Matches>
  Entry* probe(unsigned code, Matches matches) const
  {
    // Capacities are powers of two, so masking also wraps the probe index.
    unsigned mask = _capacity - 1;
    Entry* vacant = nullptr;
    for (unsigned i = code & mask; ; i = (i + 1) & mask) {
      auto& entry = _entries[i];
      if (entry._generation == _generation) {
        if (entry._code == code && matches(entry.key())) {
          return &entry;
        }
      } else if (entry._generation != _generation + 1) {
        if constexpr (Insert) {
          return vacant ? vacant : &entry;
        }
        return nullptr;
      } else if (Insert && !vacant) {
        vacant = &entry;
      }
    }
  }

  template<class K>
  Entry* findEntry(const K& key) const
  {
    if (!_size) {
      return nullptr;
    }
    return probe<false>(hashCode(key), [&](const Key& k) { return Equal{}(k, key); });
  }

  // During rehash all keys are distinct and the new table has no tombstones.
  Entry* emptySlot(unsigned code)
  {
    unsigned mask = _capacity - 1;
    unsigned i = code & mask;
    while (_entries[i]._generation == _generation) {
      i = (i + 1) & mask;
    }
    return &_entries[i];
  }

  void rehash(unsigned capacity)
  {
    ASS_G(capacity, _size);
    // Doubling the largest power of two wraps to zero even in release builds.
    if (!capacity) {
      throw Exception("Map capacity exceeded");
    }
    // A throwing move of a move-only value may leave moved-from values,
    // but every key must still match its cached hash.
    static_assert(std::is_nothrow_move_constructible_v<Data> ||
                  std::is_copy_constructible_v<Data> ||
                  std::is_trivially_move_constructible_v<Key>);
    Map fresh;
    fresh._capacity = capacity;
    fresh._entries.reset(new Entry[capacity]);
    for (unsigned i = 0; i < _capacity; ++i) {
      auto& old = _entries[i];
      if (old._generation == _generation) {
        auto slot = fresh.emptySlot(old._code);
        std::construct_at(&slot->_data, std::move_if_noexcept(old._data));
        slot->_code = old._code;
        slot->_generation = fresh._generation;
      }
    }
    fresh._used = fresh._size = _size;
    swap(*this, fresh);
  }

  // Keep a quarter of the table empty. Compact in place of growing when
  // deletions account for most of the pressure on the table.
  template<class Matches, class CreateKey, class CreateVal>
  std::pair<Entry*, bool> ensure(unsigned code, Matches matches, CreateKey key, CreateVal val)
  {
    Entry* slot;
    if (!_capacity) {
      constexpr unsigned initialCapacity = 8;
      _entries.reset(new Entry[initialCapacity]);
      _capacity = initialCapacity;
      slot = &_entries[code & (_capacity - 1)];
    } else {
      slot = probe<true>(code, matches);
      if (slot->_generation == _generation) {
        return {slot, false};
      }
      if (slot->_generation != _generation + 1 && _used >= _capacity - _capacity / 4) {
        rehash(_size < _capacity / 2 ? _capacity : _capacity * 2);
        slot = emptySlot(code);
      }
    }
    ::new (&slot->_data) Data{key(), Val(val())};
    _used += slot->_generation != _generation + 1;
    slot->_generation = _generation;
    slot->_code = code;
    ++_size;
    return {slot, true};
  }

  template<class Init>
  std::pair<Entry*, bool> ensure(Key& key, Init init)
  {
    return ensure(hashCode(key), [&](const Key& k) { return Equal{}(k, key); },
        [&]() -> Key&& { return std::move(key); }, std::move(init));
  }

  void eraseEntry(Entry& entry)
  {
    ASS_EQ(entry._generation, _generation);
    entry.destroy();
    --_size;
  }

public:
  Map() = default;
  Map(const Map& other) { loadFromMap(other); }
  Map(Map&& other) noexcept { swap(*this, other); }

  friend void swap(Map& a, Map& b) noexcept
  {
    using std::swap;
    swap(a._entries, b._entries);
    swap(a._capacity, b._capacity);
    swap(a._size, b._size);
    swap(a._used, b._used);
    swap(a._generation, b._generation);
  }

  Map& operator=(Map other)
  {
    swap(*this, other);
    return *this;
  }

  unsigned size() const { return _size; }
  bool isEmpty() const { return !_size; }
  bool keepRecycled() const { return _capacity != 0; }

  void clear() { *this = Map(); }

  void reset()
  {
    if constexpr (!std::is_trivially_destructible_v<Data>) {
      for (unsigned i = 0; i < _capacity && _size; ++i) {
        if (_entries[i]._generation == _generation) {
          eraseEntry(_entries[i]);
        }
      }
    }
    // Trivially destructible entries need no per-slot work until wraparound.
    _size = _used = 0;
    _generation += 2;
    if (_generation == std::numeric_limits<unsigned>::max()) {
      for (unsigned i = 0; i < _capacity; ++i) {
        _entries[i]._generation = 0;
      }
      _generation = 1;
    }
  }

  template<class K>
  const Key* findKey(const K& key) const
  {
    auto entry = findEntry(key);
    return entry ? &entry->key() : nullptr;
  }

  Val* getPtr(const Key& key)
  {
    auto entry = findEntry(key);
    return entry ? &entry->value() : nullptr;
  }

  const Val* getPtr(const Key& key) const
  {
    auto entry = findEntry(key);
    return entry ? &entry->value() : nullptr;
  }

  Option<Val&> find(const Key& key)
  {
    auto p = getPtr(key);
    return p ? Option<Val&>(*p) : Option<Val&>();
  }

  Option<const Val&> find(const Key& key) const
  {
    auto p = getPtr(key);
    return p ? Option<const Val&>(*p) : Option<const Val&>();
  }

  Option<const Val&> tryGet(const Key& key) const { return find(key); }

  bool find(const Key& key, Val& out) const
  {
    if (auto p = getPtr(key)) {
      out = *p;
      return true;
    }
    return false;
  }

  Val& get(const Key& key) { auto p = getPtr(key); ASS(p); return *p; }
  const Val& get(const Key& key) const { auto p = getPtr(key); ASS(p); return *p; }

  Val get(const Key& key, Val fallback) const
  {
    auto p = getPtr(key);
    return p ? *p : std::move(fallback);
  }

  /** Return true only if a new entry was created. */
  bool insert(Key key, Val val)
  { return ensure(key, [&]() -> Val&& { return std::move(val); }).second; }

  Val& findOrInsert(Key key, Val val)
  { return ensure(key, [&]() -> Val&& { return std::move(val); }).first->value(); }

  bool findOrInsert(Key key, Val& out, Val initial)
  {
    auto [slot, inserted] = ensure(key, [&]() -> Val&& { return std::move(initial); });
    out = slot->value();
    return inserted;
  }

  /** Only construct a key on a miss. Neither callback may modify this map. */
  template<class Create, class Matches>
  const Key& rawFindOrInsert(Create create, unsigned code, Matches matches, bool& inserted)
  {
    auto [slot, fresh] = ensure(code, matches, create, [] { return Val(); });
    inserted = fresh;
    ASS_EQ(hashCode(slot->key()), code);
    return slot->key();
  }

  template<class Init>
  Val& getOrInit(Key key, Init init)
  {
    if (auto value = getPtr(key)) {
      return *value;
    }
    // The initializer can insert into this map, even at the same key.
    return findOrInsert(std::move(key), init());
  }

  Val& getOrInit(Key key)
  { return ensure(key, [] { return Val(); }).first->value(); }

  template<class Update, class Init>
  Val& updateOrInit(Key key, Update update, Init init)
  {
    auto current = getPtr(key);
    if (!current) {
      return findOrInsert(std::move(key), init());
    }
    // Keep the argument alive if update triggers a rehash.
    Val previous(std::move(*current));
    Val next(update(std::move(previous)));
    auto [slot, inserted] = ensure(key, [&]() -> Val&& { return std::move(next); });
    if (!inserted) {
      slot->value() = std::move(next);
    }
    return slot->value();
  }

  bool getValuePtr(Key key, Val*& out, Val initial)
  {
    auto [slot, inserted] = ensure(key, [&]() -> Val&& { return std::move(initial); });
    out = &slot->value();
    return inserted;
  }

  bool getValuePtr(Key key, Val*& out)
  {
    auto [slot, inserted] = ensure(key, [] { return Val(); });
    out = &slot->value();
    return inserted;
  }

  bool set(Key key, Val val)
  {
    auto [slot, inserted] = ensure(key, [&]() -> Val&& { return std::move(val); });
    if (!inserted) {
      slot->value() = std::move(val);
    }
    return inserted;
  }

  /** Return true if an existing entry was replaced. */
  bool replaceOrInsert(Key key, Val val) { return !set(std::move(key), std::move(val)); }
  void replace(const Key& key, Val val) { get(key) = std::move(val); }

  bool erase(const Key& key)
  {
    if (auto entry = findEntry(key)) {
      eraseEntry(*entry);
      return true;
    }
    return false;
  }

  Option<std::pair<Key, Val>> remove(const Key& key)
  {
    auto entry = findEntry(key);
    if (!entry) {
      return {};
    }
    auto&& data = std::move_if_noexcept(entry->_data);
    std::pair<Key, Val> result(std::forward<decltype(data)>(data).key,
                               std::forward<decltype(data)>(data).value);
    eraseEntry(*entry);
    return some(std::move(result));
  }

  bool pop(const Key& key, Val& out)
  {
    if (auto entry = findEntry(key)) {
      out = std::move(entry->value());
      eraseEntry(*entry);
      return true;
    }
    return false;
  }

  template<bool Const>
  class BasicIterator {
    using Parent = std::conditional_t<Const, const Map, Map>;
    Parent& _map;
    unsigned _next = 0;
  public:
    using ElementType = std::conditional_t<Const, const Entry&, Entry&>;
    explicit BasicIterator(Parent& map) : _map(map) {}

    bool hasNext()
    {
      while (_next < _map._capacity) {
        if (_map._entries[_next]._generation == _map._generation) {
          return true;
        }
        ++_next;
      }
      return false;
    }

    ElementType next()
    {
      ASS(hasNext());
      return _map._entries[_next++];
    }

    Key nextKey() { return next().key(); }
    void next(Key& key, Val& value)
    {
      auto& entry = next();
      key = entry.key();
      value = entry.value();
    }

    auto& nextRef(Key& key)
    {
      auto& entry = next();
      key = entry.key();
      return entry.value();
    }
  };

  using Iterator = BasicIterator<false>;
  using ConstIterator = BasicIterator<true>;

  Iterator iter() { return Iterator(*this); }
  ConstIterator iter() const { return ConstIterator(*this); }

  class DelIterator {
    Map& _map;
    Iterator _it;
    Entry* _current = nullptr;

    Entry& advance() { _current = &_it.next(); return *_current; }
  public:
    explicit DelIterator(Map& map) : _map(map), _it(map) {}
    bool hasNext() { return _it.hasNext(); }
    Key nextKey() { return advance().key(); }
    Val& next() { return advance().value(); }
    void next(Key& key, Val& value)
    {
      auto& entry = advance();
      key = entry.key();
      value = entry.value();
    }

    void del()
    {
      ASS(_current);
      _map.eraseEntry(*_current);
      _current = nullptr;
    }
  };

  Key getOneKey() const
  {
    auto it = iter();
    ALWAYS(it.hasNext());
    return it.nextKey();
  }

  void loadFromMap(const Map& other)
  {
    auto it = other.iter();
    while (it.hasNext()) {
      auto& entry = it.next();
      ALWAYS(insert(entry.key(), entry.value()));
    }
  }

private:
  template<class T, class Project>
  VirtualIterator<T> project(Project fn) const
  {
    struct Projection : IteratorCore<T> {
      ConstIterator it;
      Project fn;
      Projection(const Map& map, Project fn) : it(map), fn(fn) {}
      bool hasNext() override { return it.hasNext(); }
      T next() override { return fn(it.next()); }
    };
    return vi(new Projection(*this, fn));
  }

public:
  VirtualIterator<Key> domain() const
  { return project<Key>([](const Entry& e) { return e.key(); }); }
  VirtualIterator<Val> range() const
  { return project<Val>([](const Entry& e) { return e.value(); }); }
  VirtualIterator<Item> items() const
  { return project<Item>([](const Entry& e) { return Item(e.key(), e.value()); }); }

  friend std::ostream& operator<<(std::ostream& out, const Map& map)
  {
    out << "{";
    auto it = map.iter();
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

#endif // __Map__
