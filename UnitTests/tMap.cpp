/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#include "Lib/Exception.hpp"
#include <memory>
#include <type_traits>
#include <utility>

#include "Lib/BiMap.hpp"
#include "Lib/Hash.hpp"
#include "Lib/Map.hpp"
#include "Lib/Perfect.hpp"
#include "Kernel/BottomUpEvaluation.hpp"
#include "Test/UnitTesting.hpp"

using namespace Lib;

namespace {

// Force collisions, including Map's handling of a zero hash.
struct HashOnly {
  template<class T>
  static unsigned hash(const T&) { return 0; }
};

struct HashWithEquality : HashOnly {
  static bool equals(unsigned, unsigned) = delete;
};

// No operator==: every comparison must use the explicit predicate.
struct Key {
  unsigned value;
};

struct ModuloEqual {
  bool operator()(Key lhs, Key rhs) const { return lhs.value % 100 == rhs.value % 100; }
};

struct DerefEqual {
  bool operator()(const int* lhs, const int* rhs) const { return *lhs == *rhs; }
};

struct LongModuloEqual {
  bool operator()(long lhs, long rhs) const { return lhs % 100 == rhs % 100; }
};

}

TEST_FUN(defaultEqualityWithHashOnly)
{
  Map<unsigned, unsigned, HashOnly> map;
  for (unsigned i = 0; i < 100; ++i) {
    ASS_EQ(map.findOrInsert(i, i + 1), i + 1);
  }
  ASS_EQ(map.size(), 100);
  for (unsigned i = 0; i < 100; ++i) {
    ASS_EQ(map.findOrInsert(i, 999), i + 1);
    ASS_EQ(map.get(i), i + 1);
  }
  ASS(!map.find(100));
}

TEST_FUN(defaultEqualityIgnoresHashEquality)
{
  Map<unsigned, unsigned, HashWithEquality> map;
  map.insert(1, 10);
  map.insert(2, 20);
  ASS_EQ(map.size(), 2);
  ASS_EQ(map.get(1), 10);
  ASS_EQ(map.get(2), 20);
}

TEST_FUN(customEqualityAcrossMapOperations)
{
  Map<Key, unsigned, HashOnly, ModuloEqual> map;
  // Grow through several capacities, then look up different but equal keys.
  for (unsigned i = 0; i < 80; ++i) {
    map.insert(Key{i}, i);
  }
  const auto& constMap = map;
  for (unsigned i = 0; i < 80; ++i) {
    Key key{i + 100};
    ASS_EQ(map.findOrInsert(key, 999), i);
    ASS_EQ(map.get(key), i);
    ASS_EQ(map.tryGet(key).unwrap(), i);
    ASS_EQ(*map.getPtr(key), i);
    ASS_EQ(*constMap.getPtr(key), i);
    unsigned found = 999;
    ASS(map.find(key));
    ALWAYS(map.find(key, found));
    ASS_EQ(found, i);
  }
  ASS_EQ(map.size(), 80);
  ASS(!map.find(Key{199}));
  ASS(!map.tryGet(Key{199}).isSome());
  ASS(map.getPtr(Key{199}) == nullptr);
  ASS(constMap.getPtr(Key{199}) == nullptr);

  ALWAYS(map.replaceOrInsert(Key{101}, 201));
  ASS_EQ(map.get(Key{1}), 201);
  NEVER(map.replaceOrInsert(Key{180}, 280));
  ASS_EQ(map.get(Key{80}), 280);
  map.replace(Key{102}, 202);
  ASS_EQ(map.get(Key{2}), 202);

  unsigned initialized = 0;
  auto init = [&]() { ++initialized; return 300u; };
  auto update = [](unsigned value) { return value + 1; };
  ASS_EQ(map.getOrInit(Key{103}, init), 3);
  ASS_EQ(map.updateOrInit(Key{104}, update, init), 5);
  ASS_EQ(initialized, 0);
  ASS_EQ(map.getOrInit(Key{181}, init), 300);
  ASS_EQ(map.updateOrInit(Key{182}, update, init), 300);
  ASS_EQ(initialized, 2);

  unsigned* value = nullptr;
  NEVER(map.getValuePtr(Key{105}, value, 999));
  ASS_EQ(*value, 5);
  ALWAYS(map.getValuePtr(Key{183}, value, 383));
  ASS_EQ(*value, 383);
  ASS_EQ(map.get(Key{83}), 383);

  decltype(map) copy(map);
  ASS_EQ(copy.get(Key{201}), 201);
  decltype(map) moved(std::move(copy));
  ASS_EQ(moved.get(Key{201}), 201);
  map.reset();
  ASS(!map.find(Key{101}));
  map.insert(Key{1}, 42);
  ASS_EQ(map.get(Key{101}), 42);
}

TEST_FUN(bimapCustomEqualityInBothDirections)
{
  BiMap<const int*, long, HashOnly, HashOnly, DerefEqual, LongModuloEqual> map;
  int a = 1, equalA = 1, b = 2;
  map.insert(&a, 7L);
  ASS(map.find(&equalA));
  ASS(map.find(107L));
  ASS_EQ(map.get(&equalA), 7L);
  ASS(map.get(107L) == &a);
  ASS(map.tryGet(&equalA).isSome());
  ASS(map.tryGet(107L).isSome());
  unsigned initialized = 0;
  auto init = [&]() { ++initialized; return 8L; };
  ASS_EQ(map.getOrInit(&equalA, init), 7L);
  ASS_EQ(initialized, 0);
  ASS_EQ(map.getOrInit(&b, init), 8L);
  ASS_EQ(initialized, 1);
  ASS(map.get(108L) == &b);
  ASS_EQ(map.size(), 2);
}

TEST_FUN(memoAndUniqueForwardEquality)
{
  Memo::Hashed<Key, unsigned, HashOnly, ModuloEqual> memo;
  unsigned initialized = 0;
  auto init = [&]() { return ++initialized; };
  ASS_EQ(memo.getOrInit(Key{1}, init), 1);
  ASS_EQ(memo.getOrInit(Key{101}, init), 1);
  ASS_EQ(memo.get(Key{201}).unwrap(), 1);
  ASS(!memo.get(Key{2}).isSome());
  ASS_EQ(initialized, 1);

  Stack<Key> keys;
  keys.pushMany(Key{1}, Key{101}, Key{2});
  auto unique = iterTraits(keys.iterFifo()).unique<HashOnly, ModuloEqual>();
  ASS(unique.hasNext());
  ASS_EQ(unique.next().value, 1);
  ASS(unique.hasNext());
  ASS_EQ(unique.next().value, 2);
  ASS(!unique.hasNext());
}

TEST_FUN(perfectKeepsHandlesAcrossGrowth)
{
  using Handle = Perfect<std::string>;
  static_assert(std::is_trivially_copyable_v<Handle>);
  Handle first("first");
  const auto* address = &*first;
  const auto id = PerfectIdComparison::hash(first);
  for (unsigned i = 0; i < 256; ++i) {
    Handle value(std::to_string(i));
    ASS_EQ(*value, std::to_string(i));
  }
  Handle again("first");
  ASS_EQ(PerfectIdComparison::hash(again), id);
  ASS(&*again == address);
  ASS_EQ(*first, "first");
}

TEST_FUN(perfectSharesEqualValues)
{
  Perfect<std::string> first(std::string("map-equality"));
  Perfect<std::string> equal(std::string("map-equality"));
  Perfect<std::string> different(std::string("other-map-value"));
  ASS(&*first == &*equal);
  ASS(first == equal);
  ASS(first != different);
}

TEST_FUN(mapContract)
{
  using M = Map<Key, unsigned, HashOnly, ModuloEqual>;
  M map;
  ALWAYS(map.insert(Key{1}, 0));
  NEVER(map.insert(Key{101}, 17));
  ALWAYS(map.insert(Key{2}, 12));
  ASS_EQ(map.get(Key{101}), 0);
  ALWAYS(map.remove(Key{101}));
  NEVER(map.insert(Key{102}, 99));
  ASS_EQ(map.get(Key{2}), 12);
  ALWAYS(map.insert(Key{201}, 3));
  ASS_EQ(map.size(), 2);
  M copy(map);
  map.reset();
  ASS(map.isEmpty());
  ASS_EQ(copy.get(Key{1}), 3);
}

namespace {
struct LastSlot {
  unsigned operator()(unsigned) const { return ~0u; }
};
}

TEST_FUN(wrappedClusterSurvivesEraseAndReuse)
{
  using M = Map<unsigned, unsigned, LastSlot>;
  M map;
  for (unsigned round = 0; round < 128; ++round) {
    for (unsigned i = 0; i < 32; ++i) {
      ALWAYS(map.insert(i, i + round));
    }
    M::DelIterator it(map);
    while (it.hasNext()) {
      if (it.nextKey() % 2 == 0) {
        it.del();
      }
    }
    ASS_EQ(map.size(), 16u);
    for (unsigned i = 0; i < 32; ++i) {
      ASS_EQ(map.insert(i, 0), i % 2 == 0);
      ASS_EQ(map.get(i), i % 2 == 0 ? 0u : i + round);
    }
    map.reset();
    ASS(!map.find(0));
  }
}

TEST_FUN(lookupPastTombstonesAndCompaction)
{
  using M = Map<unsigned, unsigned, IdentityHash>;
  static_assert(std::is_trivially_destructible_v<M::Entry>);
  M map;
  map.reset();
  for (unsigned key : {7u, 15u, 1u, 2u, 3u, 4u}) {
    ALWAYS(map.insert(key, key));
  }
  for (unsigned key : {7u, 1u, 2u, 3u}) {
    ALWAYS(map.erase(key));
  }
  ASS_EQ(map.get(15), 15u);
  ASS(!map.find(23));
  NEVER(map.insert(15, 0));
  // An unused bucket triggers compaction with two live entries and four tombstones.
  ALWAYS(map.insert(5, 5));
  ASS_EQ(map.size(), 3u);
  ASS_EQ(map.get(15), 15u);
  ASS_EQ(map.get(4), 4u);
  ASS_EQ(map.get(5), 5u);
  ASS(!map.find(7));
}

TEST_FUN(ownedValuesAndMoveAssignment)
{
  Map<int, std::unique_ptr<int>> map;
  for (int i = 0; i < 64; ++i) {
    ALWAYS(map.insert(i, std::make_unique<int>(i)));
  }
  auto removed = map.remove(9);
  ASS(removed);
  ASS_EQ(*removed->second, 9);
  ASS(!map.find(9));
  auto moved = std::move(map);
  ALWAYS(map.insert(1, std::make_unique<int>(7)));
  map = std::move(moved);
  ASS_EQ(*map.get(1), 1);
  ASS_EQ(map.size(), 63u);
  map.clear();
  ASS(!map.find(1));
  ASS_EQ(*removed->second, 9);
  ALWAYS(map.insert(4, std::make_unique<int>(5)));
  ASS_EQ(*map.get(4), 5);
}

TEST_FUN(releaseOnResetEraseAndAssignment)
{
  auto value = std::make_shared<int>(7);
  Map<int, std::shared_ptr<int>> map;
  map.insert(1, value);
  ASS_EQ(value.use_count(), 2);
  map.reset();
  ASS_EQ(value.use_count(), 1);
  map.insert(2, value);
  ALWAYS(map.erase(2));
  ASS_EQ(value.use_count(), 1);
  map.insert(3, value);
  map = {};
  ASS_EQ(value.use_count(), 1);
}

TEST_FUN(defaultHashAndConstLookup)
{
  Map<std::string, unsigned> map;
  static_assert(std::is_same_v<decltype(std::as_const(map).get("x")), const unsigned&>);
  static_assert(std::is_same_v<decltype(map.find("x")), Option<unsigned&>>);
  ALWAYS(map.insert("x", 0));
  NEVER(map.insert("x", 1));
  ASS_EQ(map.findOrInsert("x", 2), 0u);
  auto& value = map.get("x");
  value = 5;
  ASS_EQ(std::as_const(map).get("x"), 5u);
  ASS_EQ(map.get("missing", 42), 42u);
}

TEST_FUN(initialValueSurvivesGrowth)
{
  Map<unsigned, std::string> map;
  const std::string value(128, 'x');
  for (unsigned i = 0; i < 6; ++i) {
    ALWAYS(map.insert(i, value));
  }
  std::string out;
  ALWAYS(map.findOrInsert(6, out, map.get(0)));
  ASS_EQ(out, value);
  ASS_EQ(map.get(6), value);
}

TEST_FUN(callbacksCanInsertIntoTheSameMap)
{
  Map<unsigned, unsigned, HashOnly> map;
  auto init = [&] {
    map.insert(1, 11);
    return 22u;
  };
  ASS_EQ(map.getOrInit(2, init), 22u);
  ASS_EQ(map.get(1), 11u);
  ASS_EQ(map.getOrInit(3, [&] {
    map.insert(3, 33);
    return 44u;
  }), 33u);
  auto update = [&](unsigned&& previous) {
    for (unsigned i = 4; i < 64; ++i) {
      map.insert(i, i);
    }
    return previous + 1;
  };
  ASS_EQ(map.updateOrInit(1, update, init), 12u);
  ASS_EQ(map.get(1), 12u);
  ASS_EQ(map.size(), 63u);
}

TEST_FUN(failedExtractionPreservesKey)
{
  struct Value {
    bool fail = false;
    Value() = default;
    Value(Value&& other) noexcept(false) : Value(other) {}
    Value(const Value& other) {
      if (other.fail) {
        throw Exception("copy failed");
      }
    }
  };
  Map<std::string, Value> map;
  const std::string key(128, 'k');
  map.getOrInit(key).fail = true;
  try {
    map.remove(key);
    ASSERTION_VIOLATION;
  } catch (const Exception&) {
    ASS_EQ(map.size(), 1u);
    ASS(map.get(key).fail);
  }
}
