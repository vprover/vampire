/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#include "Lib/MultiSet.hpp"

#include "Test/UnitTesting.hpp"

using namespace std;
using namespace Lib;

using MySet = Lib::MultiSet<int, FnvHash>;

void assertValid(const MySet& set)
{
  unsigned sz=set.size();
  unsigned cnt=0;
  MySet::Iterator it(set);
  while(it.hasNext()) {
    cnt++;
    it.next();
  }
  ASS_EQ(sz,cnt);
}

TEST_FUN(insertAndRemoveOccurrences)
{
  MySet m1;

  //cnt has to be even number
  unsigned cnt=10000;

  for(unsigned i=0;i<cnt;i++) {
    m1.insert(i);
    if(i%1000==0) {
      assertValid(m1);
    }
  }
  ASS_EQ(m1.size(), cnt);
  for(unsigned i=0;i<cnt;i++) {
    ASS(m1.find(i));
  }
  ASS(!m1.find(cnt));
  assertValid(m1);

  for(unsigned i=1;i<cnt;i+=2) {
    m1.remove(i);
    if(i%1000<5) {
      assertValid(m1);
    }
    m1.insert(i-1);
    if(i%1000<5) {
      assertValid(m1);
    }
  }
  ASS_EQ(m1.size(), cnt);
  for(unsigned i=0;i<cnt;i++) {
    ASS_EQ(m1.find(i),(i%2==0));
  }
  for(unsigned i=0;i<cnt;i+=2) {
    m1.remove(i);
    ASS(m1.find(i));
    if(i%1000<5) {
      assertValid(m1);
    }
    m1.remove(i);
    ASS(!m1.find(i));
    if(i%1000<5) {
      assertValid(m1);
    }
  }
  ASS_EQ(m1.size(),0);
}

namespace {
struct SameBucket {
  static unsigned hash(int) { return 7; }
};

struct ThrowingHash {
  static inline unsigned callsUntilFailure = 0;
  static unsigned hash(int key)
  {
    if (callsUntilFailure && --callsUntilFailure == 0) {
      throw Lib::Exception("hash failed");
    }
    return key;
  }
};
}

TEST_FUN(multiplicitiesAcrossCollisions)
{
  using Bag = Lib::MultiSet<int, SameBucket>;
  Bag bag;
  ASS_EQ(bag.insert(3, 4), 4);
  ASS_EQ(bag.insert(5, 2), 2);
  ASS_EQ(bag.getMultiplicityAndRemove(3), 4);
  ASS_EQ(bag.getMultiplicityAndRemove(7), 0);
  ASS_EQ(bag.size(), 5);
  ASS_EQ(bag.multiplicity(3), 3);
  unsigned distinct = 0, total = 0;
  Bag::SetIterator it(bag);
  while (it.hasNext()) {
    unsigned count;
    auto value = it.next(count);
    ASS_EQ(count, bag.multiplicity(value));
    ++distinct;
    total += count;
  }
  ASS_EQ(distinct, 2);
  ASS_EQ(total, 5);
  Bag::Iterator all(bag);
  unsigned threes = 0, fives = 0;
  while (all.hasNext()) {
    ASS(all.hasNext());
    auto value = all.next();
    threes += value == 3;
    fives += value == 5;
  }
  ASS(!all.hasNext());
  ASS_EQ(threes, 3);
  ASS_EQ(fives, 2);
  Bag moved(std::move(bag));
  ASS(bag.isEmpty());
  ASS_EQ(moved.size(), 5);
  moved.reset();
  ASS(!moved.find(3));
  ASS_EQ(moved.size(), 0);
}

TEST_FUN(copyAndMoveAssignment)
{
  MySet source;
  source.insert(1, 3);
  MySet copy;
  copy.insert(2);
  copy = source;
  ASS_EQ(copy.size(), 3u);
  ASS_EQ(copy.multiplicity(1), 3u);
  ASS(!copy.find(2));

  source.remove(1);
  source = std::move(copy);
  ASS_EQ(source.size(), 3u);
  ASS_EQ(source.multiplicity(1), 3u);
  ASS(copy.isEmpty());
  ASS(!copy.find(1));
  copy.insert(2);
  ASS_EQ(copy.size(), 1u);
}

TEST_FUN(failedErasePreservesLastOccurrence)
{
  Lib::MultiSet<int, ThrowingHash> bag;
  bag.insert(3);
  ThrowingHash::callsUntilFailure = 2;
  try {
    bag.remove(3);
    ASSERTION_VIOLATION;
  } catch (const Lib::Exception&) {
    ASS_EQ(bag.size(), 1u);
    ASS_EQ(bag.multiplicity(3), 1u);
    ALWAYS(bag.remove(3));
    ASS(bag.isEmpty());
  }
}

TEST_FUN(zeroAndOverflowLeaveCountsIntact)
{
  MySet bag;
  ASS_EQ(bag.insert(3, 0), 0u);
  ASS(!bag.find(3));
  ASS(!MySet::Iterator(bag).hasNext());
  const unsigned limit = std::numeric_limits<unsigned>::max();
  ALWAYS(bag.insert(5, limit) == limit);
  ASS_EQ(bag.insert(5, 0), limit);
  try {
    bag.insert(3);
    ASSERTION_VIOLATION;
  } catch (const Lib::Exception&) {
    ASS(!bag.find(3));
    ASS_EQ(bag.size(), limit);
    ASS_EQ(bag.multiplicity(5), limit);
  }
}
