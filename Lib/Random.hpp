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
 * @file Random.hpp
 * Implements random number generation.
 *
 * @since 10/08/1999 Uppsala
 * @since 20/09/1999 Manchester: random bit generator added for efficiency
 * @since 18/02/2000 Manchester
 */


#ifndef __RANDOM__
#  define __RANDOM__


namespace Lib
{

/**
 * A fully static class for random number generation. Optimized to generate
 * random bits.
 */
class Random
{
  /*
   * The engine (a std::mt19937) and the function bodies live in Random.cpp,
   * so that the expensive <random> header is not parsed by every includer.
   */

  /** the seed we got (last) seeded with */
  static unsigned _seed;

public:
  static int getInteger(int modulus);

  static double getDouble(double min, double max);

  /** Return a random bit. */
  static bool getBit();

  /** Set random seed to s */
  static void setSeed(unsigned s);

  /** Return the current value of the random seed. */
  inline static unsigned seed() { return _seed; }

  /** Try hard to set the seed to something non-deterministic random. */
  static void resetSeed();
}; // class Random


} // namespace Lib
#endif


