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
 * @file Random.cpp
 * Implements random number generation.
 *
 * @since 20/02/2000 Manchester
 * modified Ioan Dragan
 */

#include "Random.hpp"

#include <random>

using namespace Lib;

unsigned Random::_seed = 1;

/*
 * An entertaining talk on why using the c++11 approach is an improvement
 * over the old C style via rand():
 *
 * https://channel9.msdn.com/Events/GoingNative/2013/rand-Considered-Harmful
 *
 * Still, this is not reproducible across platforms
 * as e.g. uniform_int_distribution is implementation dependent!
 */
static std::mt19937 engine(Random::seed()); // Standard mersenne_twister_engine

int Random::getInteger(int modulus) {
  return std::uniform_int_distribution<int>(0,modulus-1)(engine);
}

double Random::getDouble(double min, double max) {
  return std::uniform_real_distribution<double>(min,max)(engine);
}

bool Random::getBit()
{
  return std::uniform_int_distribution<int>(0,1)(engine);
} // Random::getBit

void Random::setSeed(unsigned s)
{
  _seed = s;
  engine.seed(_seed);
}

void Random::resetSeed()
{
  setSeed(std::random_device()());
}
