/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/licence.html
 * and in the source directory
 */
/**
 * @file FastMod.hpp
 * Remainder by a fixed divisor without a division instruction.
 */

#ifndef __FastMod__
#define __FastMod__

#include <cstdint>

namespace Lib {

/**
 * Exact @b a % @b d for 32-bit @b a and @b d, using a precomputed constant
 * (Lemire, Kaser and Kurz, "Faster remainder by direct computation", 2019).
 * The hash tables keep the constant next to their capacity, which turns the
 * division of every lookup into two multiplications.
 */
struct FastMod
{
  /** The constant for divisor @b d (0 for d <= 1, which gives remainder 0). */
  static constexpr uint64_t magic(uint32_t d)
  { return d == 0 ? 0 : UINT64_MAX / d + 1; }

  static inline uint32_t mod(uint32_t a, uint64_t magic, uint32_t d)
  {
    uint64_t low = magic * a;
    return static_cast<uint32_t>((static_cast<__uint128_t>(low) * d) >> 64);
  }
};

}

#endif // __FastMod__
