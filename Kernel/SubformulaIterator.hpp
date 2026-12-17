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
 * @file SubformulaIterator.hpp
 * Defines a class SubformulaIterator that iterates
 * over subformulas of a formula.
 *
 * @since 06/01/2004, Manchester
 */

#ifndef __SubformulaIterator__
#define __SubformulaIterator__

#include <utility>

#include "Lib/VirtualIterator.hpp"

#include "Formula.hpp"

namespace Kernel {

/**
 * Implements an iterator over subformulas of a formula.
 *
 * Move-only: the iterator owns its @b _reserve stack, so a copy would free it twice.
 */
class SubformulaIterator
: public IteratorCore<const Formula*>
{
public:
  SubformulaIterator (const Formula*);
  ~SubformulaIterator () override;

  SubformulaIterator(const SubformulaIterator&) = delete;
  SubformulaIterator& operator=(const SubformulaIterator&) = delete;

  SubformulaIterator(SubformulaIterator&& other) noexcept
    : _current(other._current),
      _currentPolarity(other._currentPolarity),
      _reserve(std::exchange(other._reserve, nullptr))
  {}

  SubformulaIterator& operator=(SubformulaIterator&& other) noexcept
  {
    // other's destructor frees whatever we held before
    std::swap(_current, other._current);
    std::swap(_currentPolarity, other._currentPolarity);
    std::swap(_reserve, other._reserve);
    return *this;
  }

  bool hasNext () override;
  const Formula* next () override;
  const Formula* next (int& polarity);
private:
  class Element;
  const Formula* _current;
  int _currentPolarity;
  Element* _reserve;
}; // class SubformulaIterator

}

#endif // __SubformulaIterator__


