/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */

#include "Test/UnitTesting.hpp"
#include "Kernel/Formula.hpp"

using namespace Kernel;

// the label has to be too long for the small string optimization
TEST_FUN(destroy_labelled_bool_term)
{
  Formula* f = new BoolTermFormula(TermList::var(0));
  f->label("a label which is stored on the heap");
  f->destroy();
}
