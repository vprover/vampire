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
 * @file ModelCheck.hpp
 * Defines checking of finite models
 *
 * @since 6/10/2015 Manchester
 * @author Giles
 */

#ifndef __ModelCheck__
#define __ModelCheck__

#include "Kernel/Unit.hpp"

namespace FMB {

class ModelCheck {
public:
  /**
   * Refuse, naming it, a unit the evaluator cannot evaluate ($let, say), model and formulas to
   * check alike: a check that has to leave a formula out has not checked the model.
   *
   * Called before anything else looks at the problem -- in particular before the refusal of
   * polymorphic input, which a $let would otherwise trip over with a misleading message, as
   * the parser writes the $let bindings with the polymorphic symbol ":=" (Signature::getDefPred).
   */
  static void refuseUnsupported(Kernel::UnitList* units);

  // Check the formulas among @b units against the model between vampire(model_check,model_start)
  // and vampire(model_check,model_end) in them, printing what is checked and how it came out
  static void doCheck(Kernel::UnitList* units);
};

} // namespace FMB
#endif
