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
 * @file ModelLayer.cpp
 * What each kind of layer computes (see ModelLayer.hpp).
 *
 * These are here rather than inline in the header because nearly all of them read back into
 * the model -- table indexing, domain sizes, a definition's body, the layer below -- and
 * ModelLayer.hpp can only forward-declare FiniteModelMultiSorted, which includes it.
 * CondFlipPredLayer::value needs nothing from the model and stays inline.
 */

#include <cstdint>

#include "FiniteModelMultiSorted.hpp"
#include "ModelLayer.hpp"

namespace FMB {

// --- explicit tables ---

unsigned TableFunLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  size_t idx = m.tableIndexOf(_sig,args);
  ASS_L(idx,_tbl.size());
  return _tbl[idx]; // FUNV_UNDEF here means the model does not say, and falls through (currently possible only in a partial table read back by model_check)
}

char TablePredLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  size_t idx = m.tableIndexOf(_sig,args);
  ASS_L(idx,_tbl.size());
  return _tbl[idx]; // INTP_UNDEF here means the model does not say, and falls through (currently possible only in a partial table read back by model_check)
}

// --- trivial values, for a symbol nothing constrains ---

unsigned TrivialFunLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  return 1; // an unconstrained symbol may take any value; take the first domain element
}

char TrivialPredLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  return INTP_FALSE;
}

// --- recorded definitions, and the global flip ---

unsigned DefFunLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  ArgsKey key(args);
  unsigned v;
  if (_memo.find(key,v)) {
    return v;
  }
  v = m.applyFunDef(_fd,args,_born); // the model as it stood when this definition arrived
  _memo.set(key,v); // set, not insert: the evaluation above may have come back round here
  return v;
}

char DefPredLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  ArgsKey key(args);
  char v;
  if (_memo.find(key,v)) {
    return v;
  }
  v = m.applyPredDef(_pd,args,_born) ? INTP_TRUE : INTP_FALSE;
  _memo.set(key,v);
  return v;
}

char GlobalFlipPredLayer::value(const DArray<unsigned>& args, FiniteModelMultiSorted& m)
{
  // exactly the opposite of what stood below us, and nothing else changes anywhere
  // (evalPred throws on an undefined value, so partiality passes through)
  return (m.evalPred(_pred,args,_born) == INTP_TRUE) ? INTP_FALSE : INTP_TRUE;
}

} // namespace FMB
