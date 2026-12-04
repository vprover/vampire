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
 * @file ForwardGroundJoinability.hpp
 * Defines class ForwardGroundJoinability
 *
 */

#ifndef __ForwardGroundJoinability__
#define __ForwardGroundJoinability__

#include "Forwards.hpp"
#include "Indexing/DemodulationIndex.hpp"
#include "InferenceEngine.hpp"

namespace Inferences
{

using namespace Kernel;
using namespace Indexing;
using namespace Saturation;

class ForwardGroundJoinability
: public ForwardSimplificationEngine
{
public:
  ForwardGroundJoinability(SaturationAlgorithm& salg);

  bool perform(Clause* cl, Clause*& replacement, ClauseIterator& premises) override;

  static bool makeEqual(const Literal* lit, Stack<TermOrderingConstraint>& res);

private:
  struct RedundancyCheck
  {
    RedundancyCheck(const Ordering& ord, const Literal* data);
    std::pair<const Literal*,const TermPartialOrdering*> next(Stack<TermOrderingConstraint> cons, const Literal* data);

    void pushNext();

    using Branch = TermOrderingDiagram::Branch;
    using Tag = TermOrderingDiagram::Node::Tag;

    TermOrderingDiagramUP tod;
    TermOrderingDiagram::Traversal<TermOrderingDiagram::DefaultIterator> traversal;
    Branch* _curr;
  };

  const Ordering& _ord;
  std::shared_ptr<DemodulationLHSIndex> _index;
};

};

#endif /*__ForwardGroundJoinability__*/
