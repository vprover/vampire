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
 * @file Instantiation.cpp
 * Implements class Instantiation.
 * @author Giles
 */

#include "Lib/Metaiterators.hpp"
#include "Lib/VirtualIterator.hpp"
#include "Lib/DArray.hpp"
#include "Lib/Set.hpp"

#include "Kernel/Clause.hpp"
#include "Kernel/Inference.hpp"
#include "Kernel/SortHelper.hpp"
#include "Kernel/Substitution.hpp"
#include "Kernel/SubstHelper.hpp"
#include "Kernel/Theory.hpp"
#include "Kernel/TermIterators.hpp"

#include "Instantiation.hpp"

namespace Inferences
{

using namespace std;
using namespace Lib;
using namespace Kernel;

/**
 * Let's still store the per-sort constants from the problem
 *
 */
void Instantiation::registerClause(Clause* cl)
{
  ASS(cl);

  //cout << "register " << cl->toString() << endl;

  for (auto lit : cl->iterLits()) {
    SubtermIterator it(lit);
    while(it.hasNext()){
      TermList t = it.next();
      if(t.isTerm() && t.term()->ground()){
        TermList sort;
        if(SortHelper::tryGetResultSort(t,sort)){
          if(sort==AtomicSort::defaultSort()) continue;
          Set<const Term*, FnvHash>* cans_check=0;
          Stack<const Term*>* cans=0;
          if(sorted_candidates.isEmpty() || !sorted_candidates.find(sort,cans)){
            cans_check = new Set<const Term*, FnvHash>();
            cans = new Stack<const Term*>();
            sorted_candidates.insert(sort,cans);
            sorted_candidates_check.insert(sort,cans_check);
          }
          else{ ALWAYS(sorted_candidates_check.find(sort,cans_check)); }
          ASS(cans_check && cans);
          // cout << "For sort " << sort << " there are " << cans->size() << " cans" <<endl;
          if(!cans_check->contains(t.term())){
            cans_check->insert(t.term());
            cans->push(t.term());
          }
        }
      }
    }
  }

}

/**
 * The idea is to find terms that will make a literal in the clause true or false
 *
 */
void Instantiation::tryMakeLiteralFalse(const Literal* lit, Stack<Substitution>& subs)
{
  if(theory->isInterpretedPredicate(lit->functor())){
    Interpretation itp = theory->interpretPredicate(lit);
    //unsigned sort = theory->getOperationSort(interpretation);

    //TODO, very limited consideration, expand
    if (itp == Theory::EQUAL || itp == Theory::INT_LESS || itp == Theory::RAT_LESS || itp == Theory::REAL_LESS) {
      auto left = lit->nthArgument(0); auto right = lit->nthArgument(1);
      unsigned var;
      const Term* t = 0;
      if(left->isVar() && !right->isVar()){
       t = right->term();
       var = left->var();
      }
      if(right->isVar() && !left->isVar()){
       t = left->term();
       var = right->var();
      }
      if(t){
        // do occurs check
        VariableIterator vit(t);
        while(vit.hasNext()) if(vit.next().var()==var) return;

        // we are okay
        Substitution s1;
        s1.bindUnbound(var,t);
        subs.push(s1);
        if(lit->polarity()){
         t = tryGetDifferentValue(t);
         if(t){
           Substitution s2;
           s2.bindUnbound(var,t);
           subs.push(s2);
         }
        }
      }
    }
    // TODO cover other cases ...
  }
}

const Term* Instantiation::tryGetDifferentValue(const Term* t)
{
  TermList sort = SortHelper::getResultSort(t);

  if(sort == AtomicSort::intSort()){
    IntegerConstantType constant;
    if(theory->tryInterpretConstant(t,constant)){
      return theory->representConstant(constant+1);
    }
  } else if(sort == AtomicSort::rationalSort()){
    RationalConstantType constant;
    if(theory->tryInterpretConstant(t,constant)){
      return theory->representConstant(constant + 1);
    }
  } else if(sort == AtomicSort::realSort()){
    RealConstantType constant;
    if(theory->tryInterpretConstant(t,constant)){
      return theory->representConstant(constant + 1);
    }
  }

  return 0;
}

VirtualIterator<const Term*> Instantiation::getCandidateTerms(Clause* cl, unsigned var,TermList sort)
{
  Stack<const Term*>* cans=0;
  auto res = VirtualIterator<const Term*>::getEmpty();
  if(sorted_candidates.find(sort,cans) && cans->size()){
    res = pvi(Stack<const Term*>::Iterator(*cans));
  }
  return res;
}

class Instantiation::AllSubstitutionsIterator{
public:
  using ElementType = Substitution;
  AllSubstitutionsIterator(Clause* cl,Instantiation* ins)
  {
    Map<unsigned,TermList, FnvHash> sortedVars;
    SortHelper::collectVariableSorts(cl,sortedVars);
    auto it = sortedVars.items();

    while(it.hasNext()){
       auto item = it.next();
       auto array = new DArray<const Term*>();
       array->initFromIterator(ins->getCandidateTerms(cl,item.first,item.second));
       candidates.insert(item.first,array);
       current.insert(item.first,0);
    }
    // keep the keys, not an iterator into `candidates`: this object is moved into the
    // result iterator, which would leave such an iterator pointing at the old map
    variables.loadFromIterator(candidates.domain());
    nextVar = 0;
    finished = nextVar == variables.size();
    if(!finished) currently = variables[nextVar++];
  }

  bool hasNext(){ return !finished; }

  Substitution next()
  {
    Substitution sub;
    VirtualIterator<unsigned> vs = candidates.domain(); 
    while(vs.hasNext()){
      unsigned v = vs.next();
      DArray<const Term*>* cans;
      if(candidates.find(v,cans) && cans->size()!=0){
        unsigned at = current.get(v);
        sub.bindUnbound(v,(* cans)[at]);
      }
    }
    //cout << "sub is " << sub.toString() << endl;

    // now update points and set finished if we are
    if(!candidates.find(currently) || candidates.get(currently)->size()==0 || 
       candidates.get(currently)->size() == current.get(currently)+1){
      if(nextVar < variables.size()) currently = variables[nextVar++];
      else finished=true;
    }
    else{
      current.set(currently,(current.get(currently)+1));
    }

    return sub; 
  }

private:
  Map<unsigned,DArray<const Term*>*, FnvHash> candidates;
  Map<unsigned,unsigned, FnvHash> current;
  Stack<unsigned> variables;
  unsigned nextVar;
  unsigned currently;
  bool finished;
};

struct Instantiation::ResultFn
{
  ResultFn(Clause* cl) : _cl(cl) {}
  Clause* operator()(Substitution sub)
  {
    RStack<const Literal*> resLits;
    for(auto curr : _cl->iterLits()){
      resLits->push(SubstHelper::apply(curr,sub));
    }

    return Clause::fromStack(*resLits,GeneratingInference1(InferenceRule::INSTANTIATION,_cl));
  }
private:
  Clause* _cl;
};

ClauseIterator Instantiation::generateClauses(Clause* premise)
{
  //cout << "Instantiate " << premise->toString() << endl;

  Stack<Substitution> subs;
  for(unsigned i=0;i<premise->length();i++){
    auto lit = (*premise)[i];
    tryMakeLiteralFalse(lit,subs);
  }

  return pvi(concatIters(
                 getPersistentIterator(Stack<Substitution>::Iterator(subs)),
                 AllSubstitutionsIterator(premise,this))
            .map(ResultFn(premise)));

}

}
