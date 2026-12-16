module

public import SuranyiProof.SieveDefs

@[expose] public section

namespace SuranyiSieve

def ps_k24 : List Nat :=
  [580001, 580031, 580033, 580079, 580081, 580093, 580133, 580163, 580169, 580183, 580187, 580201, 580213, 580219, 580231, 580259, 580291, 580301, 580303]

def M_k24 : Nat := ps_k24.foldl (· * ·) 1

end SuranyiSieve
