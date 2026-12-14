module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativeSeedCore
public import CFSG.Certificates.Kernel.Orders.HN.Rels
import CFSG.Certificates.Kernel.Common.Harness
public section
set_option maxRecDepth 100000
namespace SymmetricSubgroupAsymptotics.HNBrRelatorDefs
open CFSG.KD.BrHN
@[expose] noncomputable def relC (r : Nat) : Bool :=
  CFSG.KC.Ord.relOK RH (CFSG.KC.Ord.mulR 5 13 1729 133 9 L H CM RM) CFSG.KD.OrdHN.rels 5 ONE r
end SymmetricSubgroupAsymptotics.HNBrRelatorDefs
end
