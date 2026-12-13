module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativeSeedCore
public import CFSG.Certificates.Kernel.Orders.HN.Rels
import CFSG.Certificates.Kernel.Common.Harness
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRecoveryData
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRootsPilot
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrInversePilot
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrSlpPilot
public section
set_option maxRecDepth 100000
namespace SymmetricSubgroupAsymptotics.HNBrRecoveryChecks
open CFSG.KD.BrHN
theorem hroots : CFSG.KC.Ord.rootsOK RH (CFSG.KC.Ord.validM 5 229957 L H) 1 6 = true := by
  exact SymmetricSubgroupAsymptotics.HNBrRootsPilot.original_operation

theorem hinv : CFSG.KC.Ord.invsOK RH (CFSG.KC.Ord.mulR 5 13 1729 133 9 L H CM RM)
    (CFSG.KC.Ord.validM 5 229957 L H) 5 ONE = true := by
  exact SymmetricSubgroupAsymptotics.HNBrInversePilot.original_operation

theorem hAB : CFSG.KC.Ord.andB (CFSG.KC.Ord.regBelow 16 25) (CFSG.KC.Ord.regBelow 24 25) = true := by
  quickRfl

theorem hs : Nat.beq (CFSG.KC.Ord.runSlp RH (CFSG.KC.Ord.mulR 5 13 1729 133 9 L H CM RM)
    (CFSG.KC.Ord.validM 5 229957 L H) ONE SymmetricSubgroupAsymptotics.HNBrRecoverySteps.HS 6) 25 = true := by
  exact SymmetricSubgroupAsymptotics.HNBrSlpPilot.original_operation

theorem relN : Nat.beq (CFSG.KC.Ord.lenRels CFSG.KD.OrdHN.rels) 19 = true := by quickRfl

theorem relB : CFSG.KC.Ord.relsBounded CFSG.KD.OrdHN.rels 5 = true := by quickRfl

end SymmetricSubgroupAsymptotics.HNBrRecoveryChecks
end
