module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativeSeedCore
public import CFSG.Certificates.Kernel.Orders.HN.Rels
import CFSG.Certificates.Kernel.Common.Harness
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRecoveryData
public section
set_option maxRecDepth 100000
namespace SymmetricSubgroupAsymptotics.HNBrSlpPilot
open CFSG.KD.BrHN
theorem original_operation : Nat.beq (CFSG.KC.Ord.runSlp RH (CFSG.KC.Ord.mulR 5 13 1729 133 9 L H CM RM)
    (CFSG.KC.Ord.validM 5 229957 L H) ONE SymmetricSubgroupAsymptotics.HNBrRecoverySteps.HS 6) 25 = true := by
  quickRfl

end SymmetricSubgroupAsymptotics.HNBrSlpPilot
end
