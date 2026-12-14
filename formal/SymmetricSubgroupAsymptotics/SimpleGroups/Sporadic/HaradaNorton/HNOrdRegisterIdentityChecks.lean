module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNOrdRegisterData
import CFSG.Certificates.Kernel.Common.Harness
public section
namespace SymmetricSubgroupAsymptotics.HNOrdRegisterIdentityChecks
set_option maxRecDepth 400000
theorem register_A : Nat.beq (CFSG.KD.OrdHN.RWFirst 1) (CFSG.KD.BrHN.RH 16) = true := by quickRfl
theorem register_B : Nat.beq (CFSG.KD.OrdHN.RWFirst 2) (CFSG.KD.BrHN.RH 24) = true := by quickRfl
theorem valid_A : CFSG.KC.Ord.validM 5 229957 CFSG.KD.OrdHN.L CFSG.KD.OrdHN.H
  (CFSG.KD.OrdHN.RWFirst 1) = true := by quickRfl
theorem valid_B : CFSG.KC.Ord.validM 5 229957 CFSG.KD.OrdHN.L CFSG.KD.OrdHN.H
  (CFSG.KD.OrdHN.RWFirst 2) = true := by quickRfl
end SymmetricSubgroupAsymptotics.HNOrdRegisterIdentityChecks
end
