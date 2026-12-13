module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyOrdFirstAPilot
public import CFSG.Certificates.Kernel.Fam.LySeed.Data.Sel
import CFSG.Certificates.Kernel.Common.Harness
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.LyOrdIdentityChecks
theorem register_A : Nat.beq (LyOrdFirstRaw.RWFirst 1) (CFSG.KD.FamLySeed.RW 1) = true := LyOrdFirstAPilot.register_A
theorem valid_A : CFSG.KC.Ord.validM 5 147852 CFSG.KD.OrdLy.L CFSG.KD.OrdLy.H (LyOrdFirstRaw.RWFirst 1) = true := LyOrdFirstAPilot.valid_A
theorem register_B : Nat.beq (LyOrdFirstRaw.RWFirst 2) (CFSG.KD.FamLySeed.RW 2) = true := by quickRfl
theorem valid_B : CFSG.KC.Ord.validM 5 147852 CFSG.KD.OrdLy.L CFSG.KD.OrdLy.H (LyOrdFirstRaw.RWFirst 2) = true := by quickRfl
end SymmetricSubgroupAsymptotics.LyOrdIdentityChecks
end
