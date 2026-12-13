module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyOrdFirstData
public import CFSG.Certificates.Kernel.Orders.Mat
public import CFSG.Certificates.Kernel.Fam.LySeed.Data.Sel
import CFSG.Certificates.Kernel.Common.Harness
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.LyOrdFirstAPilot
theorem register_A : Nat.beq (LyOrdFirstRaw.RWFirst 1) (CFSG.KD.FamLySeed.RW 1) = true := by quickRfl
theorem valid_A : CFSG.KC.Ord.validM 5 147852 CFSG.KD.OrdLy.L CFSG.KD.OrdLy.H (LyOrdFirstRaw.RWFirst 1) = true := by quickRfl
end SymmetricSubgroupAsymptotics.LyOrdFirstAPilot
end
