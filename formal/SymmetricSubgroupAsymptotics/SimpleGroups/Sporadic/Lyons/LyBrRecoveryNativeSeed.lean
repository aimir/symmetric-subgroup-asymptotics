module

public import Certificates.Kernel.Sporadic.LyBr.Data
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyPrimePartsSeed
import CFSG.Certificates.Kernel.Common.Harness
public section
namespace SymmetricSubgroupAsymptotics.LyBrRecoveryNativeSeed
set_option maxRecDepth 400000
theorem nativeA_nat : Nat.beq (CFSG.KD.BrLy.RH 314) (CFSG.KD.FamLySeed.RW 1) = true := by quickRfl
theorem nativeB_nat : Nat.beq (CFSG.KD.BrLy.RH 3890) (CFSG.KD.FamLySeed.RW 2) = true := by quickRfl
theorem nativeA : CFSG.Sporadic.Ly.sA = CFSG.KS.Ord.ordMat 5 111 12 1332 (CFSG.KD.BrLy.RH 314) := by
  rw [Nat.eq_of_beq_eq_true nativeA_nat]
  exact LyPrimePartsSeed.s_mA
theorem nativeB : CFSG.Sporadic.Ly.sB = CFSG.KS.Ord.ordMat 5 111 12 1332 (CFSG.KD.BrLy.RH 3890) := by
  rw [Nat.eq_of_beq_eq_true nativeB_nat]
  exact LyPrimePartsSeed.s_mB
end SymmetricSubgroupAsymptotics.LyBrRecoveryNativeSeed
end
