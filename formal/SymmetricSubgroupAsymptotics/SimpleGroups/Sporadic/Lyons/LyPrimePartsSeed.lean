module

public import CFSG.Sporadic.Ly.SeedGroup
public import CFSG.Certificates.Kernel.J4Hub.RegSound
public import CFSG.Certificates.Kernel.J4Hub.BlockSound
public import CFSG.Certificates.Kernel.Fam.Lin
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyFamFirstDecode
public import CFSG.Certificates.Kernel.Fam.LySeed.Data.Sel
public import CFSG.Certificates.Kernel.Fam.LySeed.Checks.D
public import CFSG.Certificates.Kernel.Fam.LySeed.Checks.K
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyPrimePartsPowers
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyPrimePartsBytes
public import Certificates.Kernel.Sporadic.OrdCommon
import CFSG.Certificates.Kernel.Common.Harness
import all CFSG.Blueprint.NativeSporadic
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.LyPrimePartsSeed
open CFSG.KC.Ord CFSG.KS.Ord CFSG.KS.J4Hub CFSG.Sporadic.Ly CFSG.KD.FamLySeed
local notation "OM" => ordMat 5 111 12 1332

theorem s_mA : sA = OM (RW 1) := by
  have h := seed_sound (hnb := rfl) consts SymmetricSubgroupAsymptotics.LyPrimePartsBytes.seed1_bytes (by decide) d1 d1_end
  change CFSG.Blueprint.NativeSporadic.decode 5 111 1 CFSG.Blueprint.NativeSporadic.LySeed1 = _
  rw [CFSG.KD.BrLy.LySeedA.eq, h]

theorem s_mB : sB = OM (RW 2) := by
  have h := seed_sound (hnb := rfl) consts SymmetricSubgroupAsymptotics.LyPrimePartsBytes.seed2_bytes (by decide) d2 d2_end
  change CFSG.Blueprint.NativeSporadic.decode 5 111 1 CFSG.Blueprint.NativeSporadic.LySeed2 = _
  rw [CFSG.KD.BrLy.LySeedB.eq, h]

theorem s_v1 : validM 5 147852 L H (RW 1) = true := (andT' (andT' d1_end).2).2

theorem s_v2 : validM 5 147852 L H (RW 2) = true := (andT' (andT' d2_end).2).2

theorem sA_sq : sA ^ 2 = 1 := by
  rw [s_mA]
  exact (ordExact_sound' (hnb := rfl) consts (by norm_num) s_v1 SymmetricSubgroupAsymptotics.LyPrimePartsPowers.o_A).2.2.1

theorem sB_pow : sB ^ 5 = 1 := by
  rw [s_mB]
  exact (ordExact_sound' (hnb := rfl) consts (by norm_num) s_v2 SymmetricSubgroupAsymptotics.LyPrimePartsPowers.o_B).2.2.1

theorem det_sA : sA.det ≠ 0 := CFSG.Sporadic.F5.det_ne_zero_of_pow_eq_one' (by norm_num) sA_sq

theorem det_sB : sB.det ≠ 0 := CFSG.Sporadic.F5.det_ne_zero_of_pow_eq_one' (by norm_num) sB_pow

theorem regs3 : RegsIn 5 111 12 1332 147852 L H JS RW 3 := by
  intro r h0 h3
  obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
  · exact ⟨s_v1, _, (aS det_sA).2, s_mA⟩
  · exact ⟨s_v2, _, (bS det_sB).2, s_mB⟩

end SymmetricSubgroupAsymptotics.LyPrimePartsSeed
end
