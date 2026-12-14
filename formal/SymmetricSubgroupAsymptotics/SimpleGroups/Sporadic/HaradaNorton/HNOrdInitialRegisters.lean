module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrNativePowers
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNOrdRegisterIdentityChecks
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.HNOrdInitialRegisters
open CFSG.KC.Ord CFSG.KS.Ord CFSG.KS.J4Hub CFSG.Sporadic.F5
local notation "Dt" => CFSG.Sporadic.HN.Native.hnData
local notation "OM" => ordMat 5 133 13 1729

theorem native_A_as (RB : Nat → Nat) (hA : RB 1 = CFSG.KD.OrdHN.RWFirst 1) :
    mA Dt = OM (RB 1) := by
  rw [hA, HNBrNativeSeedCore.mA_eq,
    Nat.eq_of_beq_eq_true HNOrdRegisterIdentityChecks.register_A]

theorem native_B_as (RB : Nat → Nat) (hB : RB 2 = CFSG.KD.OrdHN.RWFirst 2) :
    mB Dt = OM (RB 2) := by
  rw [hB, HNBrNativeSeedCore.mB_eq,
    Nat.eq_of_beq_eq_true HNOrdRegisterIdentityChecks.register_B]

theorem det_mA : (mA Dt).det ≠ 0 :=
  det_ne_zero_of_pow_eq_one' (by norm_num) HNBrNativePowers.mA_sq

theorem det_mB : (mB Dt).det ≠ 0 :=
  det_ne_zero_of_pow_eq_one' (by norm_num) HNBrNativePowers.mB_cube

theorem gA_mem : Matrix.GeneralLinearGroup.mkOfDetNeZero (mA Dt) det_mA ∈ J Dt := by
  have h : gA Dt ∈ J Dt := Subgroup.subset_closure (Set.mem_insert _ _)
  rwa [gA_eq' det_mA] at h

theorem gB_mem : Matrix.GeneralLinearGroup.mkOfDetNeZero (mB Dt) det_mB ∈ J Dt := by
  have h : gB Dt ∈ J Dt := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  rwa [gB_eq' det_mB] at h

theorem regs3 (RB : Nat → Nat)
    (hA : RB 1 = CFSG.KD.OrdHN.RWFirst 1)
    (hB : RB 2 = CFSG.KD.OrdHN.RWFirst 2) :
    RegsIn 5 133 13 1729 229957 CFSG.KD.OrdHN.L CFSG.KD.OrdHN.H (J Dt) RB 3 := by
  intro r h0 h3
  obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
  · refine ⟨?_, _, gA_mem, native_A_as RB hA⟩
    rw [hA]
    exact HNOrdRegisterIdentityChecks.valid_A
  · refine ⟨?_, _, gB_mem, native_B_as RB hB⟩
    rw [hB]
    exact HNOrdRegisterIdentityChecks.valid_B
end SymmetricSubgroupAsymptotics.HNOrdInitialRegisters
end
