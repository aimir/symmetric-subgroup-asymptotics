module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrOrderAFullProof
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrOrderBFullProof
public section
namespace SymmetricSubgroupAsymptotics.HNBrNativePowers
open CFSG.KC.Ord CFSG.KS.Ord CFSG.KS.J4Hub CFSG.Sporadic.F5 CFSG.KD.BrHN
open HNBrNativeSeedCore
local notation "Dt" => CFSG.Sporadic.HN.Native.hnData
private theorem split_and {a b : Bool} (h : andB a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [andB]
theorem valid_A : validM 5 229957 L H (RH 16) = true :=
  (split_and (split_and d1_end).2).2
theorem valid_B : validM 5 229957 L H (RH 24) = true :=
  (split_and (split_and d2_end).2).2
theorem mA_sq : mA Dt ^ 2 = 1 := by
  rw [mA_eq]
  exact (ordExact_sound' (hnb := rfl) consts (by norm_num) valid_A
    HNBrOrderAFullProof.original_operation).2.2.1
theorem mB_cube : mB Dt ^ 3 = 1 := by
  rw [mB_eq]
  exact (ordExact_sound' (hnb := rfl) consts (by norm_num) valid_B
    HNBrOrderBFullProof.original_operation).2.2.1
end SymmetricSubgroupAsymptotics.HNBrNativePowers
end
