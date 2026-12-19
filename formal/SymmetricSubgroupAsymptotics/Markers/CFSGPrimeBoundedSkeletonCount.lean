import SymmetricSubgroupAsymptotics.Markers.MarkedC4ActualWordMenuPartition
import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinarySelectedTableau
import SymmetricSubgroupAsymptotics.Markers.MarkedC4ActualMenuCaseIRow
import SymmetricSubgroupAsymptotics.Markers.CFSGPrimeOrdinaryActualDegreeProfile
import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinaryTableauEnergyCount
import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinaryExceptionalDensityEnergy
import SymmetricSubgroupAsymptotics.Markers.MarkedC4ActualBinarySkeletonMenu

/-! Genuine ordinary bounded odd-prime counting. Actual orbit words and
original labels are encoded before their actual nilpotent subdirect sources
are counted. Every alphabet constant depends only on the cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGPrimeBoundedSkeletonCount
open MarkedC4 FiniteOrbitWordShapes FiniteBinaryWordTargets

theorem letter_card_le {C : ℕ} (d : Fin C) (U : Subgroup (Equiv.Perm (Fin d.val))) :
    Nat.card U ≤ C.factorial := by
  have h := Nat.card_le_card_of_injective U.subtype Subtype.val_injective
  have hperm : Nat.card (Equiv.Perm (Fin d.val))=d.val.factorial := by
    simp only [Nat.card_perm,Nat.card_fin]
  rw [hperm] at h
  exact h.trans (Nat.factorial_le d.isLt.le)

theorem letter_log_le {C : ℕ} (d : Fin C) (U : Subgroup (Equiv.Perm (Fin d.val))) :
    Real.logb 2 (Nat.card U) ≤ (C.factorial : ℝ) := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < Nat.card U by exact_mod_cast Nat.card_pos)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast (letter_card_le d U).trans (Nat.lt_two_pow_self (n := C.factorial)).le

end SymmetricSubgroupAsymptotics.CFSGPrimeBoundedSkeletonCount
