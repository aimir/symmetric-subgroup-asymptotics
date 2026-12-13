module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONStrongLevelLowerBound
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierMatrixAction
public import Certificates.Kernel.Sporadic.ON.Levels
public import CFSG.Certificates.Kernel.Spor.ONMvSound
import Mathlib.Tactic.NormNum
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONConcreteLowerBound
open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CFSG.KS.CB
open CFSG.ONSchreier.Native CFSG.Monster.B.Co2
open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON
open SymmetricSubgroupAsymptotics.ONSchreierMatrixAction

theorem orbit_sizes : cOrbitSizes 245520 CFSG.ONSchreier.qonStrongArrs CFSG.ONSchreier.Data.baseList.toArray =
    [245520, 52136, 36] ++ List.replicate 26 1 := by
  unfold cOrbitSizes
  rw [cLevels_eq']
  simp only [Array.toList_ofFn, List.map_ofFn, Function.comp_def, Array.size_ofFn]
  decide

theorem strong_product_le :
    (cOrbitSizes 245520 CFSG.ONSchreier.qonStrongArrs CFSG.ONSchreier.Data.baseList.toArray).prod ≤
    Nat.card (Subgroup.closure ({permOfArr 245520 (natTab (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).alpha),
      permOfArr 245520 (natTab (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).beta)} :
        Set (Equiv.Perm (Fin 245520)))) := by
  obtain ⟨w1, w2, w3⟩ := words_ok
  unfold CFSG.ONSchreier.qonStrongArrs
  refine ONStrongLevelLowerBound.strong_level_product_le_card (by norm_num)
    ⟨by rw [w1]; norm_num, w2.1, w2.2,
      fun j hj h2 => (w3 j (by rw [w1] at hj; exact hj) h2).2.2⟩ ?_ ?_
  · intro j hj
    have hS := qon_SA
    unfold CFSG.ONSchreier.qonStrongArrs at hS
    rw [hS] at hj ⊢
    have hj7 : j < 7 := by simpa [SA_size] using hj
    unfold pisInv allBelowN
    rw [Nat.all_eq_finRange_all, List.all_eq_true]
    rintro ⟨x, hx⟩ -
    obtain ⟨p1, -, p3⟩ := perm_facts' x hx j hj7
    simp only [SA_get hj7 hx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨p1, ?_⟩
    have e := CFSG.KS.CB.pinvCand_get (n := 245520) (T := TT j) (U := UU j) (fun x hx => (perm_facts' x hx j hj7).1)
      (fun x hx => (perm_facts' x hx j hj7).2.2) p1
    unfold SA
    rw [getElem!_pos _ j (by simpa using hj7), Array.getElem_ofFn]
    rw [e, p3]
  · intro i hi
    have hi29 : i < 29 := by rw [base_size] at hi; exact hi
    rw [base_get hi29]
    exact bK_lt hi29

theorem permutation_card_le_J :
    Nat.card (Subgroup.closure ({permOfArr 245520 (natTab (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).alpha),
      permOfArr 245520 (natTab (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).beta)} :
        Set (Equiv.Perm (Fin 245520)))) ≤ Nat.card J := by
  obtain ⟨ha, hb⟩ := orb_tabs mvAll ordAll sortAll
  have e1 : permOfArr 245520 (natTab (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).alpha) = rho ga :=
    perm_eq ha (rho_tab fun i hi => ⟨(mv_facts hi).1, ga_smul_Pq hi⟩) (fun i hi => (mv_facts hi).1) tabA_inj
  have e2 : permOfArr 245520 (natTab (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).beta) = rho gb :=
    perm_eq hb (rho_tab fun i hi => ⟨(mv_facts hi).2.1, gb_smul_Pq hi⟩) (fun i hi => (mv_facts hi).2.1) tabB_inj
  rw [e1, e2]
  have hle : Subgroup.closure ({rho ga, rho gb} : Set (Equiv.Perm (Fin 245520))) ≤ rho.range := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨ga, rfl⟩
    · exact ⟨gb, rfl⟩
  letI : Finite J := inferInstance
  calc Nat.card (Subgroup.closure ({rho ga, rho gb} : Set (Equiv.Perm (Fin 245520))))
      ≤ Nat.card rho.range := Subgroup.card_le_of_le hle
    _ ≤ Nat.card J := Nat.card_le_card_of_surjective _ rho.rangeRestrict_surjective


theorem card_J_lower : 460815505920 ≤ Nat.card J := by
  have h := strong_product_le.trans permutation_card_le_J
  rw [orbit_sizes] at h
  norm_num at h ⊢
  exact h
end SymmetricSubgroupAsymptotics.ONConcreteLowerBound
end
