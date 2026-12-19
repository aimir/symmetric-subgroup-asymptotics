import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinaryTableauEnergy
import SymmetricSubgroupAsymptotics.Markers.MarkedC4ActualSelectedTableauPacket

/-! Bind the ordinary prime-independent tableau estimate to the greedy
physical order constructed from one ACTUAL nilpotent subdirect source.
No selected density, independent model source, or count estimate is a premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGOrdinarySelectedTableau
open MarkedC4 ActualTableauPeeling ActualSelectedOrderPrefix ActualSelectedDensityComparisons
open ActualOrderedSubdirectTransport ActualSelectedTableauPacket

variable {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ i,Group (F i)] [∀ i,Finite (F i)]
    (H : Subgroup (∀ i,F i)) (weight : I → ℕ)
    {l : List I}
    (h : Plan (ActualLogPeelingAndSelfCost.density F H weight) Finset.univ l)

/-- Original factor order bounds control the same selected real-log
densities, for arbitrary prime groups and arbitrary finite nilpotent groups. -/
theorem selectedDensity_le (C : ℝ) (hw : ∀ i,0 < weight i)
    (horder : ∀ i,Real.logb 2 (Nat.card (F i)) ≤ C*weight i) (j : Fin l.length) :
    selectedDensity F H weight h j ≤ C := by
  let U := ActualTableauPeeling.entry F H
    (initialLabels (reverseOrder h) (j.val+1)) (reverseOrder h j)
  have hu : Real.logb 2 (Nat.card U) ≤ C*weight (reverseOrder h j) := by
    apply (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < Nat.card U by exact_mod_cast Nat.card_pos) _).trans (horder _)
    exact_mod_cast Nat.card_le_card_of_injective U.subtype Subtype.val_injective
  unfold selectedDensity ActualLogPeelingAndSelfCost.density
  apply (div_le_iff₀ (show (0 : ℝ) < weight (reverseOrder h j) by exact_mod_cast hw _)).mpr
  simpa only [mul_comm] using! hu

end SymmetricSubgroupAsymptotics.CFSGOrdinarySelectedTableau
