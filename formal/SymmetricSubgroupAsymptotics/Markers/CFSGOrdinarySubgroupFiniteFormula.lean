import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinarySupportNilpotentReduction
import Mathlib.GroupTheory.Perm.ViaEmbedding
import SymmetricSubgroupAsymptotics.Markers.ElementaryDixonOrderWithoutCatalogue

/-! A support-sensitive finite ordinary counting formula. The only
unestimated subgroup counts on its right are NILPOTENT groups on the
smaller small-point degree b-m. Thus this is not the desired all-subgroup
upper bound repackaged as a hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGOrdinarySubgroupFiniteFormula
open MarkedC4 CFSGOrdinaryLargeOrbitDegree CFSGOrdinarySubgroupUpperReduction
open LargeOrbitOrdinaryGeneration ActualLargeOrbitKernel

/-- The actual large-point degree partitions a fixed-container source
family, including the empty large set and the whole original point set. -/
theorem inside_card_le_sum_large_degree (C b : ℕ) (D : Subgroup (PermutationGroup b)) :
    Nat.card {G : Subgroup (PermutationGroup b) // Group.IsSolvable G ∧ G≤D} ≤
      ∑ m : Fin (b+1),Nat.card {G : Subgroup (PermutationGroup b) //
        Group.IsSolvable G ∧ G≤D ∧ Nat.card (largePoints G C)=m.val} := by
  let A := {G : Subgroup (PermutationGroup b) // Group.IsSolvable G ∧ G≤D}
  let B (m : Fin (b+1)) := {G : Subgroup (PermutationGroup b) //
    Group.IsSolvable G ∧ G≤D ∧ Nat.card (largePoints G C)=m.val}
  let code : A → Σ m : Fin (b+1),B m := fun G =>
    ⟨⟨Nat.card (largePoints G.val C),by
      have h := ActualLargeOrbitImage.degree_le G.val C
      omega⟩,⟨G.val,G.property.1,G.property.2,rfl⟩⟩
  have hinj : Function.Injective code := by
    intro G H h
    apply Subtype.ext
    exact congrArg (fun z : Σ m : Fin (b+1),B m => z.2.val) h
  exact (Nat.card_le_card_of_injective code hinj).trans_eq (by rw [Nat.card_sigma])

end SymmetricSubgroupAsymptotics.CFSGOrdinarySubgroupFiniteFormula
