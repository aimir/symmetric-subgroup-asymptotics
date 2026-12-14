import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.LMMProperSubgroupSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1CheckedRowSeedUnitsEquivalence
import CFSG.Sporadic.Schreier.Co1AutTrivial
import CFSG.Sporadic.Schreier.Co1CatalogSchreier
import CFSG.Sporadic.Co2Schreier.FullAut

/-! The least-index hypothesis for Co1. AxiomMath's 24-dimensional binary model `GA` of Co1
acts transitively on the 98280 vectors of `co1X`, so a point stabilizer has order
|Co1|/98280 = 42305421312000, and the square of that exceeds |Co1|. Every automorphism of Co2
is inner, and |Out(Co1)| divides |Out(Co2)| (`catalog_schreier_of_inputs`), so Out(Co1) is
trivial. Our matrix model of Co1 is isomorphic to AxiomMath's native Co1
(`Co1CheckedRowSeedUnitsEquivalence`). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure
open CFSG.Sporadic.Co1Schreier

attribute [local instance] CFSG.Sporadic.Co1Schreier.xAct
attribute [local irreducible] Co1CheckedRowSeedUnitsEquivalence.nativeToOld
  CFSG.Sporadic.Co1Schreier.co1GAEquiv

abbrev OldCoOne := CFSG.Models.MatrixGroups.Co1.Model

/-- A group isomorphic to native Co2 has only inner automorphisms. -/
theorem co2_like_outer_subsingleton (K : Type) [Group K]
    (e : K ≃* CFSG.Blueprint.NativeSporadic.Co2) :
    Subsingleton (CFSG.ComponentClassification.OuterAutomorphisms.Outer K) := by
  have hall := CFSG.Sporadic.Co2Schreier.CTUC_Co2_full_automorphisms_inner_model K e
  have hinner : CFSG.ComponentClassification.OuterAutomorphisms.inner K = ⊤ := by
    apply eq_top_iff.mpr
    intro α _
    obtain ⟨g, rfl⟩ := hall α
    exact ⟨g, rfl⟩
  have hone : ∀ x : CFSG.ComponentClassification.OuterAutomorphisms.Outer K, x = 1 := by
    intro x
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective (CFSG.ComponentClassification.OuterAutomorphisms.inner K) x
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [hinner]
    trivial
  exact ⟨fun a b => (hone a).trans (hone b).symm⟩

/-- |Out(Co1)| ≤ 2 for AxiomMath's native Co1 (in fact it is 1). -/
theorem co1_native_outer_le_two :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer
      CFSG.Blueprint.NativeSporadic.Co1) ≤ 2 := by
  have hCo2 : ∀ (K : Type) [Group K], K ≃* CFSG.Blueprint.NativeSporadic.Co2 →
      Finite (CFSG.ComponentClassification.OuterAutomorphisms.Outer K) ∧
      IsPGroup 2 (CFSG.ComponentClassification.OuterAutomorphisms.Outer K) ∧
      Group.IsSolvable (CFSG.ComponentClassification.OuterAutomorphisms.Outer K) := by
    intro K _ e
    have := co2_like_outer_subsingleton K e
    refine ⟨inferInstance, fun g => ⟨0, by simp [Subsingleton.elim g 1]⟩, inferInstance⟩
  obtain ⟨-, -, -, hdiv⟩ := catalog_schreier_of_inputs hCo2
  have h1 : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer
      CFSG.Blueprint.NativeSporadic.Co2) = 1 := by
    haveI := co2_like_outer_subsingleton CFSG.Blueprint.NativeSporadic.Co2 (MulEquiv.refl _)
    exact Nat.card_unique
  rw [h1] at hdiv
  exact (Nat.le_of_dvd one_pos hdiv).trans (by norm_num)

/-- The stabilizer of the vector `xz` in `GA` has order |Co2|. -/
theorem co1_ga_stabilizer_card :
    Nat.card (MulAction.stabilizer GA xz) = 42305421312000 := by
  have := xAct_pretransitive
  have horb : Nat.card (MulAction.orbit GA xz) * Nat.card (MulAction.stabilizer GA xz) =
      Nat.card GA := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup GA xz)
  have horbit : Nat.card (MulAction.orbit GA xz) = 98280 := by
    rw [MulAction.orbit_eq_univ GA xz, Nat.card_coe_set_eq, Set.ncard_univ, card_co1X_type]
  rw [horbit, card_GA_eq] at horb
  omega

theorem co1_ga_index_square (ell : ℕ) (hell : LeastProperIndex GA ell) :
    ell ^ 2 < Nat.card GA := by
  have hs := co1_ga_stabilizer_card
  refine LMMProperSubgroupSquare.least_index_square (MulAction.stabilizer GA xz) ?_ ?_ ell hell
  · intro h
    have hc : Nat.card (MulAction.stabilizer GA xz) = Nat.card GA := by
      rw [h, Subgroup.card_top]
    rw [hs, card_GA_eq] at hc
    norm_num at hc
  · rw [hs, card_GA_eq]
    norm_num

/-- Our matrix model of Co1 is isomorphic to `GA`. -/
def oldCoOneEquivGA : OldCoOne ≃* GA :=
  Co1CheckedRowSeedUnitsEquivalence.nativeToOld.symm.trans co1GAEquiv

attribute [local irreducible] oldCoOneEquivGA

theorem co1_old_index_square (ell : ℕ) (hell : LeastProperIndex OldCoOne ell) :
    ell ^ 2 < Nat.card OldCoOne := by
  have hGA := @CFSGReduction.leastProperIndex_of_mulEquiv OldCoOne GA inferInstance
    inferInstance oldCoOneEquivGA ell hell
  rw [Nat.card_congr oldCoOneEquivGA.toEquiv]
  exact co1_ga_index_square ell hGA

theorem co1_old_outer_le_two : Nat.card (Outer OldCoOne) ≤ 2 :=
  @ActualSporadicNumericalTransport.outer_card_le_two OldCoOne
    CFSG.Blueprint.NativeSporadic.Co1 inferInstance inferInstance
    Co1CheckedRowSeedUnitsEquivalence.nativeToOld.symm co1_native_outer_le_two

theorem co1_model_bounds [Finite OldCoOne] [IsSimpleGroup OldCoOne]
    (hn : ¬IsMulCommutative OldCoOne) (ell : ℕ) (hell : LeastProperIndex OldCoOne ell) :
    ell ^ 2 < Nat.card OldCoOne ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldCoOne)) :=
  ⟨co1_old_index_square ell hell,
    @ActualSporadicNumericalTransport.outer_budget_of_le_two OldCoOne inferInstance inferInstance
      inferInstance hn co1_old_outer_le_two ell hell⟩

theorem indexBounds_co1 : IndexBounds .co1 := by
  intro _ _ hn ell hell
  letI : Finite OldCoOne := inferInstanceAs (Finite ((CFSG.Index.sporadic .co1).Model))
  letI : IsSimpleGroup OldCoOne :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .co1).Model))
  exact co1_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
