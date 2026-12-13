import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueBoundedSharpOriginalBlocks
import SymmetricSubgroupAsymptotics.GroupTheory.BoundedSharpJankoTwoHeisenbergSingerCompleteCFSG
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueSmallDegreeModels
import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomOddOrderBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyPublished2018PermutationBundle

/-! Internal bounded-sharp assembly for the actual extended classification target.
The proof reuses the literal original action, residual structures, failed-half
witnesses, all tag guards, and checked finite prime certificates. Only the
classification funnels and the odd-order backend change. The raw Y443 branch
is excluded by degree before entering any old-model residual. This module does
not construct Classification or add it as a public T1 assumption. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpTenClosedYExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpTenClosedYExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open PrimitiveSocleYSectionOrdinaryTail
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4≤n) (hhi : n≤21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpTenClosedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · exact Or.inr (Or.inl (refine_primitive J hhi hp))
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpTenClosedYExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpMathieuAndJFourExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpTenClosedYExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpMathieuAndJFourExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpLargePrimePairsExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpLargePrimePairsExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleLargePrimePairBoundedSharp (LargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew⟩ := h
  by_cases hs : LargePrimePairTag s
  · have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_model
      D hclass (by simpa only [Nat.card_fin] using! hhi) s hs e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hs⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpMathieuAndJFourExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpLargePrimePairsExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpMonsterExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMonsterExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleLargePrimePairBoundedSharp (LargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpLargePrimePairsExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · exact Or.inr (Or.inl (refine_primitive J hhi hp))
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpMonsterExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleRuPrimeThirteenBoundedSharp
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleRuPrimeThirteenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

-- The checked Co3 installer uses this same opacity boundary: this file
-- transports group data, so array decoding must not enter group-instance
-- comparison. These remain the original literal definitions.
attribute [local irreducible] CFSG.Models.MatrixData.matrix
  CFSG.Models.MatrixData.generators CFSG.Models.MatrixGroups.Ru.rows1
  CFSG.Models.MatrixGroups.Ru.rows2

private theorem noncommutative_transport {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hn : ¬IsMulCommutative A) : ¬IsMulCommutative B := by
  intro hc
  apply hn
  apply IsMulCommutative.of_comm
  intro a b
  apply e.injective
  rw [map_mul,map_mul]
  exact hc.is_comm.comm (e a) (e b)

private theorem pair_head_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (hpair : CFSGGeneration.TwoGenerated B) : MarkedC4.genRank A ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm hpair
  exact (MarkedC4.genRank_le hS).trans hcard

theorem genRank_le_sharpFloor_of_ru
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : Nat.card X ≤ 21)
    (e : D.Simple ≃* CFSG.Models.MatrixGroups.Ru.Model) :
    MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  have hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Ru.Model :=
    @noncommutative_transport D.Simple CFSG.Models.MatrixGroups.Ru.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.Ru.Model) e D.noncommutative
  have hd : 13 ∣ Nat.card D.Simple := by
    rw [Nat.card_congr e.toEquiv]
    exact CFSGRuSelectedProductPrimeThirteen.thirteen_dvd_card hn
  have hhead : MarkedC4.genRank D.Simple ≤ 2 :=
    @pair_head_transport D.Simple CFSG.Models.MatrixGroups.Ru.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.Ru.Model) e CFSGGeneration.ru_twoGenerated
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_prime
    D hclass hhi 13 (by decide) (by decide) hd hhead
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleRuPrimeThirteenBoundedSharp

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpRuPrimeThirteenExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpRuPrimeThirteenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleRuPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpMonsterExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster⟩ := h
  by_cases hs : s=.ru
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleRuPrimeThirteenBoundedSharp.genRank_le_sharpFloor_of_ru
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,(fun hx => hx.elim hlarge hs),hmonster⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpMonsterExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpRuPrimeThirteenExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleSuzPrimeThirteenBoundedSharp
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

-- The checked Co3 installer uses this same opacity boundary: this file
-- transports group data, so array decoding must not enter group-instance
-- comparison. These remain the original literal definitions.
attribute [local irreducible] CFSG.Models.MatrixData.matrix
  CFSG.Models.MatrixData.generators CFSG.Models.MatrixGroups.Suz.rows1
  CFSG.Models.MatrixGroups.Suz.rows2

private theorem noncommutative_transport {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hn : ¬IsMulCommutative A) : ¬IsMulCommutative B := by
  intro hc
  apply hn
  apply IsMulCommutative.of_comm
  intro a b
  apply e.injective
  rw [map_mul,map_mul]
  exact hc.is_comm.comm (e a) (e b)

private theorem pair_head_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (hpair : CFSGGeneration.TwoGenerated B) : MarkedC4.genRank A ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm hpair
  exact (MarkedC4.genRank_le hS).trans hcard

theorem genRank_le_sharpFloor_of_suz
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : Nat.card X ≤ 21)
    (e : D.Simple ≃* CFSG.Models.MatrixGroups.Suz.Model) :
    MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  have hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Suz.Model :=
    @noncommutative_transport D.Simple CFSG.Models.MatrixGroups.Suz.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.Suz.Model) e D.noncommutative
  have hd : 13 ∣ Nat.card D.Simple := by
    rw [Nat.card_congr e.toEquiv]
    exact CFSGSuzSelectedProductPrimeThirteen.thirteen_dvd_card hn
  have hhead : MarkedC4.genRank D.Simple ≤ 2 :=
    @pair_head_transport D.Simple CFSG.Models.MatrixGroups.Suz.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.Suz.Model) e CFSGGeneration.suz_twoGenerated
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_prime
    D hclass hhi 13 (by decide) (by decide) hd hhead
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleSuzPrimeThirteenBoundedSharp

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpSuzPrimeThirteenExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpSuzPrimeThirteenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpRuPrimeThirteenExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster⟩ := h
  by_cases hs : s=.suz
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleSuzPrimeThirteenBoundedSharp.genRank_le_sharpFloor_of_suz
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,(fun hx => hx.elim hlarge hs),hmonster⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpRuPrimeThirteenExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpSuzPrimeThirteenExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpSuzPrimeThirteenExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · exact Or.inr (Or.inl (refine_primitive J hhi hp))
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleJankoOnePrimeNineteenBoundedSharp
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleJankoOnePrimeNineteenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

 theorem genRank_le_sharpFloor_of_jankoOne
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : Nat.card X ≤ 21)
    (e : D.Simple ≃* CFSG.Models.Presentations.J1.Model) :
    MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm CFSGGeneration.j1_twoGenerated
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_prime
    D hclass hhi 19 (by decide) (by decide) (simple_nineteen_dvd D e)
      ((MarkedC4.genRank_le hS).trans hcard)
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleJankoOnePrimeNineteenBoundedSharp

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpJankoOnePrimeNineteenExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpJankoOnePrimeNineteenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3⟩ := h
  by_cases hs : s=.j1
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleJankoOnePrimeNineteenBoundedSharp.genRank_le_sharpFloor_of_jankoOne
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hs⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoThreePrimeTwentyThreeExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpJankoOnePrimeNineteenExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleHNPrimeElevenBoundedSharp
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleHNPrimeElevenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

attribute [local irreducible] CFSG.Models.MatrixData.matrix
  CFSG.Models.MatrixData.generators CFSG.Models.MatrixGroups.HN.rows1
  CFSG.Models.MatrixGroups.HN.rows2

private theorem pair_head_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (hpair : CFSGGeneration.TwoGenerated B) : MarkedC4.genRank A ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm hpair
  exact (MarkedC4.genRank_le hS).trans hcard

set_option maxRecDepth 4096 in
theorem genRank_le_sharpFloor_of_hn
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : Nat.card X ≤ 21)
    (e : D.Simple ≃* CFSG.Models.MatrixGroups.HN.Model) :
    MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  have hhead : MarkedC4.genRank D.Simple ≤ 2 :=
    @pair_head_transport D.Simple CFSG.Models.MatrixGroups.HN.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.HN.Model) e CFSGGeneration.hn_twoGenerated
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_prime
    D hclass hhi 11 (by decide) (by decide) (simple_eleven_dvd D e) hhead
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleHNPrimeElevenBoundedSharp

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpHNPrimeElevenExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpHNPrimeElevenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpJankoOnePrimeNineteenExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1⟩ := h
  by_cases hs : s=.hn
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleHNPrimeElevenBoundedSharp.genRank_le_sharpFloor_of_hn
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hs⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpJankoOnePrimeNineteenExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpHNPrimeElevenExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleThPrimeNineteenBoundedSharp
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleThPrimeNineteenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

attribute [local irreducible] CFSG.Models.MatrixData.matrix
  CFSG.Models.MatrixData.generators CFSG.Models.MatrixGroups.Th.rows1
  CFSG.Models.MatrixGroups.Th.rows2

private theorem pair_head_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (hpair : CFSGGeneration.TwoGenerated B) : MarkedC4.genRank A ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm hpair
  exact (MarkedC4.genRank_le hS).trans hcard

set_option maxRecDepth 4096 in
theorem genRank_le_sharpFloor_of_th
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : Nat.card X ≤ 21)
    (e : D.Simple ≃* CFSG.Models.MatrixGroups.Th.Model) :
    MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  have hhead : MarkedC4.genRank D.Simple ≤ 2 :=
    @pair_head_transport D.Simple CFSG.Models.MatrixGroups.Th.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.Th.Model) e CFSGGeneration.th_twoGenerated
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_prime
    D hclass hhi 19 (by decide) (by decide) (simple_nineteen_dvd D e) hhead
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleThPrimeNineteenBoundedSharp

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpThPrimeNineteenExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpThPrimeNineteenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpHNPrimeElevenExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn⟩ := h
  by_cases hs : s=.th
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleThPrimeNineteenBoundedSharp.genRank_le_sharpFloor_of_th
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hs⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpHNPrimeElevenExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpThPrimeNineteenExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleONPrimeElevenBoundedSharp
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleONPrimeElevenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

attribute [local irreducible] CFSG.Models.MatrixData.matrix
  CFSG.Models.MatrixData.generators CFSG.Models.MatrixGroups.ON.rows1
  CFSG.Models.MatrixGroups.ON.rows2

private theorem pair_head_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (hpair : CFSGGeneration.TwoGenerated B) : MarkedC4.genRank A ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm hpair
  exact (MarkedC4.genRank_le hS).trans hcard

set_option maxRecDepth 4096 in
theorem genRank_le_sharpFloor_of_onan
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : Nat.card X ≤ 21)
    (e : D.Simple ≃* CFSG.Models.MatrixGroups.ON.Model) :
    MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  have hhead : MarkedC4.genRank D.Simple ≤ 2 :=
    @pair_head_transport D.Simple CFSG.Models.MatrixGroups.ON.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.ON.Model) e CFSGGeneration.onan_twoGenerated
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleLargePrimePairBoundedSharp.genRank_le_sharpFloor_of_prime
    D hclass hhi 11 (by decide) (by decide) (simple_eleven_dvd D e) hhead
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleONPrimeElevenBoundedSharp

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpLyONExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpLyONExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpThPrimeNineteenExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hth⟩ := h
  by_cases hl : s=.ly
  · subst s
    exact (PrimitiveSocleLyPrimeSixtySevenExclusion.not_ly_of_degree_le_twentyOne
      D (by simpa only [Nat.card_fin] using! hhi) e).elim
  by_cases ho : s=.onan
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleONPrimeElevenBoundedSharp.genRank_le_sharpFloor_of_onan
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hth,hl,ho⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpThPrimeNineteenExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpLyONExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoOnePrimeElevenExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpCoOnePrimeElevenExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem refine_primitive (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hhi : n ≤ 21)
    (h : _root_.SymmetricSubgroupAsymptotics.BoundedSharpLyONExcludedActualResidual.PrimitiveSporadicResidual J) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ PrimitiveSporadicResidual J := by
  obtain ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hth,hly,hon⟩ := h
  by_cases hs : s=.co1
  · subst s
    have hg := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.PrimitiveSocleCoOnePrimeElevenBoundedSharp.genRank_le_sharpFloor_of_coOne
      D hclass (by simpa only [Nat.card_fin] using! hhi) e
    exact Or.inl (by simpa only [Nat.card_fin] using! hg)
  · exact Or.inr ⟨hp,D,s,⟨e⟩,hglobal,hY,hnew,hlarge,hmonster,hco3,hj1,hhn,hth,hly,hon,hs⟩

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpLyONExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · rcases refine_primitive J hclass hhi hp with hpaid | hres
    · exact Or.inl hpaid
    · exact Or.inr (Or.inl hres)
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoOnePrimeElevenExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoTwoPrimeTwentyThreeExcludedActualResidual
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpCoTwoPrimeTwentyThreeExcludedActualResidual
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem genRank_le_sharpFloor_or_actual_residual
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n ∨ ActualResidual J := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoOnePrimeElevenExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hp | hb
  · exact Or.inl hpaid
  · exact Or.inr (Or.inl (refine_primitive J hhi hp))
  · exact Or.inr (Or.inr (refine_original_nonaffine J hb))
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoTwoPrimeTwentyThreeExcludedActualResidual

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpJankoTwoHeisenbergSingerCompleteCFSG
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpJankoTwoHeisenbergSingerCompleteCFSG
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleYSectionOrdinaryTail _root_.SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpCoTwoTopRefinement
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpMathieuAndJFourExcludedActualResidual (NewlyExcluded)
open _root_.SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp (ExpandedLargePrimePairTag)
open _root_.SymmetricSubgroupAsymptotics.BoundedSharpCoTwoPrimeTwentyThreeExcludedActualResidual
variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))

theorem genRank_le_sharpFloor
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    MarkedC4.genRank J ≤ sharpFloor n := by
  rcases _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpCoTwoPrimeTwentyThreeExcludedActualResidual.genRank_le_sharpFloor_or_actual_residual
    J hclass hlo hhi ht with hpaid | hbad
  · exact hpaid
  · exact False.elim (not_actual_residual J hhi hbad)

theorem exists_generating_finset
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hlo : 4 ≤ n) (hhi : n ≤ 21)
    (ht : MulAction.IsPretransitive J (Fin n)) :
    ∃ U : Finset J,Subgroup.closure (U : Set J)=⊤ ∧ U.card ≤ sharpFloor n := by
  obtain ⟨U,hcard,hgen⟩ := MarkedC4.genRank_spec (G := J)
  exact ⟨U,hgen,hcard.le.trans (genRank_le_sharpFloor J hclass hlo hhi ht)⟩
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpJankoTwoHeisenbergSingerCompleteCFSG

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp

theorem boundedSharp_proved (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    TraceyPublished2018BoundedSharpPermutationInput := by
  intro n hlo hhi J ht
  exact _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp.BoundedSharpJankoTwoHeisenbergSingerCompleteCFSG.exists_generating_finset
    J hclass hlo (by omega) ht

def inputBundle_of_coarse (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (hTracey : TraceyPermutationGeneratorInput) : TraceyPublished2018PermutationInputBundle where
  coarse := hTracey
  boundedSharp := boundedSharp_proved hclass

theorem mcIverNeumann_of_coarse (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (hTracey : TraceyPermutationGeneratorInput) : McIverNeumannPermutationGeneratorBound :=
  (inputBundle_of_coarse hclass hTracey).mcIverNeumann

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueBoundedSharp
