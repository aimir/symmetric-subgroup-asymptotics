import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedCanonicalGeckEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreQuadraticCanonicalTransport
import CFSG.LieType.Chevalley.AdjointCenter

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalAdjointGroup
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGNormTwoGeckIntegralRealization CFSGSerreQuadraticMatrix
variable (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)]
    (tag : CFSG.Blueprint.Chevalley.Tag)
    (matchData : CFSG.TauCetiBridge.GeckMatch tag t ht)

def canonicalEquivAdjoint (K : Type) [Field K] :
    canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K ≃* CFSG.Blueprint.Chevalley.adjointGroup tag K := by
  let e : CFSG.Blueprint.Chevalley.adjointGroup tag K ≃*
      CFSG.TauCetiBridge.geckElementary t ht K :=
    ((matchData.toGeck K).subgroupMap (CFSG.Blueprint.Chevalley.adjointGroup tag K)).trans
      (MulEquiv.subgroupCongr (matchData.map_toGeck_adjointGroup K))
  exact (TauCetiSimplyLacedCanonicalGeckEquivalence.canonicalEquivGeck t ht hs hd hp ho K).trans e.symm

include ht tag matchData in
theorem canonical_center_eq_bot (K : Type) [Field K] [Finite K] :
    Subgroup.center (canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z hz
  let e := canonicalEquivAdjoint t ht hs hd hp ho tag matchData K
  have he : e z ∈ Subgroup.center (CFSG.Blueprint.Chevalley.adjointGroup tag K) :=
    CFSGSimpleProjectiveDescent.map_mem_center e.toMonoidHom e.surjective z hz
  rw [CFSG.LieType.Chevalley.center_adjointGroup_eq_bot] at he
  exact e.injective (he.trans (map_one e.toMonoidHom).symm)

include ht tag matchData in
theorem canonical_action_injective (K : Type) [Field K] [Finite K] :
    Function.Injective (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)) := by
  apply (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)).ker_eq_bot_iff.mp
  exact le_antisymm
    ((TauCetiSimplyLacedOriginalCanonicalProjective.canonical_kernel_central t hs hd hp ho K).trans
      (le_of_eq (canonical_center_eq_bot t ht hs hd hp ho tag matchData K))) bot_le

private def actionRangeEquiv (K : Type) [Field K] [Finite K] :
    canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K ≃* (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)).range :=
  MulEquiv.ofBijective (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)).rangeRestrict
    ⟨fun x y h => canonical_action_injective t ht hs hd hp ho tag matchData K (congrArg Subtype.val h),
      (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)).rangeRestrict_surjective⟩

private def originalActionRangeEquiv (K : Type) [Field K] :
    Model (t.cartanMatrix) K ≃* (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)).range :=
  (TauCetiSimplyLacedOriginalCanonicalProjective.originalImageEquiv t ht hs hd hp ho K).trans
    (MulEquiv.subgroupCongr (canonical_action_ranges_eq (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K)))

def originalEquivCanonical (K : Type) [Field K] [Finite K] :
    Model (t.cartanMatrix) K ≃* canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K :=
  (originalActionRangeEquiv t ht hs hd hp ho K).trans (actionRangeEquiv t ht hs hd hp ho tag matchData K).symm

theorem originalEquivCanonical_action (K : Type) [Field K] [Finite K]
    (g : Model (t.cartanMatrix) K) :
    canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K) (originalEquivCanonical t ht hs hd hp ho tag matchData K g) =
      imageRepresentation (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K g :=
  congrArg Subtype.val ((actionRangeEquiv t ht hs hd hp ho tag matchData K).apply_symm_apply
    (originalActionRangeEquiv t ht hs hd hp ho K g))

def originalEquivAdjoint (K : Type) [Field K] [Finite K] :
    Model (t.cartanMatrix) K ≃* CFSG.Blueprint.Chevalley.adjointGroup tag K :=
  (originalEquivCanonical t ht hs hd hp ho tag matchData K).trans (canonicalEquivAdjoint t ht hs hd hp ho tag matchData K)

def adjointRoot (K : Type) [Field K] (neg : Bool) (i : Fin t.rank) (c : K) :
    CFSG.Blueprint.Chevalley.adjointGroup tag K :=
  ⟨if neg then CFSG.Blueprint.Chevalley.yUnit tag K (matchData.node i) c
      else CFSG.Blueprint.Chevalley.xUnit tag K (matchData.node i) c, by
    cases neg
    · exact CFSG.Blueprint.Chevalley.xUnit_mem_adjointGroup _ _
    · exact CFSG.Blueprint.Chevalley.yUnit_mem_adjointGroup _ _⟩

theorem originalEquivCanonical_root (K : Type) [Field K] [Finite K]
    (neg : Bool) (i : Fin t.rank) (c : K) :
    originalEquivCanonical t ht hs hd hp ho tag matchData K
      (CFSGSerreModelRootGeneration.modelRoot (t.cartanMatrix) K neg i c) =
      canonicalElementaryRoot (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K neg i c := by
  apply canonical_action_injective t ht hs hd hp ho tag matchData K
  exact (originalEquivCanonical_action t ht hs hd hp ho tag matchData K _).trans
    (CFSGSerreQuadraticMatrix.source_root_action_eq_elementary (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K
      (canonicalRoot (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) (canonicalRoot_val (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) (canonicalRoot_inv_val (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K)
      (TauCetiSimplyLacedOriginalCanonicalProjective.data_fourth t hs hd hp ho K) neg i c)

set_option maxHeartbeats 2000000 in
private theorem canonical_toGeck (K : Type) [Field K]
    (g : canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) :
    matchData.toGeck K (canonicalEquivAdjoint t ht hs hd hp ho tag matchData K g).val =
      TauCetiQuadraticGeckRootComparison.ambientEquiv
        (TauCetiSimplyLacedCanonicalGeckEquivalence.coordinateEquiv t ht hs hd hp ho) K g.val := by
  exact (matchData.toGeck K).apply_symm_apply _

theorem canonicalEquivAdjoint_root (K : Type) [Field K]
    (neg : Bool) (i : Fin t.rank) (c : K) :
    canonicalEquivAdjoint t ht hs hd hp ho tag matchData K (canonicalElementaryRoot (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K neg i c) =
      adjointRoot t ht tag matchData K neg i c := by
  apply Subtype.ext
  apply (matchData.toGeck K).injective
  have hr := (congrArg
    (TauCetiQuadraticGeckRootComparison.ambientEquiv
      (TauCetiSimplyLacedCanonicalGeckEquivalence.coordinateEquiv t ht hs hd hp ho) K)
    (canonicalRoot_transportSource
      (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq t hs hd hp ho)
      (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) K neg i c)).trans
        (TauCetiQuadraticGeckRootComparison.ambientEquiv_root (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho))
          (TauCetiSimplyLacedCanonicalGeckEquivalence.coordinateEquiv t ht hs hd hp ho)
          (TauCetiSimplyLacedCanonicalGeckEquivalence.root_matrix t ht hs hd hp ho) K neg i c)
  have hm : matchData.toGeck K (adjointRoot t ht tag matchData K neg i c).val =
      (t.geckRootSubgroupPoints ht (if neg then Sum.inr i else Sum.inl i) K
        (Multiplicative.ofAdd c) : Matrix.GeneralLinearGroup (Fin (t.geckDim ht)) K) := by
    cases neg
    · exact matchData.toGeck_xUnit K i c
    · exact matchData.toGeck_yUnit K i c
  exact (canonical_toGeck t ht hs hd hp ho tag matchData K _).trans (hr.trans hm.symm)

theorem originalEquivAdjoint_root (K : Type) [Field K] [Finite K]
    (neg : Bool) (i : Fin t.rank) (c : K) :
    originalEquivAdjoint t ht hs hd hp ho tag matchData K
      (CFSGSerreModelRootGeneration.modelRoot (t.cartanMatrix) K neg i c) =
      adjointRoot t ht tag matchData K neg i c :=
  (congrArg (canonicalEquivAdjoint t ht hs hd hp ho tag matchData K)
    (originalEquivCanonical_root t ht hs hd hp ho tag matchData K neg i c)).trans
      (canonicalEquivAdjoint_root t ht hs hd hp ho tag matchData K neg i c)

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalAdjointGroup
