import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalCanonicalProjective
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TauCetiQuadraticGeckRootComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiExceptionalCoordinateGeckEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckRationalWeylCollecting
import CFSG.Adapters.TauCetiExceptional.GeckAssembly

/-! Uniform actual old-source/canonical/native Geck group connector.
The coordinate permutation is constructed from the SAME original
integer roots and the native pinned root datum. Every root-point identity
is derived from the genuine rational matrix reindexing and integral
divided powers. (t.cartanMatrix) final Axiom connector consumes genuine GeckMatch data;
the E6/E7/E8 installers supply that data explicitly, not as a classifier
or quantitative assumption. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedCanonicalGeckEquivalence
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGNormTwoGeckIntegralRealization CFSGSerreQuadraticMatrix
open CFSGNormTwoGeckRationalAdjointStrings CFSGNormTwoGeckRationalWeylCollecting

private theorem canonical_group_transport {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    {I : Type} [Fintype I] [DecidableEq I] (h : A = B) (M : Data A I)
    (K : Type) [Field K] :
    canonicalElementaryGroup (transportSource h M) K = canonicalElementaryGroup M K := by
  cases h
  rfl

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

private def roots := @TauCetiExceptionalCoordinateGeckEquivalence.rootEquiv t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl
private def supports (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0) :
    (coordinateBase t.cartanMatrix hd hs hp ho).support ≃ (t.rationalBase ht).support :=
  @TauCetiExceptionalCoordinateGeckEquivalence.supportEquiv
    t ht t.cartanMatrix hd hs hp ho

def coordinateEquiv : ((coordinateBase (t.cartanMatrix) hd hs hp ho).support ⊕ Roots (t.cartanMatrix)) ≃ t.GeckIndex ht := RootPairing.Equiv.geckIndexEquiv (@roots t ht hs hd hp ho rootFinite rootDecidable) (@supports t ht hs hd hp ho)

private theorem supports_numbered (i : Fin t.rank) : (@supports t ht hs hd hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) = t.simpleSupportEquiv ht i := by
  change (t.simpleSupportEquiv ht)
    ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho).symm (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho i)) = _
  rw [Equiv.symm_apply_apply]

private theorem support_compatible (i : (coordinateBase (t.cartanMatrix) hd hs hp ho).support) : ((@supports t ht hs hd hp ho) i : Fin t.numRoots) = (@roots t ht hs hd hp ho rootFinite rootDecidable).indexEquiv i :=
  @TauCetiExceptionalCoordinateGeckEquivalence.support_compatible t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl i

theorem root_matrix (neg : Bool) (i : Fin t.rank) (x y : (coordinateBase (t.cartanMatrix) hd hs hp ho).support ⊕ Roots (t.cartanMatrix)) :
    (((t.lieBasis ht).rootGenerator (if neg then Sum.inr i else Sum.inl i) :
      Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ) ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y)) =
        fieldRoot (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) ℚ neg i x y := by
  cases neg
  · change ((t.lieBasis ht).e i : Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ) ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y) = _
    rw [DynkinType.coe_lieBasis_e, rational_E_eq]
    have he := RootPairing.Equiv.reindex_geckIndexEquiv_e (@roots t ht hs hd hp ho rootFinite rootDecidable) (@supports t ht hs hd hp ho) (support_compatible t ht hs hd hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)
    have hx := congrArg (fun M : Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ => M ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y)) he
    have hx' : RootPairing.GeckConstruction.e ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) x y =
        RootPairing.GeckConstruction.e ((@supports t ht hs hd hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)) ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y) := by
      simpa only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, coordinateEquiv,
        Equiv.symm_apply_apply] using hx
    rw [supports_numbered] at hx'
    exact hx'.symm
  · change ((t.lieBasis ht).f i : Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ) ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y) = _
    rw [DynkinType.coe_lieBasis_f, rational_F_eq]
    have he := RootPairing.Equiv.reindex_geckIndexEquiv_f (@roots t ht hs hd hp ho rootFinite rootDecidable) (@supports t ht hs hd hp ho) (support_compatible t ht hs hd hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)
    have hx := congrArg (fun M : Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ => M ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y)) he
    have hx' : RootPairing.GeckConstruction.f ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i) x y =
        RootPairing.GeckConstruction.f ((@supports t ht hs hd hp ho) ((coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) i)) ((coordinateEquiv t ht hs hd hp ho) x) ((coordinateEquiv t ht hs hd hp ho) y) := by
      simpa only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, coordinateEquiv,
        Equiv.symm_apply_apply] using hx
    rw [supports_numbered] at hx'
    exact hx'.symm

def canonicalEquivGeck (K : Type) [Field K] :
    canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K ≃* CFSG.TauCetiBridge.geckElementary t ht K :=
  (MulEquiv.subgroupCongr
    (canonical_group_transport
      (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq t hs hd hp ho) (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) K)).trans
    (TauCetiQuadraticGeckRootComparison.canonicalEquivGeck (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) (coordinateEquiv t ht hs hd hp ho)
      (root_matrix t ht hs hd hp ho) K)

/-- This reaches the ACTUAL native pinned Geck elementary carrier in
every field. No comparison by Dynkin name is used. -/
def originalProjectiveEquivGeck (K : Type) [Field K] :
    Projective (t.cartanMatrix) K ≃* (CFSG.TauCetiBridge.geckElementary t ht K ⧸
      Subgroup.center (CFSG.TauCetiBridge.geckElementary t ht K)) :=
  (TauCetiSimplyLacedOriginalCanonicalProjective.projectiveEquivCanonical t ht hs hd hp ho K).trans
    (CFSGCenterQuotientEquiv.equiv (canonicalEquivGeck t ht hs hd hp ho K))

/-- Internal connector for actual root-point matching data. In the
closed exceptional consumers the E6/E7 data are constructed from pinned
coroot formulas and E8 is the upstream proved geckMatchE8. -/
def originalProjectiveEquivAxiom (tag : CFSG.Blueprint.Chevalley.Tag)
    (matchData : CFSG.TauCetiBridge.GeckMatch tag t ht) (K : Type) [Field K] :
    Projective (t.cartanMatrix) K ≃* CFSG.Blueprint.AdjointQuotient tag K := by
  let e : CFSG.Blueprint.Chevalley.adjointGroup tag K ≃*
      CFSG.TauCetiBridge.geckElementary t ht K :=
    ((matchData.toGeck K).subgroupMap (CFSG.Blueprint.Chevalley.adjointGroup tag K)).trans
      (MulEquiv.subgroupCongr (matchData.map_toGeck_adjointGroup K))
  exact (originalProjectiveEquivGeck t ht hs hd hp ho K).trans
    (CFSGCenterQuotientEquiv.equiv e.symm)

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedCanonicalGeckEquivalence
