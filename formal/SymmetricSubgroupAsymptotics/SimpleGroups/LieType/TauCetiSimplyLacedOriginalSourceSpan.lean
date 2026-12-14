import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalSourceImages
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoNativePositiveSourceStability
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoSignedSourceSpan
import TauCeti.Algebra.Lie.Weights.Root.Rationalization
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Uniform intrinsic coordinates and ORIGINAL source spanning for the
actual symmetric positive-definite native (t.cartanSubalgebra ht) carriers. Every target
basis, unit coefficient and first-action row is constructed internally.
The hypotheses below are structural (t.cartanSubalgebra ht) facts, not source stability,
faithfulness, recognition or characteristic restrictions. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped TensorProduct Classical
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalSourceSpan
open TauCeti LieAlgebra LieAlgebra.IsKilling
open CFSG.Models.Chevalley CFSGNormTwoRootPairing CFSGIntegerMatrixPairing
open CFSGNormTwoOriginalPositiveSources CFSGNormTwoOriginalSourceInvolution
open CFSGSerreSignedRootWeights CFSGNormTwoOriginalSourceBaseActions

private theorem mapped_baseChange_apply {I Z L : Type*}
    [AddCommGroup Z] [Module ℤ Z] [AddCommGroup L] [Module ℚ L]
    (b : Module.Basis I ℤ Z) (e : (ℚ ⊗[ℤ] Z) ≃ₗ[ℚ] L) (i : I) :
    ((b.baseChange ℚ).map e) i = e (1 ⊗ₜ[ℤ] b i) := by
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]

private theorem diagonal_transport {L : Type*} [LieRing L] [Module ℚ L]
    (h h' x x' : L) (c c' : ℚ)
    (hh : h' = h) (hx : x = x') (hc : c' = c)
    (he : ⁅h', x'⁆ = c' • x') : ⁅h, x⁆ = c • x := by
  cases hh
  cases hx
  cases hc
  exact he

private def DiagonalAt {L : Type*} [LieRing L] [Module ℚ L]
    (h x : L) (c : ℚ) : Prop := ⁅h, x⁆ = c • x

abbrev Index (t : DynkinType) := Roots (t.cartanMatrix) ⊕ Fin t.rank

def indexEquiv (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : Index t ≃ (((t.cartanSubalgebra ht)).root ⊕ ((t.lieBasis ht)).base.support) :=
  Equiv.sumCongr ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv ((t.lieBasis ht)).baseSupportEquiv

def integralBasis (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : Module.Basis (Index t) ℤ ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice :=
  (((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).rootSimpleCorootBasis ((t.lieBasis ht)).base).reindex (@indexEquiv t ht hs hd hp ho rootFinite rootDecidable).symm

theorem integralBasis_root (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Roots (t.cartanMatrix)) :
    (((@integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k) : ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice) : (t.lieAlgebra ht)) =
      (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv k).val := by
  simp only [integralBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    indexEquiv, Equiv.sumCongr_apply, Sum.map_inl,
    IsChevalleySystem.coe_rootSimpleCorootBasis_inl]

theorem integralBasis_cartan (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i : Fin t.rank) :
    (((@integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i) : ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice) : (t.lieAlgebra ht)) =
      ((t.lieBasis ht)).h i := by
  simp only [integralBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    indexEquiv, Equiv.sumCongr_apply, Sum.map_inr,
    IsChevalleySystem.coe_rootSimpleCorootBasis_inr]
  rw [((t.lieBasis ht)).coroot_eq_h']
  rfl

def rationalBasis (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : Module.Basis (Index t) ℚ (t.lieAlgebra ht) :=
  ((@integralBasis t ht hs hd hp ho rootFinite rootDecidable).baseChange ℚ).map
    ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLatticeRationalization.toLinearEquiv

theorem rationalBasis_root (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Roots (t.cartanMatrix)) : (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k) = (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv k).val := by
  refine (mapped_baseChange_apply
    (@integralBasis t ht hs hd hp ho rootFinite rootDecidable)
    (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).chevalleyLieLatticeRationalization.toLinearEquiv
    (.inl k)).trans ?_
  change ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLatticeRationalization
    (1 ⊗ₜ[ℤ] (@integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k)) = _
  rw [IsChevalleySystem.chevalleyLieLatticeRationalization_tmul, one_smul,
    integralBasis_root]

theorem rationalBasis_cartan (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i : Fin t.rank) : (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i) = ((t.lieBasis ht)).h i := by
  refine (mapped_baseChange_apply
    (@integralBasis t ht hs hd hp ho rootFinite rootDecidable)
    (TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).chevalleyLieLatticeRationalization.toLinearEquiv
    (.inr i)).trans ?_
  change ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLatticeRationalization
    (1 ⊗ₜ[ℤ] (@integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)) = _
  rw [IsChevalleySystem.chevalleyLieLatticeRationalization_tmul, one_smul,
    integralBasis_cartan]

def label (t : DynkinType) : Index t → (Fin t.rank → ℤ)
  | .inl k => k.val
  | .inr _ => 0

def basisWeight (t : DynkinType) (a : Fin t.rank) (j : Index t) : ℚ :=
  (integerPairing (t.cartanMatrix) (Pi.single a 1) (label t j) : ℚ)

private theorem native_coroot (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Fin t.rank) :
    (LieAlgebra.IsKilling.coroot (L := t.lieAlgebra ht) (H := t.cartanSubalgebra ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv (coordinateRoot (t.cartanMatrix) hd a)).val : (t.lieAlgebra ht)) =
      ((t.lieBasis ht)).h a := by
  rw [@TauCetiExceptionalCoordinateKillingRoots.indexEquiv_simple
    t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl a]
  exact congrArg (fun v : (t.cartanSubalgebra ht) => (v : (t.lieAlgebra ht))) (((t.lieBasis ht)).coroot_eq_h' a)

private theorem root_pairing_weight (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Fin t.rank) (k : Roots (t.cartanMatrix)) :
    (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv k).val
      (LieAlgebra.IsKilling.coroot (L := t.lieAlgebra ht) (H := t.cartanSubalgebra ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv (coordinateRoot (t.cartanMatrix) hd a)).val) =
        (integerPairing (t.cartanMatrix) (Pi.single a 1) k.val : ℚ) := by
  have h := ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).toHom.pairing (i := k) (j := coordinateRoot (t.cartanMatrix) hd a)
  rw [rootSystem_pairing_apply, pairing_cast] at h
  simpa only [coordinateRoot, integer_symmetric (t.cartanMatrix) hs] using h

/-- The actual intrinsic basis has the original literal (t.cartanSubalgebra ht) weights. -/
theorem basis_diagonal (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (a : Fin t.rank) (j : Index t) :
    @DiagonalAt (t.lieAlgebra ht) (inferInstance : LieRing (t.lieAlgebra ht))
      (inferInstance : Module ℚ (t.lieAlgebra ht))
      ((t.lieBasis ht).h a)
      ((@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) j)
      (basisWeight t a j) := by
  change ⁅(t.lieBasis ht).h a,
    (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) j⁆ =
      basisWeight t a j • (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) j
  cases j with
  | inl k =>
    let alpha := ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix
      hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k).val
    let beta := ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix
      hd hs hp ho rootFinite rootDecidable rfl).indexEquiv
        (coordinateRoot t.cartanMatrix hd a)).val
    exact diagonal_transport
      ((t.lieBasis ht).h a)
      (LieAlgebra.IsKilling.coroot (L := t.lieAlgebra ht) (H := t.cartanSubalgebra ht) beta : t.lieAlgebra ht)
      ((@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k))
      (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht alpha)
      (basisWeight t a (.inl k))
      (alpha (LieAlgebra.IsKilling.coroot (L := t.lieAlgebra ht) (H := t.cartanSubalgebra ht) beta))
      (@native_coroot t ht hs hd hp ho rootFinite rootDecidable a)
      (@rationalBasis_root t ht hs hd hp ho rootFinite rootDecidable k)
      (@root_pairing_weight t ht hs hd hp ho rootFinite rootDecidable a k)
      ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).toIsSl2System.lie_coroot alpha beta)
  | inr i =>
    rw [rationalBasis_cartan, ((t.lieBasis ht)).lie_h_h]
    simp only [basisWeight, label, map_zero, Int.cast_zero, zero_smul]

private def rootScale (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Positive (t.cartanMatrix)) : ℚ :=
  (Classical.choose
    (@TauCetiSimplyLacedOriginalSourceImages.source_image_unit t ht hs hd hp ho rootFinite rootDecidable k) : ℤ)

private theorem rootScale_ne_zero (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Positive (t.cartanMatrix)) : @rootScale t ht hs hd hp ho rootFinite rootDecidable k ≠ 0 := by
  have h := (Classical.choose_spec
    (@TauCetiSimplyLacedOriginalSourceImages.source_image_unit t ht hs hd hp ho rootFinite rootDecidable k)).1
  rcases h with h | h <;> simp only [rootScale, h] <;> norm_num

private theorem source_image (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Positive (t.cartanMatrix)) :
    (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source (t.cartanMatrix) hd hs hp false k).val = @rootScale t ht hs hd hp ho rootFinite rootDecidable k • (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k.val) := by
  have h := (Classical.choose_spec
    (@TauCetiSimplyLacedOriginalSourceImages.source_image_unit t ht hs hd hp ho rootFinite rootDecidable k)).2
  rw [rationalBasis_root]
  simpa only [rootScale, TauCetiSimplyLacedOriginalSourceImages.nativeVector,
    Int.cast_smul_eq_zsmul] using h

private theorem cartan_image (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (i : Fin t.rank) : (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) (.H i)) = (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i) := by
  rw [TauCetiSimplyLacedOriginalSourceImages.representation_H, rationalBasis_cartan]

def raisingRow (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] := CFSGNormTwoNativePositiveSourceStability.raising
  (t.cartanMatrix) hd hs hp (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (@rootScale t ht hs hd hp ho rootFinite rootDecidable)

def loweringRow (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] := CFSGNormTwoNativePositiveSourceStability.lowering
  (t.cartanMatrix) hd hs hp (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (@rootScale t ht hs hd hp ho rootFinite rootDecidable)

/-- Actual original positive-half first actions, with no table input. -/
theorem positive_source_tables (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] :
    (∀ i j, ⁅rootVector (t.cartanMatrix) false i, half (t.cartanMatrix) hd hs hp false j⁆ =
      Fintype.linearCombination ℚ (half (t.cartanMatrix) hd hs hp false)
        (@raisingRow t ht hs hd hp ho rootFinite rootDecidable i j)) ∧
    (∀ i j, 0 < halfHeight (t.cartanMatrix) j → ⁅oppositeVector (t.cartanMatrix) false i, half (t.cartanMatrix) hd hs hp false j⁆ =
      Fintype.linearCombination ℚ (half (t.cartanMatrix) hd hs hp false)
        (@loweringRow t ht hs hd hp ho rootFinite rootDecidable i j)) := by
  apply CFSGNormTwoNativePositiveSourceStability.positive_source_tables
    (t.cartanMatrix) hd hs hp ho (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (@rootScale t ht hs hd hp ho rootFinite rootDecidable)
    (@rootScale_ne_zero t ht hs hd hp ho rootFinite rootDecidable) (@cartan_image t ht hs hd hp ho rootFinite rootDecidable)
    (@source_image t ht hs hd hp ho rootFinite rootDecidable)
  intro a j
  rw [TauCetiSimplyLacedOriginalSourceImages.representation_H]
  have hh := @basis_diagonal t ht hs hd hp ho rootFinite rootDecidable a j
  change ⁅(t.lieBasis ht).h a,
    (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) j⁆ =
      basisWeight t a j • (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) j at hh
  cases j with
  | inl k =>
    change ⁅(t.lieBasis ht).h a,
      (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k)⁆ =
        (integerPairing t.cartanMatrix (Pi.single a 1) k.val : ℚ) •
          (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inl k)
    simpa only [basisWeight,label] using hh
  | inr i =>
    change ⁅(t.lieBasis ht).h a,
      (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)⁆ =
        (integerPairing t.cartanMatrix (Pi.single a 1) 0 : ℚ) •
          (@rationalBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr i)
    simpa only [basisWeight,label] using hh

theorem signed_source_tables (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) :
    (∀ i j, ⁅rootVector (t.cartanMatrix) neg i, half (t.cartanMatrix) hd hs hp neg j⁆ =
      Fintype.linearCombination ℚ (half (t.cartanMatrix) hd hs hp neg)
        (@raisingRow t ht hs hd hp ho rootFinite rootDecidable i j)) ∧
    (∀ i j, 0 < halfHeight (t.cartanMatrix) j → ⁅oppositeVector (t.cartanMatrix) neg i, half (t.cartanMatrix) hd hs hp neg j⁆ =
      Fintype.linearCombination ℚ (half (t.cartanMatrix) hd hs hp neg)
        (@loweringRow t ht hs hd hp ho rootFinite rootDecidable i j)) := by
  have h := @positive_source_tables t ht hs hd hp ho rootFinite rootDecidable
  cases neg
  · exact h
  · constructor
    · intro i j
      exact action_identity_transport (t.cartanMatrix) hd hs hp false false i j _ (h.1 i j)
    · intro i j hj
      exact action_identity_transport (t.cartanMatrix) hd hs hp true false i j _ (h.2 i j hj)

/-- The ORIGINAL rational Serre source is spanned by its actual finite
signed source family, not merely mapped onto the native image. -/
theorem span_eq_top (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] :
    Submodule.span ℚ (Set.range (CFSGNormTwoSignedSourceSpan.rationalFamily (t.cartanMatrix) hd hs hp)) = ⊤ :=
  CFSGNormTwoSignedSourceSpan.span_eq_top (t.cartanMatrix) hd hs hp
    (@raisingRow t ht hs hd hp ho rootFinite rootDecidable) (@loweringRow t ht hs hd hp ho rootFinite rootDecidable)
    (@signed_source_tables t ht hs hd hp ho rootFinite rootDecidable)

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalSourceSpan
