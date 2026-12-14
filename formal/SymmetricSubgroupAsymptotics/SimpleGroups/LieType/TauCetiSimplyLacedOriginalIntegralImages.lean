import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalSourceSpan
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoOriginalSourceSignedImage
import TauCeti.Algebra.Lie.Weights.Root.KostantStability
import Mathlib.Algebra.Ring.Commute

/-! The two ORIGINAL signed source halves and the entire original integral
lattice map into the SAME actual native Chevalley lattice, uniformly for
the symmetric positive-definite native (t.cartanSubalgebra ht) carriers. The lattice is
intrinsic, so this statement does not discard the (t.cartanSubalgebra ht) lattice at bad
primes. No source faithfulness or image-recognition premise is used. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalIntegralImages
open TauCeti LieAlgebra LieAlgebra.IsKilling
open CFSG.Models.Chevalley CFSGNormTwoRootPairing CFSGIntegerMatrixPairing
open CFSGNormTwoOriginalPositiveSources CFSGSerreLocalNilpotence CFSGSerreDiagram

private theorem neg_mul_unit (s e : ℤ) (hs : s = 1 ∨ s = -1)
    (he : e = 1 ∨ e = -1) : -(s * e) = 1 ∨ -(s * e) = -1 := by
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

private theorem negative_image_from_involution {L : Type*} [AddCommGroup L]
    (omega : L →+ L) (u v r r' : L) (s e : ℤ)
    (hs : s * s = 1) (hu : u = e • r) (hv : omega u = s • v)
    (hr : omega r = -r') : v = -(s * e) • r' := by
  have h : omega u = e • (-r') := by rw [hu, map_zsmul, hr]
  calc
    v = s • (s • v) := by rw [smul_smul, hs, one_zsmul]
    _ = s • (e • (-r')) := by rw [←hv, h]
    _ = -(s * e) • r' := by rw [smul_smul, smul_neg, neg_smul]

def oppositeRoot (t : DynkinType) (k : Roots (t.cartanMatrix)) : Roots (t.cartanMatrix) :=
  ⟨-k.val, by simp only [map_neg, LinearMap.neg_apply, neg_neg, k.property]⟩

theorem oppositeRoot_involutive (t : DynkinType) (k : Roots (t.cartanMatrix)) : oppositeRoot t (oppositeRoot t k) = k := by
  apply Subtype.ext
  exact neg_neg k.val

private theorem root_opposite (t : DynkinType) (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hp : (rationalMatrix t.cartanMatrix).PosDef) (k : Roots (t.cartanMatrix)) :
    (rootPairing (t.cartanMatrix) hs hp).root (oppositeRoot t k) = -(rootPairing (t.cartanMatrix) hs hp).root k := by
  ext a
  change ((-k.val) a : ℚ) = -((k.val a : ℤ) : ℚ)
  simp only [Pi.neg_apply, Int.cast_neg]

theorem native_opposite (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Roots (t.cartanMatrix)) :
    (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv (oppositeRoot t k)).val = -(((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv k).val := by
  have h := congrArg ((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).toHom.weightMap (root_opposite t hs hp k)
  rw [map_neg, RootPairing.Hom.root_weightMap_apply,
    RootPairing.Hom.root_weightMap_apply] at h
  ext a
  exact congrArg (fun v : Module.Dual ℚ (t.cartanSubalgebra ht) => v a) h

private theorem root_involution (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix) (neg : Bool) (i : Fin t.rank) :
    t.chevalleyInvolution ht ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) neg i)) =
      -(TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) (!neg) i) := by
  cases neg
  · change t.chevalleyInvolution ht ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) (.E i))) =
      -(TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) (.F i))
    rw [TauCetiSimplyLacedOriginalSourceImages.representation_E,
      TauCetiSimplyLacedOriginalSourceImages.representation_F]
    exact t.chevalleyInvolution_lieBasis_e ht i
  · change t.chevalleyInvolution ht ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) (.F i))) =
      -(TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) (.E i))
    rw [TauCetiSimplyLacedOriginalSourceImages.representation_F,
      TauCetiSimplyLacedOriginalSourceImages.representation_E]
    exact t.chevalleyInvolution_lieBasis_f ht i

theorem negative_source_image_unit (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (k : Positive (t.cartanMatrix)) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source (t.cartanMatrix) hd hs hp true k).val =
        epsilon • (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv (oppositeRoot t k.val)).val := by
  obtain ⟨epsilon, hepsilon, he⟩ :=
    @TauCetiSimplyLacedOriginalSourceImages.source_image_unit t ht hs hd hp ho rootFinite rootDecidable k
  let sign : ℤ := (-1 : ℤ) ^ rootHeight (t.cartanMatrix) k
  have hsign : sign = 1 ∨ sign = -1 := neg_one_pow_eq_or ℤ _
  have hsign2 : sign * sign = 1 := by
    rcases hsign with hsign | hsign <;> rw [hsign] <;> norm_num
  have h := CFSGNormTwoOriginalSourceSignedImage.image_chevalley (t.cartanMatrix) hd hs hp
    (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (t.chevalleyInvolution ht) (root_involution t ht hs) false k
  change t.chevalleyInvolution ht ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source (t.cartanMatrix) hd hs hp false k).val) =
    sign • (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source (t.cartanMatrix) hd hs hp true k).val at h
  change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source t.cartanMatrix hd hs hp false k).val =
    epsilon • (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k.val).val) at he
  refine ⟨-(sign * epsilon), neg_mul_unit sign epsilon hsign hepsilon, ?_⟩
  have hg := negative_image_from_involution
    (t.chevalleyInvolution ht).toLinearEquiv.toLinearMap.toAddMonoidHom
    ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source t.cartanMatrix hd hs hp false k).val)
    ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source t.cartanMatrix hd hs hp true k).val)
    ((TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k.val).val))
    ((TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (-(((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k.val).val))) sign epsilon hsign2 he h
    ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht).map_root (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k.val).val))
  exact hg.trans (congrArg (fun alpha => -(sign * epsilon) • (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) alpha)
    (@native_opposite t ht hs hd hp ho rootFinite rootDecidable k.val).symm)

theorem signed_source_coordinates (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (k : Positive (t.cartanMatrix)) :
    ∃ epsilon : ℤ, (epsilon = 1 ∨ epsilon = -1) ∧
      ((@TauCetiSimplyLacedOriginalSourceSpan.rationalBasis t ht hs hd hp ho rootFinite rootDecidable)).repr ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source (t.cartanMatrix) hd hs hp neg k).val) =
        epsilon • Finsupp.single (.inl (if neg then oppositeRoot t k.val else k.val)) 1 := by
  cases neg
  · obtain ⟨epsilon, hepsilon, he⟩ :=
      @TauCetiSimplyLacedOriginalSourceImages.source_image_unit t ht hs hd hp ho rootFinite rootDecidable k
    change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (source t.cartanMatrix hd hs hp false k).val =
      epsilon • (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl).indexEquiv k.val).val) at he
    refine ⟨epsilon, hepsilon, ?_⟩
    rw [he, ←@TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_root
      t ht hs hd hp ho rootFinite rootDecidable k.val,
      map_zsmul, Module.Basis.repr_self]
    simp
  · obtain ⟨epsilon, hepsilon, he⟩ := @negative_source_image_unit t ht hs hd hp ho rootFinite rootDecidable k
    refine ⟨epsilon, hepsilon, ?_⟩
    rw [he, ←@TauCetiSimplyLacedOriginalSourceSpan.rationalBasis_root
      t ht hs hd hp ho rootFinite rootDecidable (oppositeRoot t k.val),
      map_zsmul, Module.Basis.repr_self]
    simp

private theorem simple_source_value (t : DynkinType) (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef) (neg : Bool) (i : Fin t.rank) :
    (source (t.cartanMatrix) hd hs hp neg (simpleRoot (t.cartanMatrix) hd i)).val = rootVector (t.cartanMatrix) neg i := by
  rw [source_simple]
  cases neg <;> rfl

private theorem root_image_unit (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) :
    ∃ (epsilon : ℤ) (alpha : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)),
      (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) neg i) = epsilon • (TauCetiSimplyLacedOriginalSourceImages.nativeRootVector t ht) alpha := by
  let k := simpleRoot (t.cartanMatrix) hd i
  cases neg
  · obtain ⟨epsilon, _, he⟩ :=
      @TauCetiSimplyLacedOriginalSourceImages.source_image_unit t ht hs hd hp ho rootFinite rootDecidable k
    refine ⟨epsilon, (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv k.val).val, ?_⟩
    rw [simple_source_value] at he
    exact he
  · obtain ⟨epsilon, _, he⟩ := @negative_source_image_unit t ht hs hd hp ho rootFinite rootDecidable k
    refine ⟨epsilon, (((@TauCetiExceptionalCoordinateKillingRoots.equiv t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl)).indexEquiv (oppositeRoot t k.val)).val, ?_⟩
    rw [simple_source_value] at he
    exact he

private theorem ad_zsmul_pow_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L] (epsilon : ℤ) (x y : L) (n : ℕ) :
    (LieAlgebra.ad ℚ L (epsilon • x) ^ n) y =
      epsilon ^ n • (LieAlgebra.ad ℚ L x ^ n) y := by
  induction n with
  | zero => simp only [pow_zero, Module.End.one_apply, one_zsmul]
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, ih,
      zsmul_lie, lie_zsmul, smul_smul]
    rw [mul_comm (epsilon ^ n) epsilon]

theorem generator_mem (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (g : CartanMatrix.Generators (Fin t.rank)) :
    (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (generator (t.cartanMatrix) g) ∈ ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice := by
  cases g with
  | H a =>
    rw [TauCetiSimplyLacedOriginalSourceImages.representation_H,
      ←@TauCetiSimplyLacedOriginalSourceSpan.integralBasis_cartan t ht hs hd hp ho rootFinite rootDecidable a]
    exact ((@TauCetiSimplyLacedOriginalSourceSpan.integralBasis t ht hs hd hp ho rootFinite rootDecidable) (.inr a)).property
  | E i =>
    obtain ⟨epsilon, alpha, he⟩ := @root_image_unit t ht hs hd hp ho rootFinite rootDecidable false i
    change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) false i) ∈ _
    rw [he]
    exact ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice.toSubmodule.smul_mem epsilon
      (((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).rootVector_mem_chevalleyLieLattice alpha)
  | F i =>
    obtain ⟨epsilon, alpha, he⟩ := @root_image_unit t ht hs hd hp ho rootFinite rootDecidable true i
    change (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) true i) ∈ _
    rw [he]
    exact ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice.toSubmodule.smul_mem epsilon
      (((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).rootVector_mem_chevalleyLieLattice alpha)

theorem dividedPower_mem (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) (n : ℕ)
    (y : RationalLie (t.cartanMatrix)) (hy : (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) y ∈ ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice) :
    (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (dividedPower (t.cartanMatrix) neg i n y) ∈ ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice := by
  rw [CFSGSerreImageIntegralLattice.map_dividedPower]
  change (n.factorial : ℚ)⁻¹ •
    (LieAlgebra.ad ℚ (t.lieAlgebra ht) ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) neg i)) ^ n) ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) y) ∈ ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice
  obtain ⟨epsilon, alpha, he⟩ := @root_image_unit t ht hs hd hp ho rootFinite rootDecidable neg i
  rw [he, ad_zsmul_pow_apply, smul_comm]
  exact ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice.toSubmodule.smul_mem (epsilon ^ n)
    (((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).inv_factorial_smul_ad_pow_mem_chevalleyLieLattice alpha n hy)

theorem lattice_image_mem (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (y : RationalLie (t.cartanMatrix)) (hy : y ∈ integralLattice (t.cartanMatrix)) :
    (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) y ∈ ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice := by
  let T : Submodule ℤ (RationalLie (t.cartanMatrix)) :=
    ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice.toSubmodule.comap (((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs)).toLinearMap.restrictScalars ℤ)
  have hle : integralLattice (t.cartanMatrix) ≤ T := by
    apply integralLattice_le_of_stable (t.cartanMatrix) T
    · exact @generator_mem t ht hs hd hp ho rootFinite rootDecidable
    · intro neg i n x hx
      exact @dividedPower_mem t ht hs hd hp ho rootFinite rootDecidable neg i n x hx
  exact hle hy

def integralRepresentation (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : integralLattice (t.cartanMatrix) →ₗ[ℤ] ((TauCetiSimplyLacedOriginalSourceImages.nativeSystem t ht)).chevalleyLieLattice :=
  (((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs)).toLinearMap.restrictScalars ℤ).restrict (@lattice_image_mem t ht hs hd hp ho rootFinite rootDecidable)

theorem integralRepresentation_val (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (x : integralLattice (t.cartanMatrix)) :
    (@integralRepresentation t ht hs hd hp ho rootFinite rootDecidable x).val = (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) x.val := rfl

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalIntegralImages
