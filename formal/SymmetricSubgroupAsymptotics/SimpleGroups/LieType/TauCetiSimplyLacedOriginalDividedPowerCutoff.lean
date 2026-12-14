import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalIntrinsicRetraction
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiExceptionalCoordinateGeckEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoCoordinateSingleRootAdjoint
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckTripleRootPolynomial
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckGeneratedLieInvariance

/-! Uniform ORIGINAL divided-power cutoff, with the SAME original source
and actual native Lie algebra. (t.lieAlgebra ht) adjoint cubes are transported by
the literal coordinate-root Geck equivalence. Rational source injection
is constructed by signed intrinsic coordinates; the zero statement is
then proved integrally before every coefficient extension. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalDividedPowerCutoff
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open TauCeti LieAlgebra
open CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGNormTwoGeckIntegralRealization CFSGSerreQuadraticMatrix
open CFSGNormTwoGeckGeneratedLieInvariance CFSGNormTwoGeckTripleRootPolynomial
open CFSGNormTwoGeckRationalAdjointStrings CFSGNormTwoGeckRationalWeylCollecting

private def nativeSimple (t : DynkinType) (ht : t.Valid) (neg : Bool) (i : Fin t.rank) : (t.lieAlgebra ht) :=
  if neg then (t.lieBasis ht).f i else (t.lieBasis ht).e i

private def geckEquiv (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : RootPairing.GeckConstruction.lieAlgebra (coordinateBase (t.cartanMatrix) hd hs hp ho) ≃ₗ⁅ℚ⁆ (t.lieAlgebra ht) :=
  @TauCetiExceptionalCoordinateGeckEquivalence.lieEquiv t ht (t.cartanMatrix) hd hs hp ho rootFinite rootDecidable rfl

private def geckRoot (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) :
    RootPairing.GeckConstruction.lieAlgebra (coordinateBase (t.cartanMatrix) hd hs hp ho) := by
  letI : (rootPairing t.cartanMatrix hs hp).IsReduced :=
    rootPairing_isReduced t.cartanMatrix hs hp
  letI : (rootPairing t.cartanMatrix hs hp).IsIrreducible :=
    (RootPairing.Equiv.symm _ _
      (@TauCetiExceptionalCoordinateGeckEquivalence.rootEquiv t ht t.cartanMatrix
        hd hs hp ho rootFinite rootDecidable rfl)).isIrreducible
  exact ⟨fieldRoot (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) ℚ neg i, root_mem_generated (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) neg i⟩

private theorem geckEquiv_root (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) :
    @geckEquiv t ht hs hd hp ho rootFinite rootDecidable (@geckRoot t ht hs hd hp ho rootFinite rootDecidable neg i) = nativeSimple t ht neg i := by
  letI : (rootPairing t.cartanMatrix hs hp).IsReduced :=
    rootPairing_isReduced t.cartanMatrix hs hp
  letI : (rootPairing t.cartanMatrix hs hp).IsIrreducible :=
    (RootPairing.Equiv.symm _ _
      (@TauCetiExceptionalCoordinateGeckEquivalence.rootEquiv t ht t.cartanMatrix
        hd hs hp ho rootFinite rootDecidable rfl)).isIrreducible
  cases neg
  · have hroot : @geckRoot t ht hs hd hp ho rootFinite rootDecidable false i =
        (⟨RootPairing.GeckConstruction.e ((coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i),
          RootPairing.GeckConstruction.e_mem_lieAlgebra ((coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i)⟩ :
            RootPairing.GeckConstruction.lieAlgebra (coordinateBase t.cartanMatrix hd hs hp ho)) := by
      apply Subtype.ext
      exact rational_E_eq t.cartanMatrix hs hp (coordinateBase t.cartanMatrix hd hs hp ho) (coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i
    exact (congrArg (@geckEquiv t ht hs hd hp ho rootFinite rootDecidable) hroot).trans
      (@TauCetiExceptionalCoordinateGeckEquivalence.lieEquiv_E
        t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl i)
  · have hroot : @geckRoot t ht hs hd hp ho rootFinite rootDecidable true i =
        (⟨RootPairing.GeckConstruction.f ((coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i),
          RootPairing.GeckConstruction.f_mem_lieAlgebra ((coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i)⟩ :
            RootPairing.GeckConstruction.lieAlgebra (coordinateBase t.cartanMatrix hd hs hp ho)) := by
      apply Subtype.ext
      exact rational_F_eq t.cartanMatrix hs hp (coordinateBase t.cartanMatrix hd hs hp ho) (coordinateIndexEquiv t.cartanMatrix hd hs hp ho) i
    exact (congrArg (@geckEquiv t ht hs hd hp ho rootFinite rootDecidable) hroot).trans
      (@TauCetiExceptionalCoordinateGeckEquivalence.lieEquiv_F
        t ht t.cartanMatrix hd hs hp ho rootFinite rootDecidable rfl i)

theorem native_ad_cube (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) (y : (t.lieAlgebra ht)) :
    ⁅nativeSimple t ht neg i,
      ⁅nativeSimple t ht neg i, ⁅nativeSimple t ht neg i, y⁆⁆⁆ = 0 := by
  letI : (rootPairing t.cartanMatrix hs hp).IsReduced :=
    rootPairing_isReduced t.cartanMatrix hs hp
  letI : (rootPairing t.cartanMatrix hs hp).IsIrreducible :=
    (RootPairing.Equiv.symm _ _
      (@TauCetiExceptionalCoordinateGeckEquivalence.rootEquiv t ht t.cartanMatrix
        hd hs hp ho rootFinite rootDecidable rfl)).isIrreducible
  have hh : ⁅@geckRoot t ht hs hd hp ho rootFinite rootDecidable neg i,
      ⁅@geckRoot t ht hs hd hp ho rootFinite rootDecidable neg i,
        ⁅@geckRoot t ht hs hd hp ho rootFinite rootDecidable neg i, (@geckEquiv t ht hs hd hp ho rootFinite rootDecidable).symm y⁆⁆⁆ = 0 := by
    apply Subtype.ext
    exact CFSGNormTwoCoordinateSingleRootAdjoint.single_root_ad_cube (t.cartanMatrix) hd hs hp ho
      (signedSimpleRoot (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) neg i) _ (@geckRoot t ht hs hd hp ho rootFinite rootDecidable neg i).property
      (root_signed_degree (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho) ℚ neg i) _
      ((@geckEquiv t ht hs hd hp ho rootFinite rootDecidable).symm y).property
  have h := congrArg (@geckEquiv t ht hs hd hp ho rootFinite rootDecidable) hh
  simpa only [LieEquiv.map_lie, map_zero, geckEquiv_root,
    LieEquiv.apply_symm_apply] using h

private theorem representation_root (t : DynkinType) (ht : t.Valid) (hs : t.cartanMatrix.transpose = t.cartanMatrix) (neg : Bool) (i : Fin t.rank) :
    (TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) (rootVector (t.cartanMatrix) neg i) = nativeSimple t ht neg i := by
  cases neg
  · exact TauCetiSimplyLacedOriginalSourceImages.representation_E t ht hs i
  · exact TauCetiSimplyLacedOriginalSourceImages.representation_F t ht hs i

theorem original_ad_cube (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) (x : RationalLie (t.cartanMatrix)) :
    ⁅rootVector (t.cartanMatrix) neg i, ⁅rootVector (t.cartanMatrix) neg i, ⁅rootVector (t.cartanMatrix) neg i, x⁆⁆⁆ = 0 := by
  apply TauCetiSimplyLacedOriginalIntrinsicRetraction.representation_injective t ht hs hd hp ho
  simpa only [LieHom.map_lie, map_zero, representation_root]
    using @native_ad_cube t ht hs hd hp ho rootFinite rootDecidable neg i ((TauCetiSimplyLacedOriginalSourceImages.representation t ht hs) x)

theorem integralOperator_eq_zero (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] (neg : Bool) (i : Fin t.rank) (k : ℕ) (hk : 3 ≤ k) :
    integralOperator (t.cartanMatrix) neg i k = 0 := by
  have hcube : (LieAlgebra.ad ℚ (RationalLie (t.cartanMatrix)) (rootVector (t.cartanMatrix) neg i)) ^ 3 = 0 := by
    apply LinearMap.ext
    intro x
    simpa only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply,
      LieAlgebra.ad_apply, LinearMap.zero_apply] using @original_ad_cube t ht hs hd hp ho rootFinite rootDecidable neg i x
  have hpow := pow_eq_zero_of_le hk hcube
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change dividedPower (t.cartanMatrix) neg i k x.val = 0
  change (k.factorial : ℚ)⁻¹ •
    ((LieAlgebra.ad ℚ (RationalLie (t.cartanMatrix)) (rootVector (t.cartanMatrix) neg i)) ^ k) x.val = 0
  rw [hpow, LinearMap.zero_apply, smul_zero]

theorem integralOperator_ge_four (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)] : ∀ neg i k, 4 ≤ k → integralOperator (t.cartanMatrix) neg i k = 0 := by
  intro neg i k hk
  exact @integralOperator_eq_zero t ht hs hd hp ho rootFinite rootDecidable neg i k (by omega)

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalDividedPowerCutoff
