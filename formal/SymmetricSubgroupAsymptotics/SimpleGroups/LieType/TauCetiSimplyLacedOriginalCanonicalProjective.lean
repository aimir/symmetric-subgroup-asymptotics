import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalAmbientKernel
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalDividedPowerCutoff
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreQuadraticImageFaithfulness
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreQuadraticSourceCenterEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoCoordinateImageCentralKernel

/-! Uniform ORIGINAL/full-centre canonical group comparison, in every
field. Source injection, central modular Lie kernel, perfectness and
original divided-power cutoff are all constructed by the preceding
actual native source installers. No old projective simplicity or
group-recognition hypothesis occurs. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalCanonicalProjective
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGNormTwoGeckIntegralRealization CFSGNormTwoGeckImageFourthCoefficient
open CFSGNormTwoGeckHeightData CFSGSerreQuadraticMatrix
open CFSGSerreQuadraticSourceCenterEquivalence

theorem data_fourth (t : DynkinType) (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)] (K : Type) [Field K] (neg : Bool) (i : Fin t.rank) (x : Space (t.cartanMatrix) K) :
    fieldSecond (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K neg i * baseChange (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K x * fieldSecond (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K neg i = 0 :=
  transportSource_fourth (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq t hs hd hp ho) (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) K
    (baseChange_image_fourth_coefficient_zero (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)
      (rootSign_simple (t.cartanMatrix) hd hs hp ho) K) neg i x

theorem imageRepresentation_injective (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)] (K : Type) [Field K] : Function.Injective (imageRepresentation (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) :=
  CFSGSerreQuadraticImageFaithfulness.imageRepresentation_injective (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K
    (TauCetiSimplyLacedOriginalDividedPowerCutoff.integralOperator_ge_four t ht hs hd hp ho)
    (TauCetiSimplyLacedOriginalAmbientKernel.original_bracketSpan_eq_top t ht hs hd hp ho K)
    (TauCetiSimplyLacedOriginalAmbientKernel.ambient_kernel_central t ht hs hd hp ho K)

def originalImageEquiv (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)] (K : Type) [Field K] : Model (t.cartanMatrix) K ≃* (imageRepresentation (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K).range :=
  CFSGSerreQuadraticImageFaithfulness.originalImageEquiv (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K
    (TauCetiSimplyLacedOriginalDividedPowerCutoff.integralOperator_ge_four t ht hs hd hp ho)
    (TauCetiSimplyLacedOriginalAmbientKernel.original_bracketSpan_eq_top t ht hs hd hp ho K)
    (TauCetiSimplyLacedOriginalAmbientKernel.ambient_kernel_central t ht hs hd hp ho K)

theorem canonical_perfect (t : DynkinType) (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)] (K : Type) [Field K] : commutator (canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) = ⊤ :=
  perfect_transportSource (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq t hs hd hp ho) (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) K
    (CFSGNormTwoCoordinatePerfect.commutator_eq_top (t.cartanMatrix) hd hs hp ho K)

theorem canonical_kernel_central (t : DynkinType) (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)] (K : Type) [Field K] :
    (canonicalImageAction (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (data_fourth t hs hd hp ho K)).ker ≤
      Subgroup.center (canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K) :=
  kernel_central_transportSource (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq t hs hd hp ho) (realizationData (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)) K
    (baseChange_image_fourth_coefficient_zero (t.cartanMatrix) hs hp (coordinateBase (t.cartanMatrix) hd hs hp ho) (coordinateIndexEquiv (t.cartanMatrix) hd hs hp ho)
      (rootSign_simple (t.cartanMatrix) hd hs hp ho) K)
    (data_fourth t hs hd hp ho K)
    (CFSGNormTwoCoordinateImageCentralKernel.imageAction_kernel_le_center (t.cartanMatrix) hd hs hp ho K)

/-- SAME original projective group versus the actual canonical matrix
group modulo its FULL centre. Structural Cartan hypotheses are the only
parameters later instantiated by literal E6/E7/E8 facts. -/
def projectiveEquivCanonical (t : DynkinType) (ht : t.Valid)
    (hs : t.cartanMatrix.transpose = t.cartanMatrix)
    (hd : ∀ i, t.cartanMatrix i i = 2)
    (hp : (rationalMatrix t.cartanMatrix).PosDef)
    (ho : ∀ i j, i ≠ j → t.cartanMatrix i j ≤ 0)
    [rootFinite : Fintype (Roots t.cartanMatrix)]
    [rootDecidable : DecidableEq (Roots t.cartanMatrix)]
    [(rootPairing t.cartanMatrix hs hp).IsReduced]
    [(rootPairing t.cartanMatrix hs hp).IsIrreducible]
    [Nontrivial (Fin t.rank)] (K : Type) [Field K] : Projective (t.cartanMatrix) K ≃*
    (canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K ⧸ Subgroup.center (canonicalElementaryGroup (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K)) :=
  originalProjectiveEquivCanonical (TauCetiSimplyLacedOriginalAmbientKernel.data t hs hd hp ho) K (data_fourth t hs hd hp ho K)
    (imageRepresentation_injective t ht hs hd hp ho K)
    (canonical_perfect t hs hd hp ho K)
    (canonical_kernel_central t hs hd hp ho K)

end SymmetricSubgroupAsymptotics.TauCetiSimplyLacedOriginalCanonicalProjective
