import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedCanonicalGeckEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiEAxiomGeckMatch
import CFSG.Adapters.TauCetiExceptional.GeckE8

/-! Closed actual E7/E8 source-to-native adjoint comparisons. Every
structural, intrinsic-source and root-point input to the common installer
is supplied from the literal Cartan family and genuine native matches.
There is no old-Simple, source faithfulness or model-recognition premise. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiESevenEightOriginalAxiomProjective
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGExceptionalCartanPositiveDefinite

def E7 (K : Type) [Field K] :
    Projective CartanMatrix.E₇ K ≃* CFSG.Blueprint.AdjointQuotient .E7 K := by
  letI rootFinite : Fintype (Roots DynkinType.E7.cartanMatrix) := by
    change Fintype (Roots (CartanMatrix.E 7))
    exact CFSGExceptionalNormTwoBases.rootsE7_fintype
  letI rootDecidable : DecidableEq (Roots DynkinType.E7.cartanMatrix) := Classical.decEq _
  have hs : DynkinType.E7.cartanMatrix.transpose = DynkinType.E7.cartanMatrix := by
    change (CartanMatrix.E 7).transpose = CartanMatrix.E 7
    exact CartanMatrix.E_transpose 7
  have hd : ∀ i, DynkinType.E7.cartanMatrix i i = 2 := by
    change ∀ i : Fin 7, CartanMatrix.E 7 i i = 2
    exact CartanMatrix.E_diag 7
  have hp : (rationalMatrix DynkinType.E7.cartanMatrix).PosDef := by
    change (rationalMatrix (CartanMatrix.E 7)).PosDef
    exact E7_positive_definite
  have ho : ∀ i j, i ≠ j → DynkinType.E7.cartanMatrix i j ≤ 0 := by
    change ∀ i j : Fin 7, i ≠ j → CartanMatrix.E 7 i j ≤ 0
    exact CartanMatrix.E_off_diag_nonpos 7
  letI rootReduced : (rootPairing DynkinType.E7.cartanMatrix hs hp).IsReduced := by
    change CFSGExceptionalNormTwoBases.E7Pairing.IsReduced
    exact CFSGExceptionalNormTwoBases.E7_reduced
  letI rootIrreducible : (rootPairing DynkinType.E7.cartanMatrix hs hp).IsIrreducible := by
    change CFSGExceptionalNormTwoBases.E7Pairing.IsIrreducible
    exact CFSGExceptionalNormTwoBases.E7_irreducible
  letI rootRank : Nontrivial (Fin DynkinType.E7.rank) := inferInstanceAs (Nontrivial (Fin 7))
  change Projective DynkinType.E7.cartanMatrix K ≃* _
  exact
    @TauCetiSimplyLacedCanonicalGeckEquivalence.originalProjectiveEquivAxiom
      DynkinType.E7 DynkinType.valid_E7 hs hd hp ho rootFinite rootDecidable
      rootReduced rootIrreducible rootRank .E7 TauCetiE7AxiomGeckMatch.geckMatch K (inferInstance : Field K)

def E8 (K : Type) [Field K] :
    Projective CartanMatrix.E₈ K ≃* CFSG.Blueprint.AdjointQuotient .E8 K := by
  letI rootFinite : Fintype (Roots DynkinType.E8.cartanMatrix) := by
    change Fintype (Roots (CartanMatrix.E 8))
    exact CFSGExceptionalNormTwoBases.rootsE8_fintype
  letI rootDecidable : DecidableEq (Roots DynkinType.E8.cartanMatrix) := Classical.decEq _
  have hs : DynkinType.E8.cartanMatrix.transpose = DynkinType.E8.cartanMatrix := by
    change (CartanMatrix.E 8).transpose = CartanMatrix.E 8
    exact CartanMatrix.E_transpose 8
  have hd : ∀ i, DynkinType.E8.cartanMatrix i i = 2 := by
    change ∀ i : Fin 8, CartanMatrix.E 8 i i = 2
    exact CartanMatrix.E_diag 8
  have hp : (rationalMatrix DynkinType.E8.cartanMatrix).PosDef := by
    change (rationalMatrix (CartanMatrix.E 8)).PosDef
    exact E8_positive_definite
  have ho : ∀ i j, i ≠ j → DynkinType.E8.cartanMatrix i j ≤ 0 := by
    change ∀ i j : Fin 8, i ≠ j → CartanMatrix.E 8 i j ≤ 0
    exact CartanMatrix.E_off_diag_nonpos 8
  letI rootReduced : (rootPairing DynkinType.E8.cartanMatrix hs hp).IsReduced := by
    change CFSGExceptionalNormTwoBases.E8Pairing.IsReduced
    exact CFSGExceptionalNormTwoBases.E8_reduced
  letI rootIrreducible : (rootPairing DynkinType.E8.cartanMatrix hs hp).IsIrreducible := by
    change CFSGExceptionalNormTwoBases.E8Pairing.IsIrreducible
    exact CFSGExceptionalNormTwoBases.E8_irreducible
  letI rootRank : Nontrivial (Fin DynkinType.E8.rank) := inferInstanceAs (Nontrivial (Fin 8))
  change Projective DynkinType.E8.cartanMatrix K ≃* _
  exact
    @TauCetiSimplyLacedCanonicalGeckEquivalence.originalProjectiveEquivAxiom
      DynkinType.E8 DynkinType.valid_E8 hs hd hp ho rootFinite rootDecidable
      rootReduced rootIrreducible rootRank .E8 CFSG.TauCetiBridge.geckMatchE8 K (inferInstance : Field K)

end SymmetricSubgroupAsymptotics.TauCetiESevenEightOriginalAxiomProjective
