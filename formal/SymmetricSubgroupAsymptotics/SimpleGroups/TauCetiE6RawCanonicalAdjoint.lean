import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiEAxiomGeckMatch
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6GeckDiagramCovariance
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreQuadraticCanonicalTransport
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiE6RawCanonicalAdjoint
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGExceptionalCartanPositiveDefinite CFSGExceptionalGeckIntegralData
open CFSGSerreQuadraticMatrix CFSGTwistedE6GeckDiagramCovariance

private theorem composition_root {G H J : Type*} [Group G] [Group H] [Group J]
    (e : G ≃* H) (f : H ≃* J) (x : G) (y : H) (z : J)
    (hx : e x = y) (hy : f y = z) : e.trans f x = z := by
  exact (congrArg f hx).trans hy

private theorem canonical_source_transport {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    {I : Type} [Fintype I] [DecidableEq I] (h : A = B) (M : Data A I)
    (K : Type) [Field K] :
    canonicalElementaryGroup (transportSource h M) K = canonicalElementaryGroup M K := by
  cases h
  rfl

def rawEquivAdjoint (K : Type) [Field K] :
    canonicalElementaryGroup rawData K ≃* CFSG.Blueprint.Chevalley.adjointGroup .E6 K := by
  letI : Fintype (Roots DynkinType.E6.cartanMatrix) := by
    change Fintype (Roots (CartanMatrix.E 6))
    exact CFSGExceptionalNormTwoBases.rootsE6_fintype
  letI : DecidableEq (Roots DynkinType.E6.cartanMatrix) := Classical.decEq _
  have hs : DynkinType.E6.cartanMatrix.transpose = DynkinType.E6.cartanMatrix := by
    change (CartanMatrix.E 6).transpose = CartanMatrix.E 6
    exact CartanMatrix.E_transpose 6
  have hd : ∀ i, DynkinType.E6.cartanMatrix i i = 2 := by
    change ∀ i : Fin 6, CartanMatrix.E 6 i i = 2
    exact CartanMatrix.E_diag 6
  have hp : (rationalMatrix DynkinType.E6.cartanMatrix).PosDef := by
    change (rationalMatrix (CartanMatrix.E 6)).PosDef
    exact E6_positive_definite
  have ho : ∀ i j, i ≠ j → DynkinType.E6.cartanMatrix i j ≤ 0 := by
    change ∀ i j : Fin 6, i ≠ j → CartanMatrix.E 6 i j ≤ 0
    exact CartanMatrix.E_off_diag_nonpos 6
  letI : (rootPairing DynkinType.E6.cartanMatrix hs hp).IsReduced := by
    change CFSGExceptionalNormTwoBases.E6Pairing.IsReduced
    exact CFSGExceptionalNormTwoBases.E6_reduced
  letI : (rootPairing DynkinType.E6.cartanMatrix hs hp).IsIrreducible := by
    change CFSGExceptionalNormTwoBases.E6Pairing.IsIrreducible
    exact CFSGExceptionalNormTwoBases.E6_irreducible
  letI : Nontrivial (Fin DynkinType.E6.rank) := inferInstanceAs (Nontrivial (Fin 6))
  let h := canonical_source_transport
    (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq DynkinType.E6 hs hd hp ho)
    rawData K
  exact (MulEquiv.subgroupCongr h.symm).trans
    (TauCetiSimplyLacedOriginalAdjointGroup.canonicalEquivAdjoint
      DynkinType.E6 DynkinType.valid_E6 hs hd hp ho .E6 TauCetiE6AxiomGeckMatch.geckMatch K)

def adjointRoot (K : Type) [Field K] (neg : Bool) (i : Fin 6) (c : K) :
    CFSG.Blueprint.Chevalley.adjointGroup .E6 K :=
  ⟨if neg then CFSG.Blueprint.Chevalley.yUnit .E6 K i c
      else CFSG.Blueprint.Chevalley.xUnit .E6 K i c, by
    cases neg
    · exact CFSG.Blueprint.Chevalley.xUnit_mem_adjointGroup (τ := .E6) i c
    · exact CFSG.Blueprint.Chevalley.yUnit_mem_adjointGroup (τ := .E6) i c⟩

theorem rawEquivAdjoint_root (K : Type) [Field K]
    (neg : Bool) (i : Fin 6) (c : K) :
    rawEquivAdjoint K (canonicalElementaryRoot rawData K neg i c) =
      adjointRoot K neg i c := by
  letI : Fintype (Roots DynkinType.E6.cartanMatrix) := by
    change Fintype (Roots (CartanMatrix.E 6))
    exact CFSGExceptionalNormTwoBases.rootsE6_fintype
  letI : DecidableEq (Roots DynkinType.E6.cartanMatrix) := Classical.decEq _
  have hs : DynkinType.E6.cartanMatrix.transpose = DynkinType.E6.cartanMatrix := by
    change (CartanMatrix.E 6).transpose = CartanMatrix.E 6
    exact CartanMatrix.E_transpose 6
  have hd : ∀ i, DynkinType.E6.cartanMatrix i i = 2 := by
    change ∀ i : Fin 6, CartanMatrix.E 6 i i = 2
    exact CartanMatrix.E_diag 6
  have hp : (rationalMatrix DynkinType.E6.cartanMatrix).PosDef := by
    change (rationalMatrix (CartanMatrix.E 6)).PosDef
    exact E6_positive_definite
  have ho : ∀ i j, i ≠ j → DynkinType.E6.cartanMatrix i j ≤ 0 := by
    change ∀ i j : Fin 6, i ≠ j → CartanMatrix.E 6 i j ≤ 0
    exact CartanMatrix.E_off_diag_nonpos 6
  letI : (rootPairing DynkinType.E6.cartanMatrix hs hp).IsReduced := by
    change CFSGExceptionalNormTwoBases.E6Pairing.IsReduced
    exact CFSGExceptionalNormTwoBases.E6_reduced
  letI : (rootPairing DynkinType.E6.cartanMatrix hs hp).IsIrreducible := by
    change CFSGExceptionalNormTwoBases.E6Pairing.IsIrreducible
    exact CFSGExceptionalNormTwoBases.E6_irreducible
  letI : Nontrivial (Fin DynkinType.E6.rank) := inferInstanceAs (Nontrivial (Fin 6))
  let h := canonical_source_transport
    (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq DynkinType.E6 hs hd hp ho)
    rawData K
  have hr : (MulEquiv.subgroupCongr h.symm) (canonicalElementaryRoot rawData K neg i c) =
      canonicalElementaryRoot
        (TauCetiSimplyLacedOriginalAmbientKernel.data DynkinType.E6 hs hd hp ho) K neg i c := by
    apply Subtype.ext
    exact (canonicalRoot_transportSource
      (TauCetiSimplyLacedOriginalAmbientKernel.coordinateCartan_eq DynkinType.E6 hs hd hp ho)
      rawData K neg i c).symm
  exact composition_root
    (MulEquiv.subgroupCongr h.symm)
    (TauCetiSimplyLacedOriginalAdjointGroup.canonicalEquivAdjoint
      DynkinType.E6 DynkinType.valid_E6 hs hd hp ho .E6
      TauCetiE6AxiomGeckMatch.geckMatch K)
    _ _ _ hr
    (TauCetiSimplyLacedOriginalAdjointGroup.canonicalEquivAdjoint_root
      DynkinType.E6 DynkinType.valid_E6 hs hd hp ho .E6
      TauCetiE6AxiomGeckMatch.geckMatch K neg i c)

end SymmetricSubgroupAsymptotics.TauCetiE6RawCanonicalAdjoint
