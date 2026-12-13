import SymmetricSubgroupAsymptotics.Assembly.TauCetiE6OriginalAdjointGroupEquivalence
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiE6OriginalAdjointRootMaps
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGExceptionalCartanPositiveDefinite TauCetiE6OriginalAdjointGroupEquivalence

def adjointRoot (K : Type) [Field K] (neg : Bool) (i : Fin 6) (c : K) :
    CFSG.Blueprint.Chevalley.adjointGroup .E6 K :=
  ⟨if neg then CFSG.Blueprint.Chevalley.yUnit .E6 K i c
      else CFSG.Blueprint.Chevalley.xUnit .E6 K i c, by
    cases neg
    · exact CFSG.Blueprint.Chevalley.xUnit_mem_adjointGroup (τ := .E6) i c
    · exact CFSG.Blueprint.Chevalley.yUnit_mem_adjointGroup (τ := .E6) i c⟩

theorem originalEquivAdjoint_root (K : Type) [Field K] [Finite K]
    (neg : Bool) (i : Fin 6) (c : K) :
    originalEquivAdjoint K (CFSGSerreModelRootGeneration.modelRoot CartanMatrix.E₆ K neg i c) =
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
  exact TauCetiSimplyLacedOriginalAdjointGroup.originalEquivAdjoint_root
    DynkinType.E6 DynkinType.valid_E6 hs hd hp ho .E6 TauCetiE6AxiomGeckMatch.geckMatch
    K neg i c
end SymmetricSubgroupAsymptotics.TauCetiE6OriginalAdjointRootMaps
