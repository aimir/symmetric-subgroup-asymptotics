import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiSimplyLacedOriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiD4AxiomGeckMatch
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiD4OriginalAdjointGroup
open TauCeti CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing

def originalEquivAdjoint (K : Type) [Field K] [Finite K] :
    Model (CartanMatrix.D 4) K ≃* CFSG.Blueprint.Chevalley.adjointGroup .D4 K := by
  letI : Fintype (Roots (DynkinType.D 4).cartanMatrix) := by
    change Fintype (Roots (CartanMatrix.D 4))
    exact CFSGTrialityD4NormTwo.D4_roots_fintype
  letI : DecidableEq (Roots (DynkinType.D 4).cartanMatrix) := Classical.decEq _
  have hs : (DynkinType.D 4).cartanMatrix.transpose = (DynkinType.D 4).cartanMatrix := by
    change (CartanMatrix.D 4).transpose = CartanMatrix.D 4
    exact CartanMatrix.D_transpose 4
  have hd : ∀ i, (DynkinType.D 4).cartanMatrix i i = 2 := by
    change ∀ i : Fin 4, CartanMatrix.D 4 i i = 2
    exact CartanMatrix.D_diag 4
  have hp : (rationalMatrix (DynkinType.D 4).cartanMatrix).PosDef := by
    change (rationalMatrix (CartanMatrix.D 4)).PosDef
    exact CFSGTrialityD4NormTwo.D4_positive_definite
  have ho : ∀ i j, i ≠ j → (DynkinType.D 4).cartanMatrix i j ≤ 0 := by
    change ∀ i j : Fin 4, i ≠ j → CartanMatrix.D 4 i j ≤ 0
    exact CartanMatrix.D_off_diag_nonpos 4
  letI : (rootPairing (DynkinType.D 4).cartanMatrix hs hp).IsIrreducible := by
    change CFSGTrialityD4NormTwo.Pairing.IsIrreducible
    exact CFSGTrialityD4NormTwo.D4_irreducible
  letI : Nontrivial (Fin (DynkinType.D 4).rank) := inferInstanceAs (Nontrivial (Fin 4))
  exact TauCetiSimplyLacedOriginalAdjointGroup.originalEquivAdjoint
    (.D 4) TauCetiD4AxiomGeckMatch.valid hs hd hp ho .D4 TauCetiD4AxiomGeckMatch.geckMatch K

def adjointRoot (K : Type) [Field K] (neg : Bool) (i : Fin 4) (c : K) :
    CFSG.Blueprint.Chevalley.adjointGroup .D4 K :=
  ⟨if neg then CFSG.Blueprint.Chevalley.yUnit .D4 K (TauCetiD4AxiomGeckMatch.node i) c
      else CFSG.Blueprint.Chevalley.xUnit .D4 K (TauCetiD4AxiomGeckMatch.node i) c, by
    cases neg
    · exact CFSG.Blueprint.Chevalley.xUnit_mem_adjointGroup (τ := .D4) _ _
    · exact CFSG.Blueprint.Chevalley.yUnit_mem_adjointGroup (τ := .D4) _ _⟩

theorem originalEquivAdjoint_root (K : Type) [Field K] [Finite K]
    (neg : Bool) (i : Fin 4) (c : K) :
    originalEquivAdjoint K (CFSGSerreModelRootGeneration.modelRoot (CartanMatrix.D 4) K neg i c) =
      adjointRoot K neg i c := by
  letI : Fintype (Roots (DynkinType.D 4).cartanMatrix) := by
    change Fintype (Roots (CartanMatrix.D 4))
    exact CFSGTrialityD4NormTwo.D4_roots_fintype
  letI : DecidableEq (Roots (DynkinType.D 4).cartanMatrix) := Classical.decEq _
  have hs : (DynkinType.D 4).cartanMatrix.transpose = (DynkinType.D 4).cartanMatrix := by
    change (CartanMatrix.D 4).transpose = CartanMatrix.D 4
    exact CartanMatrix.D_transpose 4
  have hd : ∀ i, (DynkinType.D 4).cartanMatrix i i = 2 := by
    change ∀ i : Fin 4, CartanMatrix.D 4 i i = 2
    exact CartanMatrix.D_diag 4
  have hp : (rationalMatrix (DynkinType.D 4).cartanMatrix).PosDef := by
    change (rationalMatrix (CartanMatrix.D 4)).PosDef
    exact CFSGTrialityD4NormTwo.D4_positive_definite
  have ho : ∀ i j, i ≠ j → (DynkinType.D 4).cartanMatrix i j ≤ 0 := by
    change ∀ i j : Fin 4, i ≠ j → CartanMatrix.D 4 i j ≤ 0
    exact CartanMatrix.D_off_diag_nonpos 4
  letI : (rootPairing (DynkinType.D 4).cartanMatrix hs hp).IsIrreducible := by
    change CFSGTrialityD4NormTwo.Pairing.IsIrreducible
    exact CFSGTrialityD4NormTwo.D4_irreducible
  letI : Nontrivial (Fin (DynkinType.D 4).rank) := inferInstanceAs (Nontrivial (Fin 4))
  exact TauCetiSimplyLacedOriginalAdjointGroup.originalEquivAdjoint_root
    (.D 4) TauCetiD4AxiomGeckMatch.valid hs hd hp ho .D4 TauCetiD4AxiomGeckMatch.geckMatch
    K neg i c
end SymmetricSubgroupAsymptotics.TauCetiD4OriginalAdjointGroup
