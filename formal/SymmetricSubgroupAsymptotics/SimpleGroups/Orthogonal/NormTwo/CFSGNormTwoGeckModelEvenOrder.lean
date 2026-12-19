module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckImageWeylWitness
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSimpleProjectiveDescent

@[expose] public section

/-! Simplicity of the ORIGINAL projective Serre model identifies it with
its nontrivial actual image modulo centre. No Lie injectivity or named
finite-group recognition is assumed. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGNormTwoGeckModelEvenOrder
open CFSG.Models.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGGeckSerreRepresentation CFSGNormTwoGeckIntegralRealization CFSGNormTwoGeckHeightData
open CFSGNormTwoGeckImageWeylWitness CFSGSerreQuadraticMatrix
variable {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hs : A.transpose=A) (hp : (rationalMatrix A).PosDef)
    [Fintype (Roots A)] [DecidableEq (Roots A)] [(rootPairing A hs hp).IsIrreducible]
    (b : (rootPairing A hs hp).Base) {r : ℕ} (s : Fin r≃b.support)
    (hsimple : ∀ j : b.support,rootSign A j= -1) (K : Type) [Field K]
include hsimple

theorem original_action_ranges_eq :
    (imageRepresentation (realizationData A hs hp b s) K).range=
      (imageAction A hs hp b s hsimple K).range :=
  canonical_action_ranges_eq (realizationData A hs hp b s) K
    (CFSGNormTwoGeckImageFourthCoefficient.baseChange_image_fourth_coefficient_zero
      A hs hp b s hsimple K)

def originalToImage : Model (cartan b s) K→*imageGroup A hs hp b s hsimple K where
  toFun g := ⟨imageRepresentation (realizationData A hs hp b s) K g,by
    change imageRepresentation (realizationData A hs hp b s) K g∈
      (imageAction A hs hp b s hsimple K).range
    rw [←original_action_ranges_eq A hs hp b s hsimple K]
    exact ⟨g,rfl⟩⟩
  map_one' := Subtype.ext (map_one (imageRepresentation (realizationData A hs hp b s) K))
  map_mul' g h := Subtype.ext (map_mul (imageRepresentation (realizationData A hs hp b s) K) g h)

theorem originalToImage_surjective : Function.Surjective (originalToImage A hs hp b s hsimple K) := by
  rintro ⟨g,hg⟩
  have h : g∈(imageRepresentation (realizationData A hs hp b s) K).range := by
    rw [original_action_ranges_eq A hs hp b s hsimple K]
    exact hg
  obtain ⟨x,hx⟩ := h
  exact ⟨x,Subtype.ext hx⟩

end SymmetricSubgroupAsymptotics.CFSGNormTwoGeckModelEvenOrder
