import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.J2SelectedNativeMatrices
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedMatrixIdentities

/-! Reuse all five already proved old J2 relators on the same native generators.
The original presentation's simplicity is inherited from the numerical callback. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.J2OriginalNativeEquivalence
open CFSG.Sporadic.J2
open CFSGJankoTwoSelectedMatrixIdentities

private def inclusion : J →* Image := J.subtype
private theorem inclusion_injective : Function.Injective inclusion := Subtype.val_injective
private theorem inclusion_a : inclusion a = unitA := by
  apply Units.ext
  exact J2SelectedNativeMatrices.first_matrix
private theorem inclusion_b : inclusion b = unitB := by
  apply Units.ext
  exact J2SelectedNativeMatrices.second_matrix

theorem native_commutator_twelfth : CFSG.Models.commWord a b ^ 12 = 1 := by
  apply inclusion_injective
  have hmap : inclusion (CFSG.Models.commWord a b ^ 12) =
      CFSG.Models.commWord unitA unitB ^ 12 := by
    simp only [CFSG.Models.commWord, map_pow, map_mul, map_inv, inclusion_a, inclusion_b]
  exact hmap.trans (commutator_twelfth.trans inclusion.map_one.symm)

theorem native_last_relator : JankoTwoStandardPairPresentationEquivalence.lastRelator a b = 1 := by
  apply inclusion_injective
  have hmap : inclusion (JankoTwoStandardPairPresentationEquivalence.lastRelator a b) =
      JankoTwoStandardPairPresentationEquivalence.lastRelator unitA unitB := by
    simp only [JankoTwoStandardPairPresentationEquivalence.lastRelator,
      map_pow, map_mul, map_inv, inclusion_a, inclusion_b]
  exact hmap.trans (last_relator.trans inclusion.map_one.symm)

theorem native_a_ne_one : a ≠ 1 := by
  intro h
  apply unitA_ne_one
  rw [← inclusion_a, h, map_one]

def oldEquivNative [IsSimpleGroup CFSG.Models.Presentations.J2.Model] :
    CFSG.Models.Presentations.J2.Model ≃* CFSG.Blueprint.NativeSporadic.J2 :=
  (JankoTwoStandardPairPresentationEquivalence.equiv a b a_sq b_cube ab_pow
    native_commutator_twelfth native_last_relator native_a_ne_one closure_ab).trans nativeEquiv.symm

end SymmetricSubgroupAsymptotics.J2OriginalNativeEquivalence
