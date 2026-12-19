import SymmetricSubgroupAsymptotics.Primitive.Affine.SixPointAlternatingSymmetricGenerators

/-! Exact six-point deleted-module sources for the original row16/17
linear complements. The basis changes are displayed four-bit maps. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPrimitiveSixteenRows16And17Complements

open BinarySixDeletedRepresentation
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

/-- Columns are masks [2,7,9,8] in the unchanged original labels. -/
def chart16 : LinearGroup where
  toFun v := ![v 1 + v 2, v 0 + v 1, v 1, v 2 + v 3]
  invFun v := ![v 1 + v 2, v 2, v 0 + v 2, v 0 + v 2 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

/-- Columns are masks [2,3,9,14]. -/
def chart17 : LinearGroup where
  toFun v := ![v 1 + v 2, v 0 + v 1 + v 3, v 3, v 2 + v 3]
  invFun v := ![v 0 + v 1 + v 3, v 0 + v 2 + v 3, v 2 + v 3, v 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

abbrev hom16 := conjugateHom chart16
abbrev hom17 := conjugateHom chart17

theorem hom16_alpha_original :
    BinaryFourAffineImage.linearPerm (hom16 alpha) =
      DegreeTwoPrimitiveSixteenInterfaces.row16Generators 0 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem hom16_beta_original :
    BinaryFourAffineImage.linearPerm (hom16 beta16) =
      DegreeTwoPrimitiveSixteenInterfaces.row16Generators 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem hom17_alpha_original :
    BinaryFourAffineImage.linearPerm (hom17 alpha) =
      DegreeTwoPrimitiveSixteenInterfaces.row17Generators 0 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem hom17_beta_original :
    BinaryFourAffineImage.linearPerm (hom17 beta17) =
      DegreeTwoPrimitiveSixteenInterfaces.row17Generators 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

abbrev R16 : Subgroup LinearGroup := Subgroup.closure ({hom16 alpha, hom16 beta16} : Set LinearGroup)
abbrev R17 : Subgroup LinearGroup := Subgroup.closure ({hom17 alpha, hom17 beta17} : Set LinearGroup)

theorem alpha_mem16 : hom16 alpha ∈ R16 := Subgroup.subset_closure (by simp)
theorem beta_mem16 : hom16 beta16 ∈ R16 := Subgroup.subset_closure (by simp)
theorem alpha_mem17 : hom17 alpha ∈ R17 := Subgroup.subset_closure (by simp)
theorem beta_mem17 : hom17 beta17 ∈ R17 := Subgroup.subset_closure (by simp)

def evenHom17 : alternatingGroup (Fin 6) →* LinearGroup :=
  hom17.comp (alternatingGroup (Fin 6)).subtype

theorem hom16_range : hom16.range = R16 := by
  rw [MonoidHom.range_eq_map, ← SixPointAlternatingSymmetricGenerators.symmetric_generators,
    MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton]

theorem evenHom17_range : evenHom17.range = R17 := by
  change (hom17.comp (alternatingGroup (Fin 6)).subtype).range = R17
  rw [MonoidHom.range_comp, Subgroup.range_subtype,
    ← SixPointAlternatingSymmetricGenerators.alternating_generators, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton]

def complementMap16 : Equiv.Perm (Fin 6) →* R16 :=
  (MulEquiv.subgroupCongr hom16_range).toMonoidHom.comp hom16.rangeRestrict

def complementMap17 : alternatingGroup (Fin 6) →* R17 :=
  (MulEquiv.subgroupCongr evenHom17_range).toMonoidHom.comp evenHom17.rangeRestrict

theorem complementMap16_surjective : Function.Surjective complementMap16 :=
  (MulEquiv.subgroupCongr hom16_range).surjective.comp hom16.rangeRestrict_surjective

theorem complementMap17_surjective : Function.Surjective complementMap17 :=
  (MulEquiv.subgroupCongr evenHom17_range).surjective.comp evenHom17.rangeRestrict_surjective

end PrimitiveAffineDegreeTwoPrimitiveSixteenRows16And17Complements
end SymmetricSubgroupAsymptotics

end
