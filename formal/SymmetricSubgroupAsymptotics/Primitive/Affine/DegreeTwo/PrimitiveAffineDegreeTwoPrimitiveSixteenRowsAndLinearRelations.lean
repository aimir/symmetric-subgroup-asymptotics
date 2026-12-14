import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRow1AffineSocles
import SymmetricSubgroupAsymptotics.Binary.Four.BinaryFourAffineImage
import SymmetricSubgroupAsymptotics.Binary.Four.BinaryFourProjectiveSpread
import SymmetricSubgroupAsymptotics.Binary.BinaryFiveFrameRepresentation
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingGeneratorBridge
section

/-!
# Shared literal linear relations for primitive-sixteen rows eight and ten

The two order-three generators are commuting tensor factors. The row-ten
involutions invert one factor and interchange the factors. Their product
is exactly row eight's third generator. All comparisons below concern
the actual four-bit linear maps and original sixteen-point permutations.

This file supplies action relations, not a quotient-socle conclusion.
The affine-model range and irreducibility bindings remain separate work.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPrimitiveSixteenRows8And10LinearRelations

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

abbrev Vector := AffineModel.V 2 4
abbrev LinearGroup := AffineModel.GLV 2 4
abbrev linearPerm := PrimitiveAffineDegreeTwoPrimitiveSixteenRow1AffineSocles.linearPerm

def a : LinearGroup where
  toFun v := ![v 0 + v 1, v 0, v 2 + v 3, v 2]
  invFun v := ![v 1, v 0 + v 1, v 3, v 2 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def b : LinearGroup where
  toFun v := ![v 0 + v 2, v 1 + v 3, v 0, v 1]
  invFun v := ![v 2, v 3, v 0 + v 2, v 1 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def s : LinearGroup where
  toFun v := ![v 0, v 1, v 0 + v 2, v 1 + v 3]
  invFun v := ![v 0, v 1, v 0 + v 2, v 1 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def t : LinearGroup where
  toFun v := ![v 0, v 2, v 1, v 3]
  invFun v := ![v 0, v 2, v 1, v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def c : LinearGroup := t * s

theorem a_cube : a ^ 3 = 1 := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem b_cube : b ^ 3 = 1 := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem a_b_commute : a * b = b * a := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem s_square : s ^ 2 = 1 := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem t_square : t ^ 2 = 1 := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem c_fourth : c ^ 4 = 1 := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem s_conj_a : s * a * s⁻¹ = a := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem s_conj_b : s * b * s⁻¹ = b⁻¹ := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem t_conj_a : t * a * t⁻¹ = b := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem t_conj_b : t * b * t⁻¹ = a := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem c_conj_a : c * a * c⁻¹ = b := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem c_conj_b : c * b * c⁻¹ = a⁻¹ := by
  apply LinearEquiv.ext
  intro v
  revert v
  decide +kernel

theorem linearPerm_a_row8 :
    linearPerm a = DegreeTwoPrimitiveSixteenInterfaces.row8Generators 0 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem linearPerm_b_row8 :
    linearPerm b = DegreeTwoPrimitiveSixteenInterfaces.row8Generators 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem linearPerm_c_row8 :
    linearPerm c = DegreeTwoPrimitiveSixteenInterfaces.row8Generators 2 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem linearPerm_a_row10 :
    linearPerm a = DegreeTwoPrimitiveSixteenInterfaces.row10Generators 0 :=
  linearPerm_a_row8

theorem linearPerm_b_row10 :
    linearPerm b = DegreeTwoPrimitiveSixteenInterfaces.row10Generators 1 :=
  linearPerm_b_row8

theorem linearPerm_s_row10 :
    linearPerm s = DegreeTwoPrimitiveSixteenInterfaces.row10Generators 2 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem linearPerm_t_row10 :
    linearPerm t = DegreeTwoPrimitiveSixteenInterfaces.row10Generators 3 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

/-- The retained row-eight generator is this exact word in row ten. -/
theorem row8_third_eq_row10_word :
    DegreeTwoPrimitiveSixteenInterfaces.row8Generators 2 =
      DegreeTwoPrimitiveSixteenInterfaces.row10Generators 3 *
        DegreeTwoPrimitiveSixteenInterfaces.row10Generators 2 := by
  rw [← linearPerm_c_row8, c, map_mul, linearPerm_t_row10, linearPerm_s_row10]

theorem row8_le_row10 : DegreeTwoPrimitiveSixteenInterfaces.row8.top ≤
    DegreeTwoPrimitiveSixteenInterfaces.row10.top := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Subgroup.subset_closure ⟨0, rfl⟩
  · exact Subgroup.subset_closure ⟨1, rfl⟩
  · change DegreeTwoPrimitiveSixteenInterfaces.row8Generators 2 ∈ _
    rw [row8_third_eq_row10_word]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_range_self 3))
      (Subgroup.subset_closure (Set.mem_range_self 2))
  · exact Subgroup.subset_closure ⟨4, rfl⟩

end PrimitiveAffineDegreeTwoPrimitiveSixteenRows8And10LinearRelations
end SymmetricSubgroupAsymptotics

end

end

section

/-! Rows4/7 retain the two commuting ternary tensor rotations and one or
both factor reflections. The following formulas use the original bitmask
labels; the irreducibility witness only concerns four-bit vectors. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPrimitiveSixteenRows4And7LinearRelations

open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPrimitiveSixteenRows8And10LinearRelations

/-- The second factor reflection in the original row7 coordinates. -/
def d : LinearGroup where
  toFun v := ![v 0, v 0 + v 1, v 2, v 2 + v 3]
  invFun v := ![v 0, v 0 + v 1, v 2, v 2 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

theorem a4_original : BinaryFourAffineImage.linearPerm a =
    DegreeTwoPrimitiveSixteenInterfaces.row4Generators 0 := linearPerm_a_row8
theorem b4_original : BinaryFourAffineImage.linearPerm b =
    DegreeTwoPrimitiveSixteenInterfaces.row4Generators 1 := linearPerm_b_row8
theorem s4_original : BinaryFourAffineImage.linearPerm s =
    DegreeTwoPrimitiveSixteenInterfaces.row4Generators 2 := linearPerm_s_row10
theorem a7_original : BinaryFourAffineImage.linearPerm a =
    DegreeTwoPrimitiveSixteenInterfaces.row7Generators 0 := linearPerm_a_row8
theorem b7_original : BinaryFourAffineImage.linearPerm b =
    DegreeTwoPrimitiveSixteenInterfaces.row7Generators 1 := linearPerm_b_row8
theorem s7_original : BinaryFourAffineImage.linearPerm s =
    DegreeTwoPrimitiveSixteenInterfaces.row7Generators 2 := linearPerm_s_row10
theorem d7_original : BinaryFourAffineImage.linearPerm d =
    DegreeTwoPrimitiveSixteenInterfaces.row7Generators 3 := by
  apply Equiv.ext; intro x; revert x; decide +kernel

def linearGenerators4 : Fin 3 → LinearGroup := ![a, b, s]
def linearGenerators7 : Fin 4 → LinearGroup := ![a, b, s, d]
abbrev R4 : Subgroup LinearGroup := Subgroup.closure (Set.range linearGenerators4)
abbrev R7 : Subgroup LinearGroup := Subgroup.closure (Set.range linearGenerators7)

theorem a_mem4 : a ∈ R4 := Subgroup.subset_closure ⟨0, rfl⟩
theorem b_mem4 : b ∈ R4 := Subgroup.subset_closure ⟨1, rfl⟩
theorem s_mem4 : s ∈ R4 := Subgroup.subset_closure ⟨2, rfl⟩
theorem a_mem7 : a ∈ R7 := Subgroup.subset_closure ⟨0, rfl⟩
theorem b_mem7 : b ∈ R7 := Subgroup.subset_closure ⟨1, rfl⟩
theorem s_mem7 : s ∈ R7 := Subgroup.subset_closure ⟨2, rfl⟩
theorem d_mem7 : d ∈ R7 := Subgroup.subset_closure ⟨3, rfl⟩

theorem R4_le_R7 : R4 ≤ R7 := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact a_mem7
  · exact b_mem7
  · exact s_mem7

/-- Projection onto one of the two ternary-character planes. -/
def projection (x : Vector) : Vector := x + (a * b) x + ((a * b) ^ 2) x
def seed (x : Vector) : Vector := if projection x = 0 then s x else projection x
def orbitBasis (x : Vector) : Fin 4 → Vector :=
  ![seed x, a (seed x), s (seed x), a (s (seed x))]
def orbitCombination (x : Vector) (k : Fin 16) : Vector :=
  ∑ i : Fin 4, if k.val.testBit i.val then orbitBasis x i else 0

theorem orbit_spans : ∀ x : Vector, x ≠ 0 → ∀ y : Vector,
    ∃ k : Fin 16, orbitCombination x k = y := by decide +kernel

theorem irreducible4 : AffineModel.Irreducible R4 := by
  intro S hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  have hx : ∃ x ∈ S, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hbot
    apply le_antisymm _ bot_le
    intro x hx
    exact AddSubgroup.mem_bot.mpr (h x hx)
  obtain ⟨x, hx, hx0⟩ := hx
  have hp : projection x ∈ S :=
    S.add_mem (S.add_mem hx (hS (a * b) (R4.mul_mem a_mem4 b_mem4) x hx))
      (hS ((a * b) ^ 2) (R4.pow_mem (R4.mul_mem a_mem4 b_mem4) 2) x hx)
  have hs : seed x ∈ S := by
    unfold seed
    split
    · exact hS s s_mem4 x hx
    · exact hp
  have hb : ∀ i : Fin 4, orbitBasis x i ∈ S := by
    intro i
    fin_cases i
    · exact hs
    · exact hS a a_mem4 _ hs
    · exact hS s s_mem4 _ hs
    · exact hS a a_mem4 _ (hS s s_mem4 _ hs)
  apply top_unique
  intro y _hy
  obtain ⟨k, hk⟩ := orbit_spans x hx0 y
  rw [← hk]
  unfold orbitCombination
  apply S.sum_mem
  intro i _hi
  split
  · exact hb i
  · exact S.zero_mem

theorem irreducible7 : AffineModel.Irreducible R7 := by
  intro S hS
  exact irreducible4 S (fun r hr x hx ↦ hS r (R4_le_R7 hr) x hx)

end PrimitiveAffineDegreeTwoPrimitiveSixteenRows4And7LinearRelations
end SymmetricSubgroupAsymptotics

end

end

section

/-! Exact original linear maps and projective spread charts for rows12/14.
Only the displayed four-bit actions and their five-label images are checked.
The first generator in each row cycles all fifteen nonzero vectors. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPrimitiveSixteenRows12And14LinearRelations

open BinaryFourProjectiveSpread
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

abbrev alpha := BinaryFiveFrameRepresentation.cycle
def beta12 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
def beta14 : Equiv.Perm (Fin 5) :=
  alpha⁻¹ * BinaryFiveFrameRepresentation.transposition * alpha *
    BinaryFiveFrameRepresentation.transposition

/-- Columns [1,6,9,3] put the row12 planes in the canonical label order. -/
def chart12 : LinearGroup where
  toFun v := ![v 0 + v 2 + v 3, v 1 + v 3, v 1, v 2]
  invFun v := ![v 0 + v 1 + v 2 + v 3, v 2, v 3, v 1 + v 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

/-- Columns [1,12,6,5] give the same five projective labels for row14. -/
def chart14 : LinearGroup where
  toFun v := ![v 0 + v 3, v 2, v 1 + v 2 + v 3, v 1]
  invFun v := ![v 0 + v 1 + v 2 + v 3, v 3, v 1, v 1 + v 2 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def a12 : LinearGroup where
  toFun v := ![v 0 + v 1, v 2, v 3, v 0]
  invFun v := ![v 3, v 0 + v 3, v 1, v 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def b12 : LinearGroup where
  toFun v := ![v 0 + v 1, v 1, v 2, v 1 + v 2 + v 3]
  invFun v := ![v 0 + v 1, v 1, v 2, v 1 + v 2 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def a14 : LinearGroup where
  toFun v := ![v 1 + v 2, v 0 + v 1, v 0 + v 1 + v 3, v 1]
  invFun v := ![v 1 + v 3, v 3, v 0 + v 3, v 1 + v 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

def b14 : LinearGroup where
  toFun v := ![v 0 + v 2, v 1 + v 3, v 0, v 1]
  invFun v := ![v 2, v 3, v 0 + v 2, v 1 + v 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_add' := by decide +kernel
  map_smul' := by decide +kernel

theorem a12_original : BinaryFourAffineImage.linearPerm a12 =
    DegreeTwoPrimitiveSixteenInterfaces.row12Generators 0 := by
  apply Equiv.ext; intro x; revert x; decide +kernel
theorem b12_original : BinaryFourAffineImage.linearPerm b12 =
    DegreeTwoPrimitiveSixteenInterfaces.row12Generators 1 := by
  apply Equiv.ext; intro x; revert x; decide +kernel
theorem a14_original : BinaryFourAffineImage.linearPerm a14 =
    DegreeTwoPrimitiveSixteenInterfaces.row14Generators 0 := by
  apply Equiv.ext; intro x; revert x; decide +kernel
theorem b14_original : BinaryFourAffineImage.linearPerm b14 =
    DegreeTwoPrimitiveSixteenInterfaces.row14Generators 1 := by
  apply Equiv.ext; intro x; revert x; decide +kernel

theorem a12_spread : ∀ i, planeAction a12 (spread chart12 i) = spread chart12 (alpha i) := by
  decide +kernel
theorem b12_spread : ∀ i, planeAction b12 (spread chart12 i) = spread chart12 (beta12 i) := by
  decide +kernel
theorem a14_spread : ∀ i, planeAction a14 (spread chart14 i) = spread chart14 (alpha i) := by
  decide +kernel
theorem b14_spread : ∀ i, planeAction b14 (spread chart14 i) = spread chart14 (beta14 i) := by
  decide +kernel

theorem a12_orbit : ∀ x : Vector, x ≠ 0 → ∀ y : Vector, y ≠ 0 →
    ∃ k : Fin 15, (a12 ^ k.val) x = y := by decide +kernel

theorem a14_orbit : ∀ x : Vector, x ≠ 0 → ∀ y : Vector, y ≠ 0 →
    ∃ k : Fin 15, (a14 ^ k.val) x = y := by decide +kernel

/-- A transitive nonzero cyclic orbit proves irreducibility of any actual
linear subgroup containing that generator. -/
theorem irreducible_of_nonzero_orbit (R : Subgroup LinearGroup)
    (a : LinearGroup) (ha : a ∈ R) {n : ℕ}
    (horbit : ∀ x : Vector, x ≠ 0 → ∀ y : Vector, y ≠ 0 →
      ∃ k : Fin n, (a ^ k.val) x = y) : AffineModel.Irreducible R := by
  intro S hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  have hx : ∃ x ∈ S, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hbot
    apply le_antisymm _ bot_le
    intro x hx
    exact AddSubgroup.mem_bot.mpr (h x hx)
  obtain ⟨x, hx, hx0⟩ := hx
  apply top_unique
  intro y _hy
  by_cases hy0 : y = 0
  · rw [hy0]; exact S.zero_mem
  obtain ⟨k, hk⟩ := horbit x hx0 y hy0
  rw [← hk]
  exact hS (a ^ k.val) (R.pow_mem ha k.val) x hx

theorem symmetric_generators :
    Subgroup.closure ({alpha, beta12} : Set (Equiv.Perm (Fin 5))) = ⊤ := by
  simpa only [show finRotate 5 (3 : Fin 5) = 4 from rfl] using!
    Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate_of_le (by decide : 2 ≤ 5))
      (support_finRotate_of_le (by decide : 2 ≤ 5)) (3 : Fin 5)

theorem alpha_even : alpha ∈ alternatingGroup (Fin 5) := by
  apply Equiv.Perm.mem_alternatingGroup.mpr
  norm_num [BinaryFiveFrameRepresentation.cycle, sign_finRotate]

theorem alternating_generators :
    Subgroup.closure ({alpha, beta14} : Set (Equiv.Perm (Fin 5))) = alternatingGroup (Fin 5) := by
  apply involutionCommutatorClosure_eq_alternating (by norm_num)
    alpha BinaryFiveFrameRepresentation.transposition (Equiv.swap_inv _ _)
  · simpa only [show finRotate 5 (0 : Fin 5) = 1 from rfl] using!
      Equiv.Perm.closure_cycle_adjacent_swap
        (isCycle_finRotate_of_le (by decide : 2 ≤ 5))
        (support_finRotate_of_le (by decide : 2 ≤ 5)) (0 : Fin 5)
  · exact alpha_even
  · intro h
    have hh := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) h
    change (1 : Fin 5) = 0 at hh
    exact (by decide : (1 : Fin 5) ≠ 0) hh

theorem beta14_even : beta14 ∈ alternatingGroup (Fin 5) := by
  rw [← alternating_generators]
  exact Subgroup.subset_closure (by simp)

end PrimitiveAffineDegreeTwoPrimitiveSixteenRows12And14LinearRelations
end SymmetricSubgroupAsymptotics

end

end
