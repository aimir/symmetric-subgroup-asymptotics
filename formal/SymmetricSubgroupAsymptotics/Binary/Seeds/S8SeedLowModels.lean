import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed4NormalizerRoots
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorEquivWordCertificate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed5NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed6To7NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.FiniteSubgroupJoinWords
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed8To9NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed16To20NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed21To31NormalizerRoots
section

/-! Actual displayed low rows. Identity padding only gives a common word
alphabet; every original-seed inclusion is certified by ordinary words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowModels
open S8Seed4LeftCosets

private def permutation0_0 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation0_1 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation0_2 : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation1_0 : Ambient where
  toFun := ![1, 2, 0, 3, 4, 7, 5, 6]
  invFun := ![2, 0, 1, 3, 4, 6, 7, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation1_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation1_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation2_0 : Ambient where
  toFun := ![7, 5, 6, 4, 3, 1, 2, 0]
  invFun := ![7, 5, 6, 4, 3, 1, 2, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation2_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation2_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation3_0 : Ambient where
  toFun := ![7, 4, 6, 5, 1, 3, 2, 0]
  invFun := ![7, 4, 6, 5, 1, 3, 2, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation3_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation3_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation4_0 : Ambient where
  toFun := ![7, 6, 3, 2, 5, 4, 1, 0]
  invFun := ![7, 6, 3, 2, 5, 4, 1, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation4_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation4_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation5_0 : Ambient where
  toFun := ![5, 3, 6, 7, 4, 2, 1, 0]
  invFun := ![7, 6, 5, 1, 4, 0, 2, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation5_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation5_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation6_0 : Ambient where
  toFun := ![6, 3, 7, 1, 5, 4, 0, 2]
  invFun := ![6, 3, 7, 1, 5, 4, 0, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation6_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation6_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation7_0 : Ambient where
  toFun := ![0, 3, 1, 2, 5, 6, 4, 7]
  invFun := ![0, 2, 3, 1, 6, 4, 5, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation7_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation7_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation8_0 : Ambient where
  toFun := ![1, 0, 5, 4, 3, 2, 7, 6]
  invFun := ![1, 0, 5, 4, 3, 2, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation8_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation8_2 : Ambient where
  toFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (i : Fin 9) : Fin 3 → Ambient :=
  (![![permutation0_0, permutation0_1, permutation0_2], ![permutation1_0, permutation1_1, permutation1_2], ![permutation2_0, permutation2_1, permutation2_2], ![permutation3_0, permutation3_1, permutation3_2], ![permutation4_0, permutation4_1, permutation4_2], ![permutation5_0, permutation5_1, permutation5_2], ![permutation6_0, permutation6_1, permutation6_2], ![permutation7_0, permutation7_1, permutation7_2], ![permutation8_0, permutation8_1, permutation8_2]] : Fin 9 → Fin 3 → Ambient) i

def rows (i : Fin 9) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

def seedWords (i : Fin 9) : Fin 2 → FiniteGeneratorWord (Fin 3) :=
  (![![(.generator 0), (.generator 1)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)]] : Fin 9 → Fin 2 → FiniteGeneratorWord (Fin 3)) i

set_option maxHeartbeats 1000000 in
theorem seed_equation (i : Fin 9) (j : Fin 2) :
    (seedWords i j).eval (generators i) = BinaryMenuCayley8T4.generators j := by
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

theorem seed_le (i : Fin 9) : H ≤ rows i := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g ⟨j, rfl⟩
  rw [←seed_equation i j]
  exact (seedWords i j).eval_mem_closure (generators i)

def zeroCertificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    BinaryMenuCayley8T4.generators (generators 0) where
  forward := {
    words := ![(.generator 0), (.generator 1)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), .one]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem rows_zero : rows 0 = H := by
  have h := zeroCertificate.map_closure_eq
  change H.map (MonoidHom.id Ambient) = rows 0 at h
  rw [Subgroup.map_id] at h
  exact h.symm

end SymmetricSubgroupAsymptotics.S8Seed4LowModels
end

end

section

/-! Actual displayed low rows. Identity padding only gives a common word
alphabet; every original-seed inclusion is certified by ordinary words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowModels
open S8Seed5LeftCosets

private def permutation0_0 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation0_1 : Ambient where
  toFun := ![6, 5, 4, 1, 0, 7, 2, 3]
  invFun := ![4, 3, 6, 7, 2, 1, 0, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation0_2 : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation1_0 : Ambient where
  toFun := ![2, 6, 0, 7, 5, 1, 3, 4]
  invFun := ![2, 5, 0, 6, 7, 4, 1, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation1_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation1_2 : Ambient where
  toFun := ![6, 5, 4, 1, 0, 7, 2, 3]
  invFun := ![4, 3, 6, 7, 2, 1, 0, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation2_0 : Ambient where
  toFun := ![6, 7, 4, 2, 5, 0, 3, 1]
  invFun := ![5, 7, 3, 6, 2, 4, 0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation2_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation2_2 : Ambient where
  toFun := ![6, 5, 4, 1, 0, 7, 2, 3]
  invFun := ![4, 3, 6, 7, 2, 1, 0, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation3_0 : Ambient where
  toFun := ![2, 4, 0, 1, 5, 7, 3, 6]
  invFun := ![2, 3, 0, 6, 1, 4, 7, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation3_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation3_2 : Ambient where
  toFun := ![6, 5, 4, 1, 0, 7, 2, 3]
  invFun := ![4, 3, 6, 7, 2, 1, 0, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation4_0 : Ambient where
  toFun := ![1, 3, 7, 2, 6, 0, 4, 5]
  invFun := ![5, 0, 3, 1, 6, 7, 4, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation4_1 : Ambient where
  toFun := ![1, 2, 7, 4, 5, 6, 3, 0]
  invFun := ![7, 0, 1, 6, 3, 4, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def permutation4_2 : Ambient where
  toFun := ![4, 3, 6, 7, 2, 1, 0, 5]
  invFun := ![6, 5, 4, 1, 0, 7, 2, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def generators (i : Fin 5) : Fin 3 → Ambient :=
  (![![permutation0_0, permutation0_1, permutation0_2], ![permutation1_0, permutation1_1, permutation1_2], ![permutation2_0, permutation2_1, permutation2_2], ![permutation3_0, permutation3_1, permutation3_2], ![permutation4_0, permutation4_1, permutation4_2]] : Fin 5 → Fin 3 → Ambient) i

def rows (i : Fin 5) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

def seedWords (i : Fin 5) : Fin 2 → FiniteGeneratorWord (Fin 3) :=
  (![![(.generator 0), (.generator 1)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.generator 2)], ![(.generator 1), (.inv (.generator 2))]] : Fin 5 → Fin 2 → FiniteGeneratorWord (Fin 3)) i

set_option maxHeartbeats 1000000 in
theorem seed_equation (i : Fin 5) (j : Fin 2) :
    (seedWords i j).eval (generators i) = BinaryMenuCayley8T5.generators j := by
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

theorem seed_le (i : Fin 5) : H ≤ rows i := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g ⟨j, rfl⟩
  rw [←seed_equation i j]
  exact (seedWords i j).eval_mem_closure (generators i)

def zeroCertificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    BinaryMenuCayley8T5.generators (generators 0) where
  forward := {
    words := ![(.generator 0), (.generator 1)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), .one]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem rows_zero : rows 0 = H := by
  have h := zeroCertificate.map_closure_eq
  change H.map (MonoidHom.id Ambient) = rows 0 at h
  rw [Subgroup.map_id] at h
  exact h.symm

end SymmetricSubgroupAsymptotics.S8Seed5LowModels
end

end

section

/-! The seed and two literal low candidates above original8T6. This module
defines actual root adjunctions and proves inclusions; it assumes no coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed6LowModels
open S8Seed6LeftCosets

def rootGenerators (k : Fin 108) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed6NormalizerRoots.roots k))
    BinaryMenuCayley8T6.generators

def generators : Fin 3 → Fin 3 → Ambient :=
  ![rootGenerators 0, rootGenerators 37, rootGenerators 71]

def rows (i : Fin 3) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

theorem root_closure (k : Fin 108) : Subgroup.closure (Set.range (rootGenerators k)) =
    H ⊔ Subgroup.closure {representatives (S8Seed6NormalizerRoots.roots k)} := by
  simp only [rootGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem rows_zero : rows 0 = H := by
  change Subgroup.closure (Set.range (rootGenerators 0)) = H
  rw [root_closure, S8Seed6NormalizerRoots.root_zero_eq_seed]

theorem seed_le_root (k : Fin 108) : H ≤ Subgroup.closure (Set.range (rootGenerators k)) := by
  rw [root_closure]
  exact le_sup_left

theorem seed_le (i : Fin 3) : H ≤ rows i := by
  fin_cases i
  · exact seed_le_root 0
  · exact seed_le_root 37
  · exact seed_le_root 71

end SymmetricSubgroupAsymptotics.S8Seed6LowModels
end

end

section

/-! The original seed, low97 and its actual normalizer conjugate. No
normalizer fixation or overgroup coverage is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed8LowModels
open S8Seed8LeftCosets

def rootGenerators (k : Fin 102) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed8NormalizerRoots.roots k)) BinaryMenuCayley8T8.generators

def generators : Fin 3 → Fin 3 → Ambient :=
  ![rootGenerators 0,rootGenerators 97,
    fun j => (MulAut.conj S8Seed8NormalizerRoots.normalizer) (rootGenerators 97 j)]

def rows (i : Fin 3) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

theorem root_closure (k : Fin 102) : Subgroup.closure (Set.range (rootGenerators k)) =
    H ⊔ Subgroup.closure {representatives (S8Seed8NormalizerRoots.roots k)} := by
  simp only [rootGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

theorem rows_zero : rows 0 = H := by
  change Subgroup.closure (Set.range (rootGenerators 0)) = H
  rw [root_closure,S8Seed8NormalizerRoots.root_zero_eq_seed]

theorem seed_le_root (k : Fin 102) : H ≤ Subgroup.closure (Set.range (rootGenerators k)) := by
  rw [root_closure]
  exact le_sup_left

theorem normalizer_one_definitional :
    MulAut.conj S8Seed8NormalizerRoots.normalizer • rows 1 = rows 2 := by
  change (Subgroup.closure (Set.range (rootGenerators 97))).map
      (MulAut.conj S8Seed8NormalizerRoots.normalizer).toMonoidHom =
    Subgroup.closure (Set.range
      (fun j => (MulAut.conj S8Seed8NormalizerRoots.normalizer) (rootGenerators 97 j)))
  rw [MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext x
  constructor
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨rootGenerators 97 j,⟨j,rfl⟩,rfl⟩

theorem seed_le (i : Fin 3) : H ≤ rows i := by
  fin_cases i
  · exact seed_le_root 0
  · exact seed_le_root 97
  · have h : H.map (MulAut.conj S8Seed8NormalizerRoots.normalizer).toMonoidHom ≤
        (rows 1).map (MulAut.conj S8Seed8NormalizerRoots.normalizer).toMonoidHom :=
      Subgroup.map_mono (seed_le_root 97)
    change MulAut.conj S8Seed8NormalizerRoots.normalizer • H ≤
      MulAut.conj S8Seed8NormalizerRoots.normalizer • rows 1 at h
    rw [S8Seed8NormalizerRoots.normalizes_seed,normalizer_one_definitional] at h
    exact h

end SymmetricSubgroupAsymptotics.S8Seed8LowModels
end

end

section

/-! The original seed, two literal low roots and both actual normalizer conjugates. No
normalizer fixation or overgroup coverage is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed9LowModels
open S8Seed9LeftCosets

def rootGenerators (k : Fin 164) : Fin 5 → Ambient :=
  Matrix.vecCons (representatives (S8Seed9NormalizerRoots.roots k)) BinaryMenuCayley8T9.generators

def generators : Fin 5 → Fin 5 → Ambient :=
  ![rootGenerators 0,rootGenerators 8,rootGenerators 37,
    fun j => (MulAut.conj S8Seed9NormalizerRoots.normalizer) (rootGenerators 8 j),
    fun j => (MulAut.conj S8Seed9NormalizerRoots.normalizer) (rootGenerators 37 j)]

def rows (i : Fin 5) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

theorem root_closure (k : Fin 164) : Subgroup.closure (Set.range (rootGenerators k)) =
    H ⊔ Subgroup.closure {representatives (S8Seed9NormalizerRoots.roots k)} := by
  simp only [rootGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

theorem rows_zero : rows 0 = H := by
  change Subgroup.closure (Set.range (rootGenerators 0)) = H
  rw [root_closure,S8Seed9NormalizerRoots.root_zero_eq_seed]

theorem seed_le_root (k : Fin 164) : H ≤ Subgroup.closure (Set.range (rootGenerators k)) := by
  rw [root_closure]
  exact le_sup_left

theorem normalizer_one_definitional :
    MulAut.conj S8Seed9NormalizerRoots.normalizer • rows 1 = rows 3 := by
  change (Subgroup.closure (Set.range (rootGenerators 8))).map
      (MulAut.conj S8Seed9NormalizerRoots.normalizer).toMonoidHom =
    Subgroup.closure (Set.range
      (fun j => (MulAut.conj S8Seed9NormalizerRoots.normalizer) (rootGenerators 8 j)))
  rw [MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext x
  constructor
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨rootGenerators 8 j,⟨j,rfl⟩,rfl⟩

theorem normalizer_two_definitional :
    MulAut.conj S8Seed9NormalizerRoots.normalizer • rows 2 = rows 4 := by
  change (Subgroup.closure (Set.range (rootGenerators 37))).map
      (MulAut.conj S8Seed9NormalizerRoots.normalizer).toMonoidHom =
    Subgroup.closure (Set.range
      (fun j => (MulAut.conj S8Seed9NormalizerRoots.normalizer) (rootGenerators 37 j)))
  rw [MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext x
  constructor
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨rootGenerators 37 j,⟨j,rfl⟩,rfl⟩

theorem seed_le (i : Fin 5) : H ≤ rows i := by
  fin_cases i
  · exact seed_le_root 0
  · exact seed_le_root 8
  · exact seed_le_root 37
  · have h : H.map (MulAut.conj S8Seed9NormalizerRoots.normalizer).toMonoidHom ≤
        (rows 1).map (MulAut.conj S8Seed9NormalizerRoots.normalizer).toMonoidHom :=
      Subgroup.map_mono (seed_le_root 8)
    change MulAut.conj S8Seed9NormalizerRoots.normalizer • H ≤
      MulAut.conj S8Seed9NormalizerRoots.normalizer • rows 1 at h
    rw [S8Seed9NormalizerRoots.normalizes_seed,normalizer_one_definitional] at h
    exact h
  · have h : H.map (MulAut.conj S8Seed9NormalizerRoots.normalizer).toMonoidHom ≤
        (rows 2).map (MulAut.conj S8Seed9NormalizerRoots.normalizer).toMonoidHom :=
      Subgroup.map_mono (seed_le_root 37)
    change MulAut.conj S8Seed9NormalizerRoots.normalizer • H ≤
      MulAut.conj S8Seed9NormalizerRoots.normalizer • rows 2 at h
    rw [S8Seed9NormalizerRoots.normalizes_seed,normalizer_two_definitional] at h
    exact h

end SymmetricSubgroupAsymptotics.S8Seed9LowModels
end

end

section

/-! Four literal low candidates above original8T18. They are the actual
seed and three displayed root adjunctions; this asserts no completeness. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed18LowModels
open S8Seed18LeftCosets

def rootGenerators (k : Fin 66) : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed18NormalizerRoots.roots k))
    BinaryMenuCayley8T18.generators

def generators : Fin 4 → Fin 6 → Ambient :=
  ![rootGenerators 0, rootGenerators 12, rootGenerators 43, rootGenerators 52]

def rows (i : Fin 4) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

theorem root_closure (k : Fin 66) : Subgroup.closure (Set.range (rootGenerators k)) =
    H ⊔ Subgroup.closure {representatives (S8Seed18NormalizerRoots.roots k)} := by
  simp only [rootGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem rows_zero : rows 0 = H := by
  change Subgroup.closure (Set.range (rootGenerators 0)) = H
  rw [root_closure, S8Seed18NormalizerRoots.root_zero_eq_seed]

theorem seed_le_root (k : Fin 66) : H ≤ Subgroup.closure (Set.range (rootGenerators k)) := by
  rw [root_closure]
  exact le_sup_left

theorem seed_le (i : Fin 4) : H ≤ rows i := by
  fin_cases i
  · exact seed_le_root 0
  · exact seed_le_root 12
  · exact seed_le_root 43
  · exact seed_le_root 52

end SymmetricSubgroupAsymptotics.S8Seed18LowModels
end

end

section

/-! Eight literal low-row candidates above original8T29. Each generator
tuple is an actual root adjunction or its displayed normalizer image.
This definition makes no completeness or numerical order assertion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowModels
open S8Seed29LeftCosets

def rootGenerators (k : Fin 32) : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots k))
    BinaryMenuCayley8T29.generators

def generators : Fin 8 → Fin 6 → Ambient :=
  ![rootGenerators 0, rootGenerators 3, rootGenerators 4, rootGenerators 10,
    rootGenerators 17, rootGenerators 30,
    (fun j => (MulAut.conj S8Seed29NormalizerRoots.normalizer) (rootGenerators 3 j)),
    (fun j => (MulAut.conj S8Seed29NormalizerRoots.normalizer) (rootGenerators 17 j))]

def rows (i : Fin 8) : Subgroup Ambient := Subgroup.closure (Set.range (generators i))

theorem root_closure (k : Fin 32) : Subgroup.closure (Set.range (rootGenerators k)) =
    H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots k)} := by
  simp only [rootGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem rows_zero : rows 0 = H := by
  change Subgroup.closure (Set.range (rootGenerators 0)) = H
  rw [root_closure, S8Seed29NormalizerRoots.root_zero_eq_seed]

theorem normalizer_sq : S8Seed29NormalizerRoots.normalizer *
    S8Seed29NormalizerRoots.normalizer = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

end SymmetricSubgroupAsymptotics.S8Seed29LowModels
end

end
