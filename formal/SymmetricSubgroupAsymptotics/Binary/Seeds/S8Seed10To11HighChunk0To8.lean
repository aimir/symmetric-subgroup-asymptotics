import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed10To15NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.FiniteNormalizerExtensionWordFamily
import Mathlib.Data.Fin.VecNotation
section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed10HighChunk3
open S8Seed10LeftCosets

def indices : Fin 13 → Fin 118 := ![40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![6, 3, 0, 5, 2, 7, 4, 1]))) else (if i.val < 9 then (if i.val < 7 then ![6, 3, 0, 5, 2, 7, 4, 1] else (if i.val < 8 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1]) else (if i.val < 12 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![2, 7, 4, 1, 6, 3, 0, 5]))) else (if i.val < 9 then (if i.val < 7 then ![2, 7, 4, 1, 6, 3, 0, 5] else (if i.val < 8 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![0, 7, 6, 1, 4, 3, 2, 5])) else (if i.val < 11 then (if i.val < 10 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![0, 7, 6, 1, 4, 3, 2, 5]) else (if i.val < 12 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![0, 7, 6, 1, 4, 3, 2, 5]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed10NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T10.generators

def forwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))]) else (if i.val < 12 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))]))))

def backwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))))) else (if i.val < 4 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.inv (.generator 0)))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 2) (.generator 0)))) else (if i.val < 5 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.inv (.generator 2)) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 0)) (.inv (.generator 0))))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.inv (.generator 1))))) (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 1))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 2) (.generator 0)))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 2) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 2) (.generator 0)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.inv (.generator 2))) (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (forwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (backwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T10.generators BinaryMenuCayley8T10.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
  rw [BinaryMenuCayley8T10.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T10.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T10.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T10.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed10HighChunk3
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed10HighChunk4
open S8Seed10LeftCosets

def indices : Fin 13 → Fin 118 := ![53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 3, 6, 5, 4, 7, 2, 1] else (if i.val < 2 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![0, 3, 6, 5, 4, 7, 2, 1] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![6, 3, 0, 5, 2, 7, 4, 1] else (if i.val < 8 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![6, 3, 0, 5, 2, 7, 4, 1])) else (if i.val < 11 then (if i.val < 10 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]) else (if i.val < 12 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 7, 6, 1, 4, 3, 2, 5] else (if i.val < 2 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![0, 7, 6, 1, 4, 3, 2, 5] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![2, 7, 4, 1, 6, 3, 0, 5] else (if i.val < 8 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![2, 7, 4, 1, 6, 3, 0, 5])) else (if i.val < 11 then (if i.val < 10 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![4, 7, 6, 5, 0, 3, 2, 1]) else (if i.val < 12 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed10NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T10.generators

def forwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else (if i.val < 2 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 8 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))))

def backwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 2) (.mul (.generator 0) (.generator 2))) (.mul (.generator 0) (.mul (.generator 2) (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 2)) (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.inv (.generator 2)) (.inv (.generator 0)))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 2)) (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0))))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.generator 0)))) (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.generator 0)))) (.mul (.mul (.inv (.generator 2)) (.mul (.inv (.generator 0)) (.generator 2))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 2)) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 2) (.inv (.generator 0)))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.generator 0)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0))))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (forwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (backwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T10.generators BinaryMenuCayley8T10.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
  rw [BinaryMenuCayley8T10.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T10.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T10.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T10.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed10HighChunk4
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed10HighChunk5
open S8Seed10LeftCosets

def indices : Fin 13 → Fin 118 := ![66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![6, 3, 0, 5, 2, 7, 4, 1] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![6, 3, 0, 5, 2, 7, 4, 1]))) else (if i.val < 9 then (if i.val < 7 then ![6, 3, 0, 5, 2, 7, 4, 1] else (if i.val < 8 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1]) else (if i.val < 12 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![0, 3, 6, 5, 4, 7, 2, 1]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![2, 7, 4, 1, 6, 3, 0, 5] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![2, 7, 4, 1, 6, 3, 0, 5]))) else (if i.val < 9 then (if i.val < 7 then ![2, 7, 4, 1, 6, 3, 0, 5] else (if i.val < 8 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![0, 7, 6, 1, 4, 3, 2, 5]) else (if i.val < 12 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![0, 7, 6, 1, 4, 3, 2, 5]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed10NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T10.generators

def forwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))]))))

def backwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 2) (.generator 0)))))) else (if i.val < 4 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.generator 1) (.mul (.generator 2) (.inv (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 0)))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 2) (.generator 0)))) else (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 0))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.inv (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 2)) (.generator 0)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.inv (.generator 1))))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.generator 0) (.generator 0)))))) else (if i.val < 12 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.inv (.generator 0)))) (.mul (.generator 1) (.mul (.generator 2) (.generator 0)))) else (.mul (.generator 2) (.generator 0))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (forwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (backwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T10.generators BinaryMenuCayley8T10.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
  rw [BinaryMenuCayley8T10.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T10.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T10.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T10.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed10HighChunk5
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed10HighChunk6
open S8Seed10LeftCosets

def indices : Fin 13 → Fin 118 := ![79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![6, 3, 0, 5, 2, 7, 4, 1])) else (if i.val < 4 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 8 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![6, 3, 0, 5, 2, 7, 4, 1]) else (if i.val < 12 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![2, 7, 4, 1, 6, 3, 0, 5])) else (if i.val < 4 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 5 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 8 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![2, 7, 4, 1, 6, 3, 0, 5]) else (if i.val < 12 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![4, 7, 6, 5, 0, 3, 2, 1]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed10NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T10.generators

def forwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))))

def backwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 0))) (.mul (.generator 1) (.mul (.generator 0) (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 2))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 2)) (.generator 0)) (.mul (.generator 0) (.generator 0)))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0)))))) else (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 2) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.generator 2) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0)))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (forwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (backwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T10.generators BinaryMenuCayley8T10.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
  rw [BinaryMenuCayley8T10.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T10.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T10.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T10.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed10HighChunk6
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed10HighChunk7
open S8Seed10LeftCosets

def indices : Fin 13 → Fin 118 := ![92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1])) else (if i.val < 4 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 5 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![0, 3, 6, 5, 4, 7, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 8 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![0, 3, 6, 5, 4, 7, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1]) else (if i.val < 12 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![0, 7, 6, 1, 4, 3, 2, 5])) else (if i.val < 4 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 5 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![0, 7, 6, 1, 4, 3, 2, 5]))) else (if i.val < 9 then (if i.val < 7 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 8 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![0, 7, 6, 1, 4, 3, 2, 5])) else (if i.val < 11 then (if i.val < 10 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![0, 7, 6, 1, 4, 3, 2, 5]) else (if i.val < 12 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![4, 7, 6, 5, 0, 3, 2, 1]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed10NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T10.generators

def forwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))]) else (if i.val < 12 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))))

def backwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 2)) (.inv (.generator 1))) (.mul (.generator 0) (.generator 0)))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 1) (.inv (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 2))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0)))) else (if i.val < 8 then (.mul (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 1)) (.inv (.generator 0))) (.mul (.generator 2) (.mul (.generator 2) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 2) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.inv (.generator 0))))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 1) (.mul (.generator 2) (.inv (.generator 0))))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (forwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (backwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T10.generators BinaryMenuCayley8T10.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
  rw [BinaryMenuCayley8T10.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T10.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T10.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T10.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed10HighChunk7
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed10HighChunk8
open S8Seed10LeftCosets

def indices : Fin 13 → Fin 118 := ![105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![0, 3, 6, 5, 4, 7, 2, 1] else (if i.val < 5 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![4, 7, 6, 5, 0, 3, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 8 then ![0, 3, 6, 5, 4, 7, 2, 1] else ![0, 3, 6, 5, 4, 7, 2, 1])) else (if i.val < 11 then (if i.val < 10 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![6, 3, 0, 5, 2, 7, 4, 1]) else (if i.val < 12 then ![6, 3, 0, 5, 2, 7, 4, 1] else ![6, 3, 0, 5, 2, 7, 4, 1]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 2 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![4, 7, 6, 5, 0, 3, 2, 1])) else (if i.val < 4 then ![0, 7, 6, 1, 4, 3, 2, 5] else (if i.val < 5 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![4, 7, 6, 5, 0, 3, 2, 1]))) else (if i.val < 9 then (if i.val < 7 then ![4, 7, 6, 5, 0, 3, 2, 1] else (if i.val < 8 then ![0, 7, 6, 1, 4, 3, 2, 5] else ![0, 7, 6, 1, 4, 3, 2, 5])) else (if i.val < 11 then (if i.val < 10 then ![4, 7, 6, 5, 0, 3, 2, 1] else ![2, 7, 4, 1, 6, 3, 0, 5]) else (if i.val < 12 then ![2, 7, 4, 1, 6, 3, 0, 5] else ![2, 7, 4, 1, 6, 3, 0, 5]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed10NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T10.generators

def forwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 8 then ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))] else ![(.generator 0), (.mul (.inv (.generator 1)) (.generator 0))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]))))

def backwardWords (i : Fin 13) : Fin 2 → FiniteGeneratorWord (Fin 2) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 2 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))])) else (if i.val < 4 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else (if i.val < 5 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else (if i.val < 8 then ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))] else ![(.generator 0), (.mul (.generator 0) (.inv (.generator 1)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0)))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]) else (if i.val < 12 then ![(.generator 0), (.mul (.generator 0) (.generator 1))] else ![(.generator 0), (.mul (.generator 0) (.generator 1))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 1) (.inv (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 2) (.generator 0)))) else (.mul (.mul (.generator 2) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.generator 2) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0)))) else (if i.val < 5 then (.mul (.mul (.generator 2) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0)))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 1)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 0)))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.generator 2) (.generator 0)) else (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0))))) else (if i.val < 12 then (.mul (.generator 2) (.generator 0)) else (.mul (.mul (.generator 2) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0)))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (forwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 2),
    (backwardWords i j).eval BinaryMenuCayley8T10.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T10.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T10.generators BinaryMenuCayley8T10.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
  rw [BinaryMenuCayley8T10.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T10.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T10.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T10.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed10NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed10HighChunk8
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk0
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![6, 5, 0, 7, 2, 1, 4, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![6, 5, 0, 7, 2, 1, 4, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![6, 5, 0, 7, 2, 1, 4, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![2, 5, 4, 7, 6, 1, 0, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![2, 5, 4, 7, 6, 1, 0, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![2, 5, 4, 7, 6, 1, 0, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))) (.mul (.mul (.generator 2) (.generator 3)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 3)))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.inv (.generator 3))))) (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 3))) (.mul (.generator 0) (.mul (.generator 3) (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 0)) (.generator 3)))) (.mul (.mul (.inv (.generator 0)) (.generator 3)) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 2) (.generator 0)))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))) (.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))) (.mul (.inv (.generator 3)) (.mul (.generator 0) (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))) else (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.inv (.generator 3)) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.inv (.generator 3)) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))) else (.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.generator 0))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk0
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk1
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))) (.mul (.mul (.generator 2) (.mul (.generator 0) (.inv (.generator 2)))) (.mul (.generator 0) (.mul (.generator 3) (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 3)))) (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 3))) (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.generator 3) (.inv (.generator 0)))) (.mul (.generator 1) (.mul (.generator 3) (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.generator 0) (.generator 3))) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.inv (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 2))) (.mul (.generator 0) (.mul (.generator 3) (.generator 0))))) else (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.generator 0)))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0)))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk1
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk2
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![2, 1, 0, 7, 6, 5, 4, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![2, 1, 0, 7, 6, 5, 4, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.generator 1) (.mul (.inv (.generator 3)) (.inv (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.generator 1) (.mul (.generator 3) (.inv (.generator 0))))) else (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 0)))) (.mul (.generator 1) (.mul (.inv (.generator 3)) (.generator 0))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 3))) (.mul (.generator 0) (.generator 0)))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.mul (.inv (.generator 2)) (.generator 0)))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 0))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk2
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk3
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![2, 1, 0, 7, 6, 5, 4, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![2, 1, 0, 7, 6, 5, 4, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 3) (.generator 0)))) else (if i.val < 2 then (.mul (.mul (.generator 3) (.inv (.generator 0))) (.mul (.generator 2) (.mul (.generator 3) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.generator 0)))))) else (if i.val < 4 then (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 0) (.mul (.inv (.generator 2)) (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 2) (.mul (.generator 2) (.generator 0)))) else (if i.val < 8 then (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.inv (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 3) (.generator 0)))) else (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 3) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.generator 0) (.inv (.generator 3)))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 2)) (.generator 0))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk3
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk4
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![6, 5, 0, 7, 2, 1, 4, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![2, 5, 4, 7, 6, 1, 0, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 3) (.mul (.inv (.generator 0)) (.inv (.generator 2)))) (.mul (.inv (.generator 0)) (.mul (.generator 3) (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.inv (.generator 2))))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0))))))) else (if i.val < 4 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.inv (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.mul (.generator 2) (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.generator 0)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))) (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 2))) (.mul (.generator 0) (.mul (.inv (.generator 2)) (.generator 0))))) else (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0)))))) else (if i.val < 12 then (.mul (.generator 3) (.generator 0)) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk4
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk5
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![2, 1, 0, 7, 6, 5, 4, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![6, 5, 0, 7, 2, 1, 4, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![2, 1, 0, 7, 6, 5, 4, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![2, 5, 4, 7, 6, 1, 0, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))))) else (if i.val < 4 then (.mul (.mul (.generator 3) (.mul (.generator 3) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.generator 3) (.inv (.generator 0))))) else (if i.val < 5 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.inv (.generator 0))))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 2))) (.mul (.generator 0) (.mul (.inv (.generator 2)) (.inv (.generator 0)))))) else (if i.val < 8 then (.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 2) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.mul (.inv (.generator 2)) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 3) (.inv (.generator 0))) (.mul (.generator 3) (.mul (.generator 0) (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.mul (.inv (.generator 1)) (.inv (.generator 0))))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.inv (.generator 3)) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))) else (if i.val < 12 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 3) (.mul (.generator 0) (.generator 0))))) else (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 0))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk5
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk6
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 2)) (.generator 0)))) else (if i.val < 2 then (.mul (.mul (.generator 3) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 0))))) else (.mul (.mul (.generator 3) (.inv (.generator 2))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 0)))))) else (if i.val < 4 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.inv (.generator 2)) (.generator 0)))) else (if i.val < 5 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 1)))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 3) (.generator 0))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.inv (.generator 2)) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 2) (.generator 0)))) else (if i.val < 8 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 0)))) else (.mul (.mul (.generator 3) (.mul (.inv (.generator 2)) (.inv (.generator 2)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 0)))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.inv (.generator 2))) (.mul (.generator 0) (.mul (.inv (.generator 2)) (.inv (.generator 0)))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.generator 3) (.mul (.generator 3) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))) else (.mul (.mul (.generator 3) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.generator 2) (.inv (.generator 0)))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk6
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk7
open S8Seed11LeftCosets

def indices : Fin 13 → Fin 108 := ![92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]

def images (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![6, 5, 0, 7, 2, 1, 4, 3] else ![2, 1, 0, 7, 6, 5, 4, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

def inverseImages (i : Fin 13) : Fin 8 → Fin 8 :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 4 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 5 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))) else (if i.val < 9 then (if i.val < 7 then ![0, 1, 6, 7, 4, 5, 2, 3] else (if i.val < 8 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3])) else (if i.val < 11 then (if i.val < 10 then ![2, 5, 4, 7, 6, 1, 0, 3] else ![2, 1, 0, 7, 6, 5, 4, 3]) else (if i.val < 12 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![0, 1, 6, 7, 4, 5, 2, 3]))))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 13) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 13) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 13) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 13) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))] else ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def backwardWords (i : Fin 13) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 4 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 5 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))) else (if i.val < 9 then (if i.val < 7 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else (if i.val < 8 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))])) else (if i.val < 11 then (if i.val < 10 then ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))]) else (if i.val < 12 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))]))))

def inclusionWords (i : Fin 13) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))) else (if i.val < 2 then (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.inv (.generator 2)) (.mul (.generator 0) (.inv (.generator 3)))) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))))))) else (if i.val < 4 then (.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.mul (.generator 1) (.inv (.generator 3))) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))))) else (if i.val < 5 then (.mul (.mul (.mul (.generator 3) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0)))))))) else (if i.val < 9 then (if i.val < 7 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.inv (.generator 0))))) else (if i.val < 8 then (.mul (.mul (.generator 3) (.mul (.inv (.generator 3)) (.inv (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.inv (.generator 0))))) else (.mul (.mul (.mul (.generator 3) (.generator 3)) (.mul (.inv (.generator 2)) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0))))))) else (if i.val < 11 then (if i.val < 10 then (.mul (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.generator 1) (.generator 0)))) else (.mul (.mul (.generator 3) (.mul (.generator 3) (.generator 0))) (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.generator 1) (.generator 0))))) else (if i.val < 12 then (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 0)))) else (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))))))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 13) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 13) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 13, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 13, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 13,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 13) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 13) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 13) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 13) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 13) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk7
end

end

section

/-! One selected bounded family of actual larger binary extensions.
All ordinary words, power equations, seed nonmembership and permutation
coordinates are checked by Lean's kernel. No root-order flag is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed11HighChunk8
open S8Seed11LeftCosets

def indices : Fin 3 → Fin 108 := ![105, 106, 107]

def images (i : Fin 3) : Fin 8 → Fin 8 :=
  (if i.val < 1 then ![2, 1, 0, 7, 6, 5, 4, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![6, 5, 0, 7, 2, 1, 4, 3]))

def inverseImages (i : Fin 3) : Fin 8 → Fin 8 :=
  (if i.val < 1 then ![2, 1, 0, 7, 6, 5, 4, 3] else (if i.val < 2 then ![0, 1, 6, 7, 4, 5, 2, 3] else ![2, 5, 4, 7, 6, 1, 0, 3]))

set_option maxHeartbeats 1000000 in
private theorem left_checked : ∀ (i : Fin 3) (x : Fin 8),
    inverseImages i (images i x) = x := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem right_checked : ∀ (i : Fin 3) (x : Fin 8),
    images i (inverseImages i x) = x := by decide +kernel

def elements (i : Fin 3) : Ambient where
  toFun := images i
  invFun := inverseImages i
  left_inv := left_checked i
  right_inv := right_checked i

def sourceGenerators (i : Fin 3) : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed11NormalizerRoots.roots (indices i)))
    BinaryMenuCayley8T11.generators

def forwardWords (i : Fin 3) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))]))

def backwardWords (i : Fin 3) : Fin 3 → FiniteGeneratorWord (Fin 3) :=
  (if i.val < 1 then ![(.generator 0), (.inv (.generator 1)), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))] else (if i.val < 2 then ![(.generator 0), (.inv (.generator 1)), (.inv (.generator 2))] else ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))]))

def inclusionWords (i : Fin 3) : FiniteGeneratorWord (Fin 4) :=
  (if i.val < 1 then (.mul (.generator 3) (.generator 0)) else (if i.val < 2 then (.mul (.mul (.generator 3) (.inv (.generator 3))) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0))))) else (.mul (.generator 3) (.generator 0))))

set_option maxHeartbeats 1000000 in
private theorem forward_checked : ∀ (i : Fin 3) (j : Fin 3),
    (forwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)) (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem backward_checked : ∀ (i : Fin 3) (j : Fin 3),
    (backwardWords i j).eval BinaryMenuCayley8T11.generators =
      (MulAut.conj (elements i)).symm (BinaryMenuCayley8T11.generators j) := by
  intro i j
  apply Equiv.ext
  intro x
  revert i j x
  decide +kernel

def normalizerCertificate (i : Fin 3) :
    FiniteGeneratorEquivWordCertificate (MulAut.conj (elements i))
      BinaryMenuCayley8T11.generators BinaryMenuCayley8T11.generators where
  forward := { words := forwardWords i, equations := forward_checked i }
  backward := { words := backwardWords i, equations := backward_checked i }

set_option maxHeartbeats 1000000 in
private theorem powers_checked : ∀ i : Fin 3, elements i ^ (2 ^ 3) = 1 := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem outside_checked : ∀ i : Fin 3, elements i ∉ H := by
  intro i
  change elements i ∉ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
  rw [BinaryMenuCayley8T11.certificate.mem_closure_iff]
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inclusion_checked : ∀ i : Fin 3,
    (inclusionWords i).eval (sourceGenerators i) = elements i := by
  intro i
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def family : FiniteNormalizerExtensionWordFamily
    BinaryMenuCayley8T11.generators sourceGenerators 2 3 where
  elements := elements
  normalizer := normalizerCertificate
  power_eq_one := powers_checked
  outside_seed := outside_checked
  inclusionWords := inclusionWords
  inclusion_eq := inclusion_checked

theorem source_closure (i : Fin 3) :
    Subgroup.closure (Set.range (sourceGenerators i)) =
      H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

abbrev extendedSeed (i : Fin 3) : Subgroup Ambient := family.extension i

theorem extended_isPGroup (i : Fin 3) : IsPGroup 2 (extendedSeed i) :=
  family.extension_isPGroup (IsPGroup.of_card (n := 4) BinaryMenuCayley8T11.exact_card) i

theorem extended_card_gt (i : Fin 3) : 16 < Nat.card (extendedSeed i) := by
  have h := family.card_lt_extension i
  rw [BinaryMenuCayley8T11.exact_card] at h
  exact h

theorem extended_le_adjoin (i : Fin 3) : extendedSeed i ≤
    H ⊔ Subgroup.closure {representatives (S8Seed11NormalizerRoots.roots (indices i))} := by
  have h := family.extension_le_source i (by rw [source_closure]; exact le_sup_left)
  rw [source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed11HighChunk8
end

end
