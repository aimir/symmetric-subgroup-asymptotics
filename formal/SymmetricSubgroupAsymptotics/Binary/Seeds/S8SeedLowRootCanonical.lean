import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed4NormalizerRoots
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineEightTopCatalogueBinding
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed5NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed6To7NormalizerRoots
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorEquivWordCertificate
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed8To9NormalizerRoots
section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot46Canonical
open S8Seed4LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 46)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 46)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 1, 2, 5, 4, 7, 3, 6]
  invFun := ![0, 1, 2, 6, 4, 3, 7, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop21CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 0) (.generator 2))), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 0) (.inv (.generator 1))))), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 0) (.generator 2))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0))), (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.mul (.generator 1) (.generator 0))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 46)}) =
      PrimitiveAffineEightTop21CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 46)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot46Canonical
end

end

section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot160Canonical
open S8Seed4LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 160)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 160)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 3, 1, 2, 4, 7, 5, 6]
  invFun := ![0, 2, 3, 1, 4, 6, 7, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop2CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.inv (.generator 1)))), (.mul (.generator 1) (.generator 2)), (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 1) (.mul (.generator 1) (.generator 2))), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.mul (.generator 1) (.mul (.generator 0) (.inv (.generator 1))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 160)}) =
      PrimitiveAffineEightTop2CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 160)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot160Canonical
end

end

section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot225Canonical
open S8Seed4LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 225)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 225)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 5, 4, 7, 6]
  invFun := ![0, 1, 2, 3, 5, 4, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop21CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.inv (.generator 0)))), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 0) (.inv (.generator 1))))), (.mul (.generator 1) (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 0))) (.mul (.generator 1) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 1) (.mul (.generator 1) (.generator 0)))), (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 1) (.generator 0)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 225)}) =
      PrimitiveAffineEightTop21CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 225)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot225Canonical
end

end

section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot226Canonical
open S8Seed4LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 226)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 226)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 3, 1, 5, 2, 4, 7, 6]
  invFun := ![0, 2, 4, 1, 5, 3, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop2CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.inv (.generator 1)))), (.mul (.generator 1) (.generator 2)), (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 1))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 2) (.generator 1)), (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 1) (.generator 2))), (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 226)}) =
      PrimitiveAffineEightTop2CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 226)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot226Canonical
end

end

section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot440Canonical
open S8Seed4LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 440)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 440)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 3, 1, 7, 5, 2, 4, 6]
  invFun := ![0, 2, 5, 1, 6, 4, 7, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop2CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.generator 0) (.mul (.generator 2) (.generator 0))), (.mul (.generator 1) (.generator 2)), (.generator 0)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 2), (.mul (.generator 2) (.mul (.generator 1) (.generator 0))), (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 440)}) =
      PrimitiveAffineEightTop2CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 440)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot440Canonical
end

end

section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowRoot161Canonical
open S8Seed5LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed5NormalizerRoots.roots 161)) BinaryMenuCayley8T5.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 161)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 1, 4, 7, 6, 3, 2, 5]
  invFun := ![0, 1, 6, 5, 2, 7, 4, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop11CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.inv (.generator 1)) (.inv (.generator 0))), (.mul (.generator 1) (.mul (.generator 0) (.inv (.generator 1)))), (.generator 0)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 2), (.mul (.inv (.generator 2)) (.inv (.generator 0)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 161)}) =
      PrimitiveAffineEightTop11CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 161)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowRoot161Canonical
end

end

section

/-! One literal low-root point chart certified by ordinary words in both
directions. No row order or finite-action classification enters the proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowRoot372Canonical
open S8Seed5LeftCosets

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed5NormalizerRoots.roots 372)) BinaryMenuCayley8T5.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 372)} := by
  simp only [sourceGenerators,Matrix.range_cons,Subgroup.closure_union,sup_comm]

def conjugator : Ambient where
  toFun := ![0, 1, 4, 3, 2, 7, 6, 5]
  invFun := ![0, 1, 4, 3, 2, 7, 6, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    sourceGenerators PrimitiveAffineEightTop11CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.inv (.generator 1)) (.inv (.generator 0))), (.mul (.generator 1) (.mul (.generator 0) (.inv (.generator 1)))), (.inv (.generator 0))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.inv (.generator 2)), (.mul (.generator 2) (.inv (.generator 0)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator •
    (H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 372)}) =
      PrimitiveAffineEightTop11CatalogueBinding.catalogueAction := by
  change (H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 372)}).map
    (MulAut.conj conjugator).toMonoidHom = _
  rw [←source_closure]
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowRoot372Canonical
end

end

section

/-! One actual low-root point binding above original8T6. Bidirectional
ordinary words retain the literal conjugator and canonical Top22 action.
No low-row normalizer fixation or catalogue completeness is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed6LowRoot37Canonical
open S8Seed6LeftCosets

def lowGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed6NormalizerRoots.roots 37))
    BinaryMenuCayley8T6.generators

def lowRow : Subgroup Ambient := Subgroup.closure (Set.range lowGenerators)

theorem low_eq_adjoin : lowRow =
    H ⊔ Subgroup.closure {representatives (S8Seed6NormalizerRoots.roots 37)} := by
  simp only [lowRow, lowGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem seed_le_low : H ≤ lowRow := by
  rw [low_eq_adjoin]
  exact le_sup_left

def conjugator : Ambient where
  toFun := ![0, 1, 2, 5, 3, 6, 7, 4]
  invFun := ![0, 1, 2, 4, 7, 3, 5, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def canonicalCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    lowGenerators PrimitiveAffineEightTop22CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))), (.mul (.mul (.generator 1) (.generator 1)) (.mul (.generator 2) (.mul (.generator 0) (.inv (.generator 1))))), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.mul (.generator 1) (.inv (.generator 0)))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))), (.mul (.mul (.generator 1) (.mul (.generator 0) (.generator 1))) (.mul (.generator 1) (.mul (.generator 1) (.generator 1)))), (.mul (.generator 2) (.mul (.generator 1) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator • lowRow =
    PrimitiveAffineEightTop22CatalogueBinding.catalogueAction := by
  change lowRow.map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop22CatalogueBinding.catalogueGenerators)
  exact canonicalCertificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed6LowRoot37Canonical
end

end

section

/-! One actual low-root point binding above original8T8. Bidirectional
ordinary words retain the literal conjugator and canonical Top14 action.
No low-row normalizer fixation or catalogue completeness is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed8LowRoot97Canonical
open S8Seed8LeftCosets

def lowGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed8NormalizerRoots.roots 97))
    BinaryMenuCayley8T8.generators

def lowRow : Subgroup Ambient := Subgroup.closure (Set.range lowGenerators)

theorem low_eq_adjoin : lowRow =
    H ⊔ Subgroup.closure {representatives (S8Seed8NormalizerRoots.roots 97)} := by
  simp only [lowRow, lowGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem seed_le_low : H ≤ lowRow := by
  rw [low_eq_adjoin]
  exact le_sup_left

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def canonicalCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    lowGenerators PrimitiveAffineEightTop14CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 0) (.generator 0))), (.generator 0), (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 0) (.inv (.generator 1)))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 1), (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator • lowRow =
    PrimitiveAffineEightTop14CatalogueBinding.catalogueAction := by
  change lowRow.map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop14CatalogueBinding.catalogueGenerators)
  exact canonicalCertificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed8LowRoot97Canonical
end

end

section

/-! One actual low-root point binding above original8T9. Bidirectional
ordinary words retain the literal conjugator and canonical Top6 action.
No low-row normalizer fixation or catalogue completeness is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed9LowRoot8Canonical
open S8Seed9LeftCosets

def lowGenerators : Fin 5 → Ambient :=
  Matrix.vecCons (representatives (S8Seed9NormalizerRoots.roots 8))
    BinaryMenuCayley8T9.generators

def lowRow : Subgroup Ambient := Subgroup.closure (Set.range lowGenerators)

theorem low_eq_adjoin : lowRow =
    H ⊔ Subgroup.closure {representatives (S8Seed9NormalizerRoots.roots 8)} := by
  simp only [lowRow, lowGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem seed_le_low : H ≤ lowRow := by
  rw [low_eq_adjoin]
  exact le_sup_left

def conjugator : Ambient where
  toFun := ![0, 3, 5, 4, 6, 1, 7, 2]
  invFun := ![0, 5, 7, 1, 3, 2, 4, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def canonicalCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    lowGenerators PrimitiveAffineEightTop6CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.generator 4), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.mul (.generator 1) (.generator 2)), (.mul (.generator 1) (.mul (.generator 4) (.generator 3)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 2) (.generator 3)), (.generator 1), (.mul (.generator 1) (.generator 3)), (.mul (.generator 0) (.mul (.generator 1) (.generator 4))), (.generator 0)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator • lowRow =
    PrimitiveAffineEightTop6CatalogueBinding.catalogueAction := by
  change lowRow.map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop6CatalogueBinding.catalogueGenerators)
  exact canonicalCertificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed9LowRoot8Canonical
end

end

section

/-! One actual low-root point binding above original8T9. Bidirectional
ordinary words retain the literal conjugator and canonical Top6 action.
No low-row normalizer fixation or catalogue completeness is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed9LowRoot37Canonical
open S8Seed9LeftCosets

def lowGenerators : Fin 5 → Ambient :=
  Matrix.vecCons (representatives (S8Seed9NormalizerRoots.roots 37))
    BinaryMenuCayley8T9.generators

def lowRow : Subgroup Ambient := Subgroup.closure (Set.range lowGenerators)

theorem low_eq_adjoin : lowRow =
    H ⊔ Subgroup.closure {representatives (S8Seed9NormalizerRoots.roots 37)} := by
  simp only [lowRow, lowGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

theorem seed_le_low : H ≤ lowRow := by
  rw [low_eq_adjoin]
  exact le_sup_left

def conjugator : Ambient where
  toFun := ![0, 3, 5, 1, 7, 4, 6, 2]
  invFun := ![0, 3, 7, 1, 5, 2, 6, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def canonicalCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    lowGenerators PrimitiveAffineEightTop6CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.generator 4), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 0), (.mul (.generator 1) (.mul (.generator 4) (.generator 3)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 3), (.generator 1), (.mul (.generator 1) (.mul (.generator 2) (.generator 3))), (.mul (.generator 0) (.mul (.generator 1) (.generator 4))), (.generator 0)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem canonical_conjugated : MulAut.conj conjugator • lowRow =
    PrimitiveAffineEightTop6CatalogueBinding.catalogueAction := by
  change lowRow.map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop6CatalogueBinding.catalogueGenerators)
  exact canonicalCertificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed9LowRoot37Canonical
end

end
