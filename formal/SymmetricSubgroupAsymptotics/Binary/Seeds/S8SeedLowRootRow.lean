import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowModels
section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot46Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 46)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 46)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 1) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 46)} = rows 1 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 1 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot46Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot124Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 124)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 124)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 1) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 1) (.mul (.generator 0) (.generator 1)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 124)} = rows 1 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 1 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot124Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot140Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 140)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 140)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 1) where
  forward := {
    words := ![(.mul (.mul (.inv (.generator 1)) (.inv (.generator 0))) (.mul (.generator 1) (.generator 1))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 1) (.generator 1)) (.mul (.inv (.generator 0)) (.inv (.generator 1)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 140)} = rows 1 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 1 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot140Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot160Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 160)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 160)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 2) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 160)} = rows 2 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 2 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot160Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot225Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 225)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 225)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 3) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 225)} = rows 3 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 3 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot225Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot226Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 226)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 226)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 4) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 226)} = rows 4 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 4 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot226Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot303Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 303)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 303)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 5) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 303)} = rows 5 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 5 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot303Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot304Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 304)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 304)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 3) where
  forward := {
    words := ![(.mul (.mul (.generator 1) (.mul (.generator 1) (.generator 0))) (.mul (.generator 1) (.mul (.generator 0) (.generator 1)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 1))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 304)} = rows 3 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 3 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot304Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowRoot440Row
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed4NormalizerRoots.roots 440)) BinaryMenuCayley8T4.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 440)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 6) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed4NormalizerRoots.roots 440)} = rows 6 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 6 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed4LowRoot440Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowRoot161Row
open S8Seed5LeftCosets S8Seed5LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed5NormalizerRoots.roots 161)) BinaryMenuCayley8T5.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 161)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 1) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 161)} = rows 1 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 1 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed5LowRoot161Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowRoot164Row
open S8Seed5LeftCosets S8Seed5LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed5NormalizerRoots.roots 164)) BinaryMenuCayley8T5.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 164)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 2) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 164)} = rows 2 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 2 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed5LowRoot164Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowRoot372Row
open S8Seed5LeftCosets S8Seed5LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed5NormalizerRoots.roots 372)) BinaryMenuCayley8T5.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 372)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 3) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 372)} = rows 3 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 3 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed5LowRoot372Row
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowRoot373Row
open S8Seed5LeftCosets S8Seed5LowModels

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed5NormalizerRoots.roots 373)) BinaryMenuCayley8T5.generators

theorem source_closure : Subgroup.closure (Set.range sourceGenerators) =
    H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 373)} := by
  simp only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm]

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 3) where
  forward := {
    words := ![(.mul (.generator 2) (.inv (.generator 0))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.inv (.generator 0)) (.generator 2)), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem root_row : H ⊔ Subgroup.closure {representatives (S8Seed5NormalizerRoots.roots 373)} = rows 3 := by
  have h := certificate.map_closure_eq
  change (Subgroup.closure (Set.range sourceGenerators)).map (MonoidHom.id Ambient) = rows 3 at h
  rw [Subgroup.map_id, source_closure] at h
  exact h

end SymmetricSubgroupAsymptotics.S8Seed5LowRoot373Row
end

end
