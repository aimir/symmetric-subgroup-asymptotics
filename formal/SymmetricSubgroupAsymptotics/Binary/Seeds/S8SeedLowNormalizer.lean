import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowModels
section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer1
open S8Seed4LeftCosets S8Seed4LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed4NormalizerRoots.normalizer)
    (generators 1) (generators 7) where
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

theorem normalizer_image : MulAut.conj S8Seed4NormalizerRoots.normalizer • rows 1 = rows 7 := by
  change (rows 1).map (MulAut.conj S8Seed4NormalizerRoots.normalizer).toMonoidHom = rows 7
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer1
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer2
open S8Seed4LeftCosets S8Seed4LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed4NormalizerRoots.normalizer)
    (generators 2) (generators 2) where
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

theorem normalizer_image : MulAut.conj S8Seed4NormalizerRoots.normalizer • rows 2 = rows 2 := by
  change (rows 2).map (MulAut.conj S8Seed4NormalizerRoots.normalizer).toMonoidHom = rows 2
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer2
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer3
open S8Seed4LeftCosets S8Seed4LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed4NormalizerRoots.normalizer)
    (generators 3) (generators 5) where
  forward := {
    words := ![(.mul (.mul (.inv (.generator 0)) (.inv (.generator 0))) (.mul (.inv (.generator 0)) (.generator 1))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.inv (.generator 1))) (.mul (.generator 0) (.inv (.generator 1)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizer_image : MulAut.conj S8Seed4NormalizerRoots.normalizer • rows 3 = rows 5 := by
  change (rows 3).map (MulAut.conj S8Seed4NormalizerRoots.normalizer).toMonoidHom = rows 5
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer3
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer4
open S8Seed4LeftCosets S8Seed4LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed4NormalizerRoots.normalizer)
    (generators 4) (generators 8) where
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

theorem normalizer_image : MulAut.conj S8Seed4NormalizerRoots.normalizer • rows 4 = rows 8 := by
  change (rows 4).map (MulAut.conj S8Seed4NormalizerRoots.normalizer).toMonoidHom = rows 8
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer4
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer6
open S8Seed4LeftCosets S8Seed4LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed4NormalizerRoots.normalizer)
    (generators 6) (generators 6) where
  forward := {
    words := ![(.mul (.generator 2) (.mul (.generator 0) (.generator 2))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 2) (.mul (.generator 0) (.generator 2))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizer_image : MulAut.conj S8Seed4NormalizerRoots.normalizer • rows 6 = rows 6 := by
  change (rows 6).map (MulAut.conj S8Seed4NormalizerRoots.normalizer).toMonoidHom = rows 6
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer6
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer8
open S8Seed4LeftCosets S8Seed4LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed4NormalizerRoots.normalizer)
    (generators 8) (generators 4) where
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

theorem normalizer_image : MulAut.conj S8Seed4NormalizerRoots.normalizer • rows 8 = rows 4 := by
  change (rows 8).map (MulAut.conj S8Seed4NormalizerRoots.normalizer).toMonoidHom = rows 4
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed4LowNormalizer8
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer1
open S8Seed5LeftCosets S8Seed5LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed5NormalizerRoots.normalizer)
    (generators 1) (generators 2) where
  forward := {
    words := ![(.mul (.inv (.generator 0)) (.inv (.generator 1))), (.generator 1), (.inv (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.inv (.generator 0)) (.generator 2)), (.generator 1), (.inv (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizer_image : MulAut.conj S8Seed5NormalizerRoots.normalizer • rows 1 = rows 2 := by
  change (rows 1).map (MulAut.conj S8Seed5NormalizerRoots.normalizer).toMonoidHom = rows 2
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer1
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer2
open S8Seed5LeftCosets S8Seed5LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed5NormalizerRoots.normalizer)
    (generators 2) (generators 1) where
  forward := {
    words := ![(.mul (.inv (.generator 0)) (.generator 2)), (.generator 1), (.inv (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.inv (.generator 0)) (.inv (.generator 1))), (.generator 1), (.inv (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizer_image : MulAut.conj S8Seed5NormalizerRoots.normalizer • rows 2 = rows 1 := by
  change (rows 2).map (MulAut.conj S8Seed5NormalizerRoots.normalizer).toMonoidHom = rows 1
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer2
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer3
open S8Seed5LeftCosets S8Seed5LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed5NormalizerRoots.normalizer)
    (generators 3) (generators 4) where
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

theorem normalizer_image : MulAut.conj S8Seed5NormalizerRoots.normalizer • rows 3 = rows 4 := by
  change (rows 3).map (MulAut.conj S8Seed5NormalizerRoots.normalizer).toMonoidHom = rows 4
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer3
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer4
open S8Seed5LeftCosets S8Seed5LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed5NormalizerRoots.normalizer)
    (generators 4) (generators 3) where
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

theorem normalizer_image : MulAut.conj S8Seed5NormalizerRoots.normalizer • rows 4 = rows 3 := by
  change (rows 4).map (MulAut.conj S8Seed5NormalizerRoots.normalizer).toMonoidHom = rows 3
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer4
end

end

section

/-! Actual selected-normalizer invariance of the selected atom above8T18.
Both generator inclusions are checked by ordinary words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed18LowNormalizer2
open S8Seed18LeftCosets

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed18NormalizerRoots.normalizer)
    (S8Seed18LowModels.generators 2) (S8Seed18LowModels.generators 2) where
  forward := {
    words := ![(.inv (.generator 0)), (.generator 2), (.generator 1), (.generator 3), (.mul (.generator 2) (.generator 5)), (.mul (.generator 1) (.generator 4))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.inv (.generator 0)), (.generator 2), (.generator 1), (.generator 3), (.mul (.generator 2) (.generator 5)), (.mul (.generator 1) (.generator 4))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj S8Seed18NormalizerRoots.normalizer •
    S8Seed18LowModels.rows 2 = S8Seed18LowModels.rows 2 := by
  change (S8Seed18LowModels.rows 2).map
    (MulAut.conj S8Seed18NormalizerRoots.normalizer).toMonoidHom = _
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed18LowNormalizer2
end

end

section

/-! Actual selected-normalizer invariance of the selected atom above8T18.
Both generator inclusions are checked by ordinary words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed18LowNormalizer3
open S8Seed18LeftCosets

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed18NormalizerRoots.normalizer)
    (S8Seed18LowModels.generators 3) (S8Seed18LowModels.generators 3) where
  forward := {
    words := ![(.inv (.generator 0)), (.generator 2), (.generator 1), (.generator 3), (.mul (.generator 2) (.generator 5)), (.mul (.generator 1) (.generator 4))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.inv (.generator 0)), (.generator 2), (.generator 1), (.generator 3), (.mul (.generator 2) (.generator 5)), (.mul (.generator 1) (.generator 4))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj S8Seed18NormalizerRoots.normalizer •
    S8Seed18LowModels.rows 3 = S8Seed18LowModels.rows 3 := by
  change (S8Seed18LowModels.rows 3).map
    (MulAut.conj S8Seed18NormalizerRoots.normalizer).toMonoidHom = _
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed18LowNormalizer3
end

end

section

/-! Actual selected-normalizer invariance of the middle atom above8T29.
Both generator inclusions are checked by ordinary words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowNormalizer5
open S8Seed29LeftCosets

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed29NormalizerRoots.normalizer)
    (S8Seed29LowModels.generators 5) (S8Seed29LowModels.generators 5) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 4) (.generator 4))), (.mul (.generator 4) (.mul (.generator 1) (.generator 4))), (.generator 2), (.mul (.generator 0) (.mul (.generator 5) (.generator 0))), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 4) (.generator 4))), (.mul (.generator 4) (.mul (.generator 1) (.generator 4))), (.generator 2), (.mul (.generator 0) (.mul (.generator 5) (.generator 0))), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj S8Seed29NormalizerRoots.normalizer •
    S8Seed29LowModels.rows 5 = S8Seed29LowModels.rows 5 := by
  change (S8Seed29LowModels.rows 5).map
    (MulAut.conj S8Seed29NormalizerRoots.normalizer).toMonoidHom = _
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed29LowNormalizer5
end

end
