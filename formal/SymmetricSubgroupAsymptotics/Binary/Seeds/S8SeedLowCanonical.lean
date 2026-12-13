import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowModels
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineEightTopCatalogueBinding
section

/-! One actual canonical point-action binding for a low8T18 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed18LowCanonical1
open S8Seed18LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed18LowModels.generators 1) PrimitiveAffineEightTop5CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.inv (.generator 1)), (.mul (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 2))), (.generator 2), (.mul (.mul (.generator 2) (.inv (.generator 1))) (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))), (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 2) (.generator 5)), (.inv (.generator 0)), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed18LowModels.rows 1 =
    PrimitiveAffineEightTop5CatalogueBinding.catalogueAction := by
  change (S8Seed18LowModels.rows 1).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop5CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed18LowCanonical1
end

end

section

/-! One actual canonical point-action binding for a low8T18 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed18LowCanonical2
open S8Seed18LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed18LowModels.generators 2) PrimitiveAffineEightTop4CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.generator 2) (.mul (.generator 0) (.inv (.generator 1)))), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 2))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 1)))), (.generator 2), (.mul (.generator 2) (.mul (.generator 0) (.generator 2))), (.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 0) (.mul (.generator 2) (.generator 1))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 1) (.generator 4)), (.mul (.generator 0) (.mul (.generator 3) (.generator 5))), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed18LowModels.rows 2 =
    PrimitiveAffineEightTop4CatalogueBinding.catalogueAction := by
  change (S8Seed18LowModels.rows 2).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop4CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed18LowCanonical2
end

end

section

/-! One actual canonical point-action binding for a low8T18 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed18LowCanonical3
open S8Seed18LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed18LowModels.generators 3) PrimitiveAffineEightTop3CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.inv (.generator 3)) (.generator 2)), (.generator 0), (.generator 1), (.generator 2), (.mul (.inv (.generator 3)) (.mul (.generator 4) (.generator 3))), (.generator 4)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 1), (.generator 2), (.generator 3), (.mul (.generator 3) (.inv (.generator 0))), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed18LowModels.rows 3 =
    PrimitiveAffineEightTop3CatalogueBinding.catalogueAction := by
  change (S8Seed18LowModels.rows 3).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop3CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed18LowCanonical3
end

end

section

/-! One actual canonical point-action binding for a low8T29 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowCanonical1
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed29LowModels.generators 1) PrimitiveAffineEightTop20CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 5) (.inv (.generator 3)))), (.generator 0), (.generator 1), (.generator 2), (.mul (.mul (.generator 3) (.generator 3)) (.mul (.generator 3) (.mul (.generator 5) (.generator 3)))), (.mul (.mul (.inv (.generator 3)) (.inv (.generator 3))) (.mul (.generator 5) (.mul (.generator 3) (.generator 3))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 1), (.generator 2), (.generator 3), (.mul (.mul (.generator 4) (.inv (.generator 0))) (.mul (.inv (.generator 4)) (.mul (.generator 0) (.generator 4)))), (.mul (.mul (.generator 4) (.mul (.generator 4) (.inv (.generator 0)))) (.mul (.mul (.generator 4) (.generator 5)) (.mul (.generator 0) (.generator 4)))), (.mul (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 4)))) (.mul (.generator 0) (.mul (.generator 4) (.generator 0))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed29LowModels.rows 1 =
    PrimitiveAffineEightTop20CatalogueBinding.catalogueAction := by
  change (S8Seed29LowModels.rows 1).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop20CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed29LowCanonical1
end

end

section

/-! One actual canonical point-action binding for a low8T29 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowCanonical2
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed29LowModels.generators 2) PrimitiveAffineEightTop23CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.inv (.generator 1)) (.inv (.generator 0))) (.mul (.generator 1) (.inv (.generator 0))))), (.mul (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 0))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.inv (.generator 1))))) (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 0))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.inv (.generator 1)))))), (.mul (.mul (.mul (.generator 0) (.inv (.generator 1))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 1)) (.inv (.generator 0))))) (.mul (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 0)) (.generator 1))))), (.mul (.mul (.generator 0) (.mul (.generator 0) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 0) (.inv (.generator 1))))), (.mul (.mul (.mul (.generator 0) (.inv (.generator 1))) (.mul (.generator 0) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.inv (.generator 1)))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.generator 1))))), (.mul (.mul (.mul (.generator 0) (.mul (.generator 0) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))) (.mul (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.inv (.generator 1))))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 1) (.generator 4)) (.mul (.generator 5) (.generator 0))), (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.inv (.generator 0)))) (.mul (.generator 4) (.mul (.generator 0) (.generator 1))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed29LowModels.rows 2 =
    PrimitiveAffineEightTop23CatalogueBinding.catalogueAction := by
  change (S8Seed29LowModels.rows 2).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop23CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed29LowCanonical2
end

end

section

/-! One actual canonical point-action binding for a low8T29 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowCanonical3
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed29LowModels.generators 3) PrimitiveAffineEightTop8CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.inv (.generator 1)), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 3))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 3)))), (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.generator 3))), (.generator 3), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 3) (.inv (.generator 1))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 3))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 3) (.inv (.generator 1))))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 2) (.mul (.generator 4) (.generator 4))), (.inv (.generator 0)), (.mul (.mul (.generator 1) (.mul (.generator 3) (.generator 5))) (.mul (.generator 0) (.mul (.generator 3) (.generator 0)))), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed29LowModels.rows 3 =
    PrimitiveAffineEightTop8CatalogueBinding.catalogueAction := by
  change (S8Seed29LowModels.rows 3).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop8CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed29LowCanonical3
end

end

section

/-! One actual canonical point-action binding for a low8T29 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowCanonical4
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 6, 5, 4, 7]
  invFun := ![0, 1, 2, 3, 6, 5, 4, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed29LowModels.generators 4) PrimitiveAffineEightTop7CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 2) (.generator 4)) (.mul (.generator 4) (.generator 3))), (.mul (.generator 0) (.mul (.generator 4) (.generator 4))), (.generator 1), (.mul (.mul (.generator 2) (.generator 3)) (.mul (.inv (.generator 4)) (.generator 3))), (.inv (.generator 4)), (.mul (.generator 3) (.mul (.inv (.generator 4)) (.generator 3)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 1) (.mul (.generator 4) (.generator 4))), (.generator 2), (.mul (.generator 3) (.generator 5)), (.mul (.generator 0) (.mul (.generator 3) (.generator 4))), (.inv (.generator 4))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed29LowModels.rows 4 =
    PrimitiveAffineEightTop7CatalogueBinding.catalogueAction := by
  change (S8Seed29LowModels.rows 4).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop7CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed29LowCanonical4
end

end

section

/-! One actual canonical point-action binding for a low8T29 overgroup.
The displayed point permutation and both ordinary-word inclusions are
checked; no order recognition or abstract-isomorphism transport is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29LowCanonical5
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 5, 2, 6, 3, 7, 4]
  invFun := ![0, 1, 3, 5, 7, 2, 4, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    (S8Seed29LowModels.generators 5) PrimitiveAffineEightTop15CatalogueBinding.catalogueGenerators where
  forward := {
    words := ![(.mul (.mul (.generator 2) (.generator 3)) (.mul (.generator 4) (.generator 3))), (.generator 2), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.mul (.generator 1) (.generator 2)), (.mul (.generator 3) (.mul (.generator 1) (.generator 4))), (.mul (.mul (.generator 0) (.generator 4)) (.mul (.generator 0) (.generator 4)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 2) (.generator 3)), (.mul (.generator 1) (.generator 3)), (.generator 1), (.mul (.generator 2) (.mul (.inv (.generator 4)) (.generator 0))), (.mul (.mul (.generator 0) (.inv (.generator 4))) (.mul (.generator 3) (.inv (.generator 4))))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : MulAut.conj conjugator • S8Seed29LowModels.rows 5 =
    PrimitiveAffineEightTop15CatalogueBinding.catalogueAction := by
  change (S8Seed29LowModels.rows 5).map (MulAut.conj conjugator).toMonoidHom =
    Subgroup.closure (Set.range PrimitiveAffineEightTop15CatalogueBinding.catalogueGenerators)
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed29LowCanonical5
end

end
