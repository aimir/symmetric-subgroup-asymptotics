import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Sylow128LiteralModels
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteSubgroupAdjunctionWords
import Mathlib.Tactic.FinCases
section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot0
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 0))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 0) where
  forward := {
    words := ![.one, (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![.one, (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 0)} =
      S8Sylow128LiteralModels.rows 0 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot0
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot1
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 1))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 1)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot1
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot2
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 2))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 2))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.mul (.generator 3) (.generator 1)) (.mul (.inv (.generator 3)) (.mul (.generator 0) (.generator 3)))) (.mul (.mul (.generator 1) (.mul (.inv (.generator 3)) (.inv (.generator 0)))) (.mul (.generator 3) (.mul (.generator 1) (.inv (.generator 3)))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 2)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot2
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot3
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 3))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 3)) (.generator 1)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 0))) (.mul (.generator 1) (.mul (.generator 0) (.generator 1)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 3)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot3
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot4
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 4))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.inv (.generator 3)) (.mul (.generator 1) (.inv (.generator 3))))) (.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.generator 1) (.mul (.inv (.generator 3)) (.generator 1))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 0))) (.mul (.generator 1) (.mul (.generator 0) (.generator 1)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 4)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot4
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot5
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 5))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 1) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 5)} =
      S8Sylow128LiteralModels.rows 1 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot5
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot6
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 6))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 2) where
  forward := {
    words := ![(.generator 0), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 6)} =
      S8Sylow128LiteralModels.rows 2 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot6
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot7
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 7))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.inv (.generator 3)) (.generator 0)) (.mul (.generator 2) (.mul (.inv (.generator 3)) (.generator 1))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.inv (.generator 3))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 7)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot7
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot8
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 8))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 1)))) (.mul (.mul (.inv (.generator 3)) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.inv (.generator 3)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 1))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 8)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot8
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot9
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 9))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.inv (.generator 3)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 1)))) (.mul (.mul (.mul (.inv (.generator 3)) (.generator 0)) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.mul (.generator 1) (.inv (.generator 3))) (.mul (.generator 1) (.inv (.generator 3)))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 9)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot9
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot10
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 10))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.inv (.generator 3)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 0)))) (.mul (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 3) (.generator 3)) (.mul (.generator 0) (.generator 3))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 10)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot10
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot11
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 11))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 3))))) (.mul (.mul (.generator 1) (.mul (.inv (.generator 3)) (.generator 0))) (.mul (.generator 3) (.mul (.generator 1) (.generator 3))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 11)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot11
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot12
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 12))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 1))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 12)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot12
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot13
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 13))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 3))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 0)))) (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 3) (.generator 0))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 3) (.generator 1))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.mul (.generator 1) (.generator 0)))) (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.generator 1) (.mul (.inv (.generator 3)) (.inv (.generator 0)))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 13)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot13
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot14
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 14))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 3) (.generator 3)) (.mul (.generator 0) (.generator 3)))) (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.generator 3))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.generator 1))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0)))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 14)} =
      S8Sylow128LiteralModels.rows 3 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot14
end

end

section

/-! One exact literal seed-adjunction equality. Both actual generator
inclusions are certified by ordinary words, with identity conjugator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot15
open S8Sylow128LeftCosets

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Sylow128DoubleCosets.roots 15))
    BinaryMenuCayley8T35.generators

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj (1 : Ambient))
    sourceGenerators (S8Sylow128LiteralModels.generators 2) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 3))) (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 1)))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.inv (.generator 3))))), (.generator 1), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : H ⊔ Subgroup.closure
    {representatives (S8Sylow128DoubleCosets.roots 15)} =
      S8Sylow128LiteralModels.rows 2 := by
  simpa only [map_one, one_smul] using!
    FiniteSubgroupAdjunctionCoverage.adjoin_eq_of_words _ _ _ 1 certificate

end SymmetricSubgroupAsymptotics.S8Sylow128LiteralRoot15
end

end
