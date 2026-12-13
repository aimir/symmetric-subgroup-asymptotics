import SymmetricSubgroupAsymptotics.Binary.BinaryThreeAffineBinaryExtensions
import SymmetricSubgroupAsymptotics.GroupTheory.GeneralThreeTwoRowGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorWord
section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow1BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 0)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 1)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 1 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 1)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 1) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow1BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow3BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.mul (.generator 0) (.generator 0))
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 3)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 3 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 3)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 3) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow3BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow5BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 5)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 5 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 5)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 5) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow5BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow6BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 6)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 6 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 6)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 6) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow6BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow7BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 7)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 7 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 7)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 7) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow7BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow8BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 8)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 8 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 8)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 8) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow8BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow9BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 9)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 9 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 9)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 9) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow9BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow10BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 0)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 10)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 10 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 10)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 10) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow10BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow11BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 11)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 11 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 11)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 11) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow11BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow12BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 1)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 12)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 12 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 12)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 12) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow12BinaryExtension
end

end

section

/-! One actual involution word in a fixed linear row, retaining the literal
point action. No row-order metadata occurs in this proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryThreeAffineRow13BinaryExtension
open BinaryThreeAffineRowActions

def witnessWord : FiniteGeneratorWord (Fin 3) := (.generator 0)
def element : Linear := witnessWord.eval (GeneralThreeTwoRowGenerators.generators 13)

theorem element_mem : element ∈ GeneralThreeTwoActualSubgroupCoverage.rows 13 := by
  rw [GeneralThreeTwoRowGenerators.rows_eq_closure]
  exact witnessWord.eval_mem_closure (GeneralThreeTwoRowGenerators.generators 13)

theorem element_square : element ^ 2 = 1 := by
  apply GeneralThreeTwoPointAction.action_injective
  rw [map_pow,map_one]
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_ne_one : element ≠ 1 := by
  have hm : linear element (1 : Fin 8) ≠ (1 : Fin 8) := by decide +kernel
  intro he
  apply hm
  exact Equiv.congr_fun ((congrArg linear he).trans linear.map_one) (1 : Fin 8)

theorem contains_above : PermutationPrimePowerSeedEscape.ContainsAbove 2 8 (rows 13) :=
  BinaryThreeAffineBinaryExtensions.contains_above _ element element_mem 1
    element_square element_ne_one

end SymmetricSubgroupAsymptotics.BinaryThreeAffineRow13BinaryExtension
end

end
