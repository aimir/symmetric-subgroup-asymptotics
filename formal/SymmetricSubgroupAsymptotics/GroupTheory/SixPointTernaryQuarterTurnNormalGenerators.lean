import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryMonomialOrbitUniform
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.LinearSemidirectSubgroupKernelChart
import SymmetricSubgroupAsymptotics.GroupTheory.SixPointTernaryAxesNormalGenerators

/-! A signed quarter-turn on two ternary blocks has cyclic upper image C4.
Every actual subgroup projecting onto that upper group has all-normal
bound two, even with correlated translations and offset block lifts.
The actual six-point image and every original quotient are retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.SixPointTernaryQuarterTurnNormalGenerators

open SemidirectProduct LinearSemidirectCoprimeSocleBounds
abbrev Upper := Multiplicative (ZMod 4)
abbrev Vector := Fin 2 → ZMod 3

def gen : Upper := Multiplicative.ofAdd 1

def blocks : Upper →* Equiv.Perm (Fin 2) where
  toFun g := if g.toAdd.val % 2 = 0 then 1 else Equiv.swap 0 1
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def coefficient (g : Upper) : Fin 2 → ZMod 3 :=
  (#[![1,1], ![1,2], ![2,2], ![2,1]] : Array (Fin 2 → ZMod 3))[g.toAdd.val]!

theorem coefficient_one : ∀ i, coefficient 1 i = 1 := by decide +kernel

theorem coefficient_mul : ∀ g h i,
    coefficient (g*h) i = coefficient g i * coefficient h (blocks g⁻¹ i) := by
  decide +kernel

abbrev linearAction := TernaryMonomialCocycle.linearAction
  blocks coefficient coefficient_one coefficient_mul
abbrev Model := LinearSemidirectCoprimeSocleBounds.Model linearAction

def rawAction (g : Model) : ZMod 3 ⊕ ZMod 3 → ZMod 3 ⊕ ZMod 3
  | .inl x => if g.right.toAdd.val % 2 = 0 then
      .inl (g.left.toAdd 0 + coefficient g.right 0 * x) else
      .inr (g.left.toAdd 1 + coefficient g.right 1 * x)
  | .inr x => if g.right.toAdd.val % 2 = 0 then
      .inr (g.left.toAdd 1 + coefficient g.right 1 * x) else
      .inl (g.left.toAdd 0 + coefficient g.right 0 * x)

def rawPermutation (g : Model) : Equiv.Perm (ZMod 3 ⊕ ZMod 3) where
  toFun := rawAction g
  invFun := rawAction g⁻¹
  left_inv := by
    rcases g with ⟨v,c⟩
    intro x
    revert v c x
    decide +kernel
  right_inv := by
    rcases g with ⟨v,c⟩
    intro x
    revert v c x
    decide +kernel

def rawHom : Model →* Equiv.Perm (ZMod 3 ⊕ ZMod 3) where
  toFun := rawPermutation
  map_one' := by apply Equiv.ext; intro x; revert x; decide +kernel
  map_mul' := by
    rintro ⟨v,c⟩ ⟨w,d⟩
    apply Equiv.ext
    intro x
    revert v c w d x
    decide +kernel

def literalAction : Model →* Equiv.Perm (Fin 6) :=
  SixPointTernaryAxesNormalGenerators.pointChart.permCongrHom.toMonoidHom.comp rawHom

theorem uniform : UniformSubrepresentationGeneratorBound
    (linearRepresentation linearAction) 1 := by
  apply TernaryMonomialOrbitUniform.uniform blocks coefficient
    coefficient_one coefficient_mul gen (fun _ : Fin 1 => (0 : Fin 2))
  intro i
  refine ⟨0,i.val,?_⟩
  revert i
  decide +kernel

end SymmetricSubgroupAsymptotics.SixPointTernaryQuarterTurnNormalGenerators

end
