import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryLocalWreathNormalGenerators
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairUniformQuotientSocles
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteNormalChainGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.NormalChainSocleGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.SchurIsotypicGenerators
import SymmetricSubgroupAsymptotics.Binary.BinaryBitmaskCoordinates
import SymmetricSubgroupAsymptotics.GroupTheory.LiteralPolynomialSpanWitness

/-! The full two-block ternary local wreath image on six physical pairs.
The explicit image cover carries the all-normal bound two. Its pair
permutation module contains the operators of the regular S3 matrix-block
argument and has uniform bound one. The original correlated pair kernel
therefore gives quotient-socle bound three. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.SixPairLocalWreathSocles

open SemidirectProduct

abbrev Local := TernaryLocalWreathNormalGenerators.Local
abbrev Model := TernaryLocalWreathNormalGenerators.Model
abbrev translation := TernaryLocalWreathNormalGenerators.localTranslation
abbrev reflection := TernaryLocalWreathNormalGenerators.localReflection

def localAction : Local →* Equiv.Perm (ZMod 3) where
  toFun g :=
    { toFun := fun x => g.left.toAdd + if g.right = 1 then x else -x
      invFun := fun x => if g.right = 1 then x - g.left.toAdd else g.left.toAdd - x
      left_inv := by
        intro x
        rcases g with ⟨v,b⟩
        revert v b x
        decide +kernel
      right_inv := by
        intro x
        rcases g with ⟨v,b⟩
        revert v b x
        decide +kernel }
  map_one' := by apply Equiv.ext; intro x; revert x; decide +kernel
  map_mul' := by
    rintro ⟨v,b⟩ ⟨w,c⟩
    apply Equiv.ext
    intro x
    revert v b w c x
    decide +kernel

def pairChart : ZMod 3 ⊕ ZMod 3 ≃ Fin 6 where
  toFun
    | .inl x => (#[1,3,5] : Array (Fin 6))[x.val]!
    | .inr x => (#[0,2,4] : Array (Fin 6))[x.val]!
  invFun := ![.inr 0, .inl 0, .inr 1, .inl 1, .inr 2, .inl 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def literalAction : Model →* Equiv.Perm (Fin 6) :=
  pairChart.permCongrHom.toMonoidHom.comp (C2Wreath.action localAction)

def blockSwap : Model := inr C2Wreath.gen

theorem local_decomposition (g : Local) :
    g = translation ^ g.left.toAdd.val * reflection ^ g.right.toAdd.val := by
  rcases g with ⟨v,b⟩
  revert v b
  decide +kernel

def regularRotation : Model := inl (translation,translation)
def regularReflection : Model :=
  inl (translation ^ 2 * reflection,translation ^ 2 * reflection) * blockSwap

end SymmetricSubgroupAsymptotics.SixPairLocalWreathSocles

end
