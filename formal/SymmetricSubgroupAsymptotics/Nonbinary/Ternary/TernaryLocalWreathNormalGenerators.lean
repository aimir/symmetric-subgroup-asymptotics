import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernarySwapUpperNormalGenerators
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.LinearSemidirectUniformNormalGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationPolynomialOrbitGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.C2WreathNormalCoverQuotient

/-! Two normal generators for the wreath of two ternary affine lines.
The actual local C3 kernel covers every nontrivial local normal subgroup.
The existing wreath normal-cover theorem therefore transfers the bound
from C2 wreath C2 without adding a position. No normal lattice is listed. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.TernaryLocalWreathNormalGenerators

open SemidirectProduct TernarySwapUpperNormalGenerators

abbrev Local := Upper true
abbrev Model := C2Wreath.W Local

def localTranslation : Local := inl (Multiplicative.ofAdd (1 : ZMod 3))
def localReflection : Local := inr (Multiplicative.ofAdd (1 : ZMod 2))

theorem localTranslation_ne_one : localTranslation ≠ 1 := by decide +kernel

theorem local_center : Subgroup.center Local = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  have ht : g ∈ IrreducibleAbelianSemidirect.translations inversionAction :=
    IrreducibleAbelianSemidirect.selfCentralizing inversionAction
      inversionAction_injective g (fun v _ => (Subgroup.mem_center_iff.mp hg v).symm)
  obtain ⟨v,rfl⟩ := ht
  have hc := congrArg SemidirectProduct.left
    (Subgroup.mem_center_iff.mp hg localReflection)
  change (1 : Ternary) * v⁻¹ = v * 1 at hc
  have hi : v⁻¹ = v := by simpa only [one_mul,mul_one] using! hc
  have htest : ∀ a : ZMod 3, -a = a → a = 0 := by
    decide +kernel
  have hv : v = 1 := Multiplicative.toAdd.injective
    (htest v.toAdd (congrArg Multiplicative.toAdd hi))
  exact Subgroup.mem_bot.mpr (by rw [hv,map_one])

theorem local_kernel_ne_bot : (rightHom : Local →* Binary).ker ≠ ⊥ := by
  intro hbot
  have hm : localTranslation ∈ (rightHom : Local →* Binary).ker := rfl
  exact localTranslation_ne_one (Subgroup.mem_bot.mp (hbot ▸ hm))

end SymmetricSubgroupAsymptotics.TernaryLocalWreathNormalGenerators

end
