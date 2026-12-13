import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientSimpleIndexBounds
import Mathlib.GroupTheory.Coset.Card
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NumericalAutQuotient
open PrimitiveSocleRawStructure

/-- Simplicity plus genuine noncommutativity makes the inner map injective. -/
theorem conjugation_injective
    {S : Type} [Group S] [IsSimpleGroup S] (hn : ¬ IsMulCommutative S) :
    Function.Injective (MulAut.conj : S →* MulAut S) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (MulAut.conj : S →* MulAut S).ker with h | h
  · exact h
  · exfalso
    apply hn
    apply isMulCommutative_iff.mpr
    intro x y
    have hx : (MulAut.conj : S →* MulAut S) x = 1 :=
      MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x)
    have he := congrArg (fun f : MulAut S => f y) hx
    change x * y * x⁻¹ = y at he
    exact mul_inv_eq_iff_eq_mul.mp he


/-- Cancel the actual inner subgroup; no automorphism classification is assumed. -/
theorem outer_card_le {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hn : ¬IsMulCommutative S) {c : ℕ}
    (ha : Nat.card (MulAut S) ≤ c * Nat.card S) : Nat.card (Outer S) ≤ c := by
  have hi : Nat.card S = Nat.card (Inner S) :=
    Nat.card_congr (Equiv.ofInjective (MulAut.conj : S →* MulAut S)
      (conjugation_injective hn))
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Inner S), ← hi] at ha
  have hp : 0 < Nat.card S := Nat.card_pos
  by_contra hh
  have hl : c + 1 ≤ Nat.card (Outer S) := by omega
  have hm := Nat.mul_le_mul_right (Nat.card S) hl
  nlinarith
end SymmetricSubgroupAsymptotics.NumericalAutQuotient
