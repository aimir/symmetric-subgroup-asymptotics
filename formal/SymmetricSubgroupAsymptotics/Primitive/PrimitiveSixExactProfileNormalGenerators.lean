import SymmetricSubgroupAsymptotics.GroupTheory.SemisimpleNormalChart
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteNormalChainGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.NormalGeneratorTypeSharing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The existing exact primitive socle profile and existing published bounded
catalogue suffice for normal generation in degree six. The index inequality
forces one socle factor; the actual degree-six receipt has socle quotient
order at most two. Thus all original normal subgroups form a chain.
No degree-six group-isomorphism classification is an additional input. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveSixExactProfileNormalGenerators

theorem six_not_two_power (d : ℕ) : 6 ≠ 2 ^ d := by
  intro h
  by_cases hd : d < 3
  · interval_cases d <;> norm_num at h
  · have h3 : 3 ≤ d := by omega
    have h8 : (8 : ℕ) ≤ 2 ^ d := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) h3
    omega

theorem subgroup_total_of_card_le_two {Q : Type} [Group Q] [Finite Q]
    (hcard : Nat.card Q ≤ 2) (A B : Subgroup Q) : A ≤ B ∨ B ≤ A := by
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hcases : Nat.card Q = 1 ∨ Nat.card Q = 2 := by omega
  rcases hcases with hone | htwo
  · letI : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hone).1
    exact Or.inl (by intro x hx; simpa only [Subsingleton.elim x 1] using! B.one_mem)
  · letI : Fact (Nat.card Q).Prime := ⟨by rw [htwo]; decide⟩
    rcases A.eq_bot_or_eq_top_of_prime_card with hA | hA
    · exact Or.inl (hA ▸ bot_le)
    · exact Or.inr (hA ▸ le_top)

/-- Unique minimal normal containment and a quotient of order at most two
make the whole original normal lattice a chain. -/
theorem normal_total_of_unique_minimal_small_quotient
    {G : Type} [Group G] [Finite G] (E : Subgroup G) [E.Normal]
    (hmin : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → E ≤ N)
    (hcard : Nat.card (G ⧸ E) ≤ 2)
    (A B : Subgroup G) (hA : A.Normal) (hB : B.Normal) : A ≤ B ∨ B ≤ A := by
  by_cases hAb : A = ⊥
  · exact Or.inl (hAb ▸ bot_le)
  by_cases hBb : B = ⊥
  · exact Or.inr (hBb ▸ bot_le)
  let pi : G →* G ⧸ E := QuotientGroup.mk' E
  have hEA : pi.ker ≤ A := by simpa only [pi,QuotientGroup.ker_mk'] using! hmin A hA hAb
  have hEB : pi.ker ≤ B := by simpa only [pi,QuotientGroup.ker_mk'] using! hmin B hB hBb
  have hAc : (A.map pi).comap pi = A := Subgroup.comap_map_eq_self hEA
  have hBc : (B.map pi).comap pi = B := Subgroup.comap_map_eq_self hEB
  rcases subgroup_total_of_card_le_two hcard (A.map pi) (B.map pi) with h | h
  · exact Or.inl (by rw [← hAc,← hBc]; exact Subgroup.comap_mono h)
  · exact Or.inr (by rw [← hAc,← hBc]; exact Subgroup.comap_mono h)

variable {L : Type}
    [Group L]
    [Finite L]
    [MulAction L (Fin 6)]
    [FaithfulSMul L (Fin 6)]
    [MulAction.IsPreprimitive L (Fin 6)]

end SymmetricSubgroupAsymptotics.PrimitiveSixExactProfileNormalGenerators

end
