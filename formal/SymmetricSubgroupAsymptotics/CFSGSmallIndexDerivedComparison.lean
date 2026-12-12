import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Abelianization.Defs
import Lean.Elab.Tactic.Omega

/-! A small-index route for the remaining projective fixed-lift derived equality.
The actual orthogonal application must prove the two index bounds geometrically;
this file proves the entire finite-group deduction rather than assuming it. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.CFSGSmallIndexDerivedComparison
variable {G : Type*} [Group G] [Finite G]

theorem quotient_commutative_of_index_le_four (N : Subgroup G) [N.Normal]
    (hN : N.index ≤ 4) : IsMulCommutative (G ⧸ N) := by
  have hp : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  have hb : Nat.card (G ⧸ N) ≤ 4 := hN
  have hc : Nat.card (G ⧸ N) = 1 ∨ Nat.card (G ⧸ N) = 2 ∨
      Nat.card (G ⧸ N) = 3 ∨ Nat.card (G ⧸ N) = 4 := by omega
  rcases hc with h | h | h | h
  · letI : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · letI : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (p := 2) h
    exact IsCyclic.isMulCommutative
  · letI : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (p := 3) h
    exact IsCyclic.isMulCommutative
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using h)

theorem commutator_le_of_index_le_four (N : Subgroup G) [N.Normal]
    (hN : N.index ≤ 4) : commutator G ≤ N := by
  letI := quotient_commutative_of_index_le_four N hN
  simpa only [QuotientGroup.ker_mk'] using
    Abelianization.commutator_subset_ker (QuotientGroup.mk' N)

/-- Two successive index-at-most-two steps force the derived group into N. -/
theorem commutator_le_of_two_steps (N W : Subgroup G) [N.Normal]
    (hNW : N ≤ W) (hrel : N.relIndex W ≤ 2) (hW : W.index ≤ 2) :
    commutator G ≤ N := by
  apply commutator_le_of_index_le_four
  rw [← Subgroup.relIndex_mul_index hNW]
  exact (Nat.mul_le_mul hrel hW).trans (by decide)

/-- A genuinely perfect N is then exactly the derived group. In the intended
application N is actual nonsplit Omega, whose perfectness is already proved. -/
theorem commutator_eq_of_two_steps (N W : Subgroup G) [N.Normal] [Group.IsPerfect N]
    (hNW : N ≤ W) (hrel : N.relIndex W ≤ 2) (hW : W.index ≤ 2) :
    commutator G = N := by
  apply le_antisymm (commutator_le_of_two_steps N W hNW hrel hW)
  have hn : ⁅N,N⁆ = N := by
    rw [← Subgroup.map_subtype_commutator, Group.IsPerfect.commutator_eq_top,
      Subgroup.map_top, Subgroup.range_subtype]
  rw [← hn, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

end SymmetricSubgroupAsymptotics.CFSGSmallIndexDerivedComparison
