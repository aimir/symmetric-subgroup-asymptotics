import SymmetricSubgroupAsymptotics.SimpleGroups.NormalizedExtraspecialFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialSubgroupFloor

/-! The normalized extraspecial bound in terms of AxiomMath's predicate, for a perfect group `M`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.PerfectExtraspecialFloor
open Subgroup SimpleIndexFloor

theorem floor {S M : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group M] [Finite M] [Group.IsPerfect M]
    {Q : Subgroup M} [Q.Normal] {p n b : ℕ} (hp : p.Prime) (hQ : CFSG.IsExtraspecialPGroup p Q)
    (hcard : Nat.card Q = p ^ (2 * n + 1))
    (hirr : ∀ W : Subgroup M, W.Normal → W ≤ Q → (∀ a ∈ W, ∀ b ∈ W, a * b = b * a) → ∀ w ∈ W, ∀ q ∈ Q, q * w = w * q)
    (h1 : b ≤ 5 * p ^ (n + 1)) (h2 : b ≤ p ^ (2 * n + 1)) (ι : M →* S) (hι : Function.Injective ι) : Floor S b := by
  obtain ⟨-, hcomm, -, hcen⟩ := hQ
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (center Q) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcen]; exact hp.one_lt)
  obtain ⟨u, hu⟩ := exists_ne (1 : center Q)
  have ho : orderOf u = p := by
    have h1 : orderOf u ∣ p := hcen ▸ orderOf_dvd_natCard u
    exact ((Nat.dvd_prime hp).mp h1).resolve_left fun h => hu (orderOf_eq_one_iff.mp h)
  have ho' : orderOf (u : Q) = p := by rw [orderOf_coe]; exact ho
  have hz : center Q = zpowers (u : Q) := by
    refine (eq_of_le_of_card_ge (zpowers_le.mpr u.2) ?_).symm
    rw [Nat.card_zpowers, ho', hcen]
  refine NormalizedExtraspecialFloor.floor (w := p) hp ho' hz (fun a b => ?_) hcard
    (fun H _ hH => NormalizedExtraspecialFloor.five_le_index H hH) (fun W hW hWQ _ hab => ?_) h1 ?_ ι hι
  · rw [← hz, ← hcomm]
    exact commutator_mem_commutator (mem_top a) (mem_top b)
  · have h3 : W ≤ (center Q).map Q.subtype := fun w hw =>
      ⟨⟨w, hWQ hw⟩, mem_center_iff.mpr fun q => Subtype.ext (hirr W hW hWQ hab w hw q q.2), rfl⟩
    refine (card_le_of_le h3).trans ?_
    rw [card_map_of_injective Q.subtype_injective, hcen]
  · calc b * p ≤ p ^ (2 * n + 1) * p := Nat.mul_le_mul_right p h2
      _ = p ^ (2 * n + 2) := by rw [← pow_succ]

end SymmetricSubgroupAsymptotics.PerfectExtraspecialFloor
