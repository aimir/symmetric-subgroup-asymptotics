import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialFloor
import CFSG.Foundations.Basic

/-! The index bound of `ExtraspecialFloor` in terms of AxiomMath's predicate for extraspecial groups. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ExtraspecialSubgroupFloor
open Subgroup SimpleIndexFloor

theorem floor {S Q : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group Q] {p n : ℕ} (hp : p.Prime)
    (hQ : CFSG.IsExtraspecialPGroup p Q) (hcard : Nat.card Q = p ^ (2 * n + 1)) (ι : Q →* S)
    (hι : Function.Injective ι) : Floor S (p ^ (n + 1)) := by
  obtain ⟨-, hcomm, -, hcen⟩ := hQ
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (center Q) := Nat.finite_of_card_ne_zero (by rw [hcen]; exact hp.ne_zero)
  have : Nontrivial (center Q) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcen]; exact hp.one_lt)
  obtain ⟨w, hw⟩ := exists_ne (1 : center Q)
  have ho : orderOf w = p := by
    have h1 : orderOf w ∣ p := hcen ▸ orderOf_dvd_natCard w
    exact ((Nat.dvd_prime hp).mp h1).resolve_left fun h => hw (orderOf_eq_one_iff.mp h)
  have ho' : orderOf (w : Q) = p := by rw [orderOf_coe]; exact ho
  have hz : center Q = zpowers (w : Q) := by
    refine (eq_of_le_of_card_ge (zpowers_le.mpr w.2) ?_).symm
    rw [Nat.card_zpowers, ho', hcen]
  refine ExtraspecialFloor.floor hp ho' hz (fun a b => ?_) hcard ι hι
  rw [← hz, ← hcomm]
  exact commutator_mem_commutator (mem_top a) (mem_top b)

end SymmetricSubgroupAsymptotics.ExtraspecialSubgroupFloor
