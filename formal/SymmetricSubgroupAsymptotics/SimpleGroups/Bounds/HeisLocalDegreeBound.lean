import SymmetricSubgroupAsymptotics.SimpleGroups.ExtraspecialDegreeBound
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSFiveLocalEq

/-! AxiomMath's local data `HeisLocal p R` bound the index of every proper subgroup from below by
`min (2 * p ^ 2) (p ^ 3)`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.HeisLocalDegreeBound
open Subgroup ExtraspecialDegreeBound
open scoped commutatorElement

theorem Avoiding.mono {G : Type*} [Group G] [Finite G] {Q R : Subgroup G} {z : G} {m : ℕ} (h : Avoiding Q z m)
    (hQR : Q ≤ R) : Avoiding R z m :=
  fun A hA => (h A hA).trans (relIndex_mono_right A hQR)

/-- A nonabelian group `R` of order `p ^ 3` and exponent `p`, and an element `t` whose powers below `m` fix no
subgroup of order `p ^ 2` that contains the centre. -/
theorem le_index_of_order_cube {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] {p m : ℕ} (hp : p.Prime)
    {R : Subgroup S} (hcard : Nat.card R = p ^ 3)
    (hZ : Nat.card (R ⊓ centralizer (R : Set S) : Subgroup S) = p)
    (hcomm : ⁅R, R⁆ = R ⊓ centralizer (R : Set S)) (hexp : ∀ r ∈ R, r ^ p = 1)
    {t : S} (ht : t ∈ normalizer (R : Set S))
    (hline : ∀ k : ℕ, 0 < k → k < m → ∀ F : Subgroup S, R ⊓ centralizer (R : Set S) ≤ F → F ≤ R →
      F.relIndex R = p → t ^ k ∉ normalizer (F : Set S))
    (K : Subgroup S) (hK : K ≠ ⊤) : min (m * p ^ 2) (p ^ 3) ≤ K.index := by
  have : Fact p.Prime := ⟨hp⟩
  set Z := R ⊓ centralizer (R : Set S) with hZdef
  obtain ⟨y, hy, x, hx, hyx⟩ : ∃ y ∈ R, ∃ x ∈ R, ⁅y, x⁆ ≠ 1 := by
    by_contra hall
    push Not at hall
    have h1 : ⁅R, R⁆ = ⊥ := by
      rw [eq_bot_iff, commutator_le]
      exact fun a ha b hb => mem_bot.mpr (hall a ha b hb)
    rw [h1] at hcomm
    rw [← hcomm, card_bot] at hZ
    exact hp.one_lt.ne hZ
  set z := ⁅y, x⁆ with hzdef
  have hzZ : z ∈ Z := hcomm ▸ commutator_mem_commutator hy hx
  have hzo : orderOf z = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hexp z hzZ.1)) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hyx
    · exact h
  have hZz : zpowers z = Z := eq_of_le_of_card_ge (zpowers_le.mpr hzZ) (by rw [Nat.card_zpowers, hzo, hZ])
  have hcen : ∀ c ∈ Z, ∀ q ∈ R, q * c = c * q := fun c hc q hq => mem_centralizer_iff.mp hc.2 q hq
  have hav : Avoiding R z (p ^ 2) := by
    have h1 := avoiding_step (x := x) (y := y) (Q' := zpowers z) hp hzo (mem_zpowers z)
      (fun q hq => by rw [hZz] at hq; exact hcen z hzZ q hq.1) (hexp x hx) (hexp y hy)
      (fun q hq => by rw [hZz] at hq; exact (hcen q hq x hx).symm)
      (fun q hq => by rw [hZz] at hq; exact (hcen q hq y hy).symm)
      (by rw [hzdef, commutatorElement_def]; group) (avoiding_zpowers hp hzo)
    rw [← sq] at h1
    refine Avoiding.mono h1 (sup_le (zpowers_le.mpr hzZ.1) ((closure_le _).mpr ?_))
    rintro _ (rfl | rfl)
    · exact hx
    · exact hy
  have htZ : ∀ s ∈ normalizer (R : Set S), ∀ c ∈ Z, s * c * s⁻¹ ∈ Z := by
    intro s hs c hc
    refine ⟨(mem_normalizer_iff.mp hs c).mp hc.1, mem_centralizer_iff.mpr fun q hq => ?_⟩
    have h1 : s⁻¹ * q * s ∈ R := by
      have := (mem_normalizer_iff.mp (inv_mem hs) q).mp hq
      rwa [inv_inv] at this
    have h2 := hcen c hc _ h1
    calc q * (s * c * s⁻¹) = s * (s⁻¹ * q * s * c) * s⁻¹ := by group
      _ = s * (c * (s⁻¹ * q * s)) * s⁻¹ := by rw [h2]
      _ = s * c * s⁻¹ * q := by group
  have hpow : ∀ i : ℕ, t ^ i ∈ normalizer (R : Set S) := fun i => pow_mem ht i
  have hbase : ∀ k : ℕ, 0 < k → k < m → ∀ F : Subgroup S, z ∈ F → F ≤ R → t ^ k ∈ normalizer (F : Set S) →
      F = zpowers z ∨ F = R := by
    intro k hk0 hkm F hzF hFR hk
    have hZF : zpowers z ≤ F := zpowers_le.mpr hzF
    obtain ⟨e, he3, he⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ card_dvd_of_le hFR)
    have h1 : p ≤ Nat.card F := by
      have := card_le_of_le hZF
      rwa [Nat.card_zpowers, hzo] at this
    have h0 : e ≠ 0 := by
      rintro rfl
      rw [he, pow_zero] at h1
      exact absurd h1 (not_le.mpr hp.one_lt)
    have h4 : e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases h4 with rfl | rfl | rfl
    · left
      exact (eq_of_le_of_card_ge hZF (by rw [he, pow_one, Nat.card_zpowers, hzo])).symm
    · exfalso
      refine hline k hk0 hkm F (hZz ▸ hZF) hFR ?_ hk
      have h2 := relIndex_mul_card F R
      rw [inf_eq_left.mpr hFR] at h2
      have h3 : F.relIndex R * p ^ 2 = p * p ^ 2 := by
        rw [← he, h2, hcard, he]; ring
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) h3
    · right
      exact eq_of_le_of_card_ge hFR (by rw [he, hcard])
  have hmain := le_index_of_moves (r := m) hp hzo hzZ.1 (hcen z hzZ)
    (fun a ha b hb => by
      rw [hZz, ← hcomm, ← commutatorElement_def]
      exact commutator_mem_commutator ha hb)
    (by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt) hav (fun i => t ^ (i : ℕ))
    (fun i => by
      rw [hZz]
      have := htZ _ (inv_mem (hpow i)) z hzZ
      rwa [inv_inv] at this)
    (fun i => hpow i)
    (fun i j hij F hzF hFR hn => by
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
      · refine hbase ((j : ℕ) - i) (by omega) (by omega) F hzF hFR ?_
        have h1 : t ^ ((j : ℕ) - i) = (t ^ (i : ℕ))⁻¹ * t ^ (j : ℕ) := by
          rw [eq_inv_mul_iff_mul_eq, ← pow_add]; congr 1; omega
        rwa [h1]
      · exact absurd (Fin.ext h) hij
      · refine hbase ((i : ℕ) - j) (by omega) (by omega) F hzF hFR ?_
        have h1 : t ^ ((i : ℕ) - j) = ((t ^ (i : ℕ))⁻¹ * t ^ (j : ℕ))⁻¹ := by
          rw [mul_inv_rev, inv_inv, eq_inv_mul_iff_mul_eq, ← pow_add]; congr 1; omega
        rw [h1]
        exact inv_mem hn) K hK
  rwa [hcard] at hmain

end SymmetricSubgroupAsymptotics.HeisLocalDegreeBound
