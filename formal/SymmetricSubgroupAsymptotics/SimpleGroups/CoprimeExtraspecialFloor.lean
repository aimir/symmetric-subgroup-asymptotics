import SymmetricSubgroupAsymptotics.SimpleGroups.NormalizedExtraspecialFloor
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! A nonabelian group `Q` of order `p ^ (2 * n + 1)` with an automorphism `t` of order a power of a prime `r`, where `p` has
order `2 * n` modulo `r`: then `Q` is extraspecial, `t` acts irreducibly, and a simple group that contains
`Q ⟨t⟩` has no proper subgroup of index below `min (r * p ^ (n + 1)) (p ^ (2 * n + 1))`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.CoprimeExtraspecialFloor
open Subgroup SimpleIndexFloor

section Count
variable {M : Type*} [Group M] {t : M} {r k : ℕ}

theorem card_modEq [Finite M] (hr : r.Prime) (ht : t ^ r ^ k = 1) (W : Subgroup M) (hW : ∀ w ∈ W, t * w * t⁻¹ ∈ W) :
    Nat.card W ≡ Nat.card (W ⊓ centralizer {t} : Subgroup M) [MOD r] := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Fintype W := Fintype.ofFinite _
  let f : Function.End W := fun w => ⟨t * w * t⁻¹, hW w w.2⟩
  have hf : ∀ (j : ℕ) (w : W), ((f ^ j) w : M) = t ^ j * w * (t ^ j)⁻¹ := by
    intro j
    induction j with
    | zero =>
      intro w
      rw [pow_zero, pow_zero, inv_one, one_mul, mul_one]
      rfl
    | succ j ih =>
      intro w
      rw [pow_succ']
      change t * ((f ^ j) w : M) * t⁻¹ = _
      rw [ih, pow_succ', mul_inv_rev]
      group
  have h1 : f ^ r ^ k = 1 := by
    funext w
    apply Subtype.ext
    rw [hf, ht, inv_one, one_mul, mul_one]
    rfl
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h2
  have h4 : Nat.card f.fixedPoints = Nat.card (W ⊓ centralizer {t} : Subgroup M) := by
   refine Nat.card_congr ⟨fun x => ⟨x.1, x.1.2, ?_⟩, fun x => ⟨⟨x, x.2.1⟩, ?_⟩, fun x => rfl, fun x => rfl⟩
   · have h3 : t * (x.1 : M) * t⁻¹ = x.1 := congrArg Subtype.val x.2
     exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h3).symm
   · have h3 := mem_centralizer_singleton_iff.mp x.2.2
     apply Subtype.ext
     change t * (x : M) * t⁻¹ = x
     rw [← h3, mul_inv_cancel_right]
  rw [← h4]
  exact h2

end Count

/-- The arithmetic: `p` has order `2 * n` modulo `r`. -/
structure Order (p n r : ℕ) : Prop where
  pos : 1 ≤ n
  dvd : p ^ (2 * n) ≡ 1 [MOD r]
  min : ∀ j, 0 < j → j < 2 * n → ¬p ^ j ≡ 1 [MOD r]

theorem cancel {p r : ℕ} (hpr : r.Coprime p) {i j : ℕ} (hij : i ≤ j) (h : p ^ j ≡ p ^ i [MOD r]) :
    p ^ (j - i) ≡ 1 [MOD r] := by
  refine Nat.ModEq.cancel_left_of_coprime (c := p ^ i) (Nat.Coprime.pow_right i hpr) ?_
  rw [← pow_add, Nat.add_sub_cancel' hij, mul_one]
  exact h

section Structure
variable {M : Type*} [Group M] [Finite M] {Q : Subgroup M} [Q.Normal] {t : M} {p n r k : ℕ}

theorem exponent (hp : p.Prime) (hcard : Nat.card Q = p ^ (2 * n + 1)) {W : Subgroup M} (hW : W ≤ Q) :
    ∃ j ≤ 2 * n + 1, Nat.card W = p ^ j :=
  (Nat.dvd_prime_pow hp).mp (hcard ▸ card_dvd_of_le hW)

theorem card_fixed (hp : p.Prime) (hr : r.Prime) (hpr : r.Coprime p) (ho : Order p n r) (ht : t ^ r ^ k = 1)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (hne : ∃ q ∈ Q, q * t ≠ t * q) :
    Nat.card (Q ⊓ centralizer {t} : Subgroup M) = p := by
  obtain ⟨c, hc, hC⟩ := exponent hp hcard (inf_le_left : Q ⊓ centralizer {t} ≤ Q)
  have h1 := card_modEq hr ht Q fun w hw => Normal.conj_mem inferInstance w hw t
  rw [hcard, hC] at h1
  have h2 := cancel hpr hc h1
  have hc' : c ≠ 2 * n + 1 := by
    rintro rfl
    obtain ⟨q, hq, hqt⟩ := hne
    have h3 : Q ⊓ centralizer {t} = Q := eq_of_le_of_card_ge inf_le_left (by rw [hC, hcard])
    have h4 : q ∈ Q ⊓ centralizer {t} := by rw [h3]; exact hq
    exact hqt (mem_centralizer_singleton_iff.mp h4.2)
  have h3 : ¬2 * n + 1 - c < 2 * n := fun h => ho.min _ (by omega) h h2
  have h4 : c ≠ 0 := by
    rintro rfl
    have h5 : p ^ (2 * n) * p ^ 1 ≡ 1 * p ^ 1 [MOD r] := ho.dvd.mul_right _
    rw [← pow_add, one_mul] at h5
    exact ho.min 1 one_pos (by have := ho.pos; omega) (h5.symm.trans h2)
  have h5 : c = 1 := by omega
  rw [hC, h5, pow_one]

/-- An invariant subgroup of `Q` that meets the fixed points has order `p` or is `Q`. -/
theorem invariant (hp : p.Prime) (hr : r.Prime) (hpr : r.Coprime p) (ho : Order p n r) (ht : t ^ r ^ k = 1)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (hne : ∃ q ∈ Q, q * t ≠ t * q) {W : Subgroup M} (hWQ : W ≤ Q)
    (hW : ∀ w ∈ W, t * w * t⁻¹ ∈ W) (hC : Q ⊓ centralizer {t} ≤ W) : W = Q ⊓ centralizer {t} ∨ W = Q := by
  have hCc := card_fixed hp hr hpr ho ht hcard hne
  obtain ⟨k, hk, hWc⟩ := exponent hp hcard hWQ
  have h1 := card_modEq hr ht W hW
  have h2 : W ⊓ centralizer {t} = Q ⊓ centralizer {t} :=
    le_antisymm (inf_le_inf_right _ hWQ) (le_inf hC inf_le_right)
  rw [h2, hCc, hWc] at h1
  have hk1 : 1 ≤ k := by
    by_contra h
    have h3 : k = 0 := by omega
    have h4 := card_le_of_le hC
    rw [hCc, hWc, h3, pow_zero] at h4
    exact absurd hp.one_lt (by omega)
  have h3 : p ^ (k - 1) ≡ 1 [MOD r] := cancel hpr hk1 (by rw [pow_one]; exact h1)
  by_cases hk2 : k = 1
  · exact .inl (eq_of_le_of_card_ge hC (by rw [hWc, hCc, hk2, pow_one])).symm
  · have h4 : ¬k - 1 < 2 * n := fun h => ho.min _ (by omega) h h3
    have h5 : k = 2 * n + 1 := by omega
    exact .inr (eq_of_le_of_card_ge hWQ (by rw [hWc, hcard, h5]))

/-- The centre of `Q`, seen in `M`, consists of the fixed points. -/
theorem center_eq (hp : p.Prime) (hr : r.Prime) (hpr : r.Coprime p) (ho : Order p n r) (ht : t ^ r ^ k = 1)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (hne : ∃ q ∈ Q, q * t ≠ t * q) (hab : ∃ a ∈ Q, ∃ b ∈ Q, a * b ≠ b * a) :
    (center Q).map Q.subtype = Q ⊓ centralizer {t} := by
  have : Fact p.Prime := ⟨hp⟩
  have hQp : IsPGroup p Q := IsPGroup.of_card hcard
  have hCc := card_fixed hp hr hpr ho ht hcard hne
  obtain ⟨a, ha, b, hb, hab⟩ := hab
  have hnc : (center Q).map Q.subtype ≠ Q := by
    intro h
    have h1 : a ∈ (center Q).map Q.subtype := by rw [h]; exact ha
    obtain ⟨a', ha', rfl⟩ := h1
    exact hab (congrArg Subtype.val (mem_center_iff.mp ha' ⟨b, hb⟩)).symm
  have hle : (center Q).map Q.subtype ≤ Q := map_subtype_le _
  have hinv : ∀ w ∈ (center Q).map Q.subtype, t * w * t⁻¹ ∈ (center Q).map Q.subtype := by
    intro w hw
    exact Normal.conj_mem inferInstance w hw t
  obtain ⟨k, hk, hZc⟩ := exponent hp hcard hle
  have hZc' : Nat.card (center Q) = p ^ k := by rw [← hZc, card_map_of_injective Q.subtype_injective]
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.one_lt)
    have h1 := hQp.center_nontrivial
    have h2 := Finite.one_lt_card_iff_nontrivial.mpr h1
    rw [hZc', pow_zero] at h2
    exact absurd h2 (lt_irrefl _)
  have hk2 : k ≠ 2 * n + 1 := by
    rintro rfl
    exact hnc (eq_of_le_of_card_ge hle (by rw [hZc, hcard]))
  have hk3 : k ≠ 2 * n := by
    rintro rfl
    have h1 := (center Q).card_mul_index
    rw [hZc', hcard, pow_succ] at h1
    have h2 : Nat.card (Q ⧸ center Q) = p := by
      rw [← index_eq_card]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1
    have h3 : IsCyclic (Q ⧸ center Q) := isCyclic_of_prime_card h2
    have h4 := (commutative_of_cyclic_center_quotient (QuotientGroup.mk' (center Q))
      (by rw [QuotientGroup.ker_mk'])) ⟨a, ha⟩ ⟨b, hb⟩
    exact hab (congrArg Subtype.val h4)
  -- the fixed points of `t` on the centre
  have h1 := card_modEq hr ht _ hinv
  obtain ⟨j, hj, hF⟩ := exponent hp hcard
    (inf_le_left.trans hle : (center Q).map Q.subtype ⊓ centralizer {t} ≤ Q)
  have hsub : (center Q).map Q.subtype ⊓ centralizer {t} ≤ Q ⊓ centralizer {t} := inf_le_inf_right _ hle
  have hj1 : j ≤ 1 := by
    have h2 := card_le_of_le hsub
    rw [hF, hCc] at h2
    by_contra h
    have h3 : p ^ 1 < p ^ j := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at h3
    omega
  rw [hZc, hF] at h1
  have hj2 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h1
    exact ho.min k (by omega) (by omega) h1
  have hj3 : j = 1 := by omega
  have h5 : (center Q).map Q.subtype ⊓ centralizer {t} = Q ⊓ centralizer {t} :=
    eq_of_le_of_card_ge hsub (by rw [hF, hCc, hj3, pow_one])
  exact (invariant hp hr hpr ho ht hcard hne hle hinv (h5 ▸ inf_le_left)).resolve_right hnc

theorem contains_fixed (hp : p.Prime) (hr : r.Prime) (hpr : r.Coprime p) (ho : Order p n r) (ht : t ^ r ^ k = 1)
    (hcard : Nat.card Q = p ^ (2 * n + 1)) (hne : ∃ q ∈ Q, q * t ≠ t * q) (hab : ∃ a ∈ Q, ∃ b ∈ Q, a * b ≠ b * a)
    {W : Subgroup M} [W.Normal] (hWQ : W ≤ Q) (hW : W ≠ ⊥) : Q ⊓ centralizer {t} ≤ W := by
  have : Fact p.Prime := ⟨hp⟩
  have hQp : IsPGroup p Q := IsPGroup.of_card hcard
  have : Group.IsNilpotent Q := hQp.isNilpotent
  have hCc := card_fixed hp hr hpr ho ht hcard hne
  have hcen := center_eq hp hr hpr ho ht hcard hne hab
  have h1 : W.subgroupOf Q ≠ ⊥ := by
    rw [Ne, subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hWQ]
    exact hW
  have h2 := Group.IsNilpotent.inf_center_ne_bot_of_normal h1
  obtain ⟨⟨x, hx⟩, hx0⟩ := ne_bot_iff_exists_ne_one.mp h2
  have hx1 : x ≠ 1 := fun h => hx0 (Subtype.ext h)
  have hxC : (x : M) ∈ Q ⊓ centralizer {t} := hcen ▸ ⟨x, hx.2, rfl⟩
  have hxW : (x : M) ∈ W := mem_subgroupOf.mp hx.1
  have h3 : Nat.card (W ⊓ (Q ⊓ centralizer {t}) : Subgroup M) ∣ p := hCc ▸ card_dvd_of_le inf_le_right
  rcases (Nat.dvd_prime hp).mp h3 with h4 | h4
  · have h5 := card_eq_one.mp h4
    have h6 : (x : M) ∈ W ⊓ (Q ⊓ centralizer {t}) := ⟨hxW, hxC⟩
    rw [h5, mem_bot] at h6
    exact absurd (Subtype.ext h6) hx1
  · exact inf_eq_right.mp (eq_of_le_of_card_ge inf_le_right (by rw [h4, hCc]))

end Structure

theorem floor {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (U : Subgroup S) {t : S} {p n r k b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : r.Coprime p) (ho : Order p n r) (ht : t ^ r ^ k = 1)
    (hcard : Nat.card U = p ^ (2 * n + 1)) (htU : t ∈ normalizer (U : Set S)) (hne : ∃ q ∈ U, q * t ≠ t * q)
    (hab : ∃ a ∈ U, ∃ b ∈ U, a * b ≠ b * a) (h1 : b ≤ r * p ^ (n + 1)) (h2 : b ≤ p ^ (2 * n + 1)) : Floor S b := by
  let M : Subgroup S := U ⊔ zpowers t
  have hUM : U ≤ M := le_sup_left
  have htM : t ∈ M := (le_sup_right : zpowers t ≤ M) (mem_zpowers t)
  have hMN : M ≤ normalizer (U : Set S) := sup_le le_normalizer (zpowers_le.mpr htU)
  let Q : Subgroup M := U.subgroupOf M
  have hQN : Q.Normal := normal_subgroupOf_of_le_normalizer hMN
  let s : M := ⟨t, htM⟩
  have hs : s ^ r ^ k = 1 := Subtype.ext ht
  have hQc : Nat.card Q = p ^ (2 * n + 1) := by rw [← hcard, Nat.card_congr (subgroupOfEquivOfLe hUM).toEquiv]
  have hne' : ∃ q ∈ Q, q * s ≠ s * q := by
    obtain ⟨q, hq, h⟩ := hne
    exact ⟨⟨q, hUM hq⟩, mem_subgroupOf.mpr hq, fun h' => h (congrArg Subtype.val h')⟩
  have hab' : ∃ a ∈ Q, ∃ b ∈ Q, a * b ≠ b * a := by
    obtain ⟨a, ha, b, hb, h⟩ := hab
    exact ⟨⟨a, hUM ha⟩, mem_subgroupOf.mpr ha, ⟨b, hUM hb⟩, mem_subgroupOf.mpr hb, fun h' => h (congrArg Subtype.val h')⟩
  have hCc := card_fixed hp hr hpr ho hs hQc hne'
  have hcen := center_eq hp hr hpr ho hs hQc hne' hab'
  have hcc : Nat.card (center Q) = p := by rw [← hCc, ← hcen, card_map_of_injective Q.subtype_injective]
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (center Q) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcc]; exact hp.one_lt)
  obtain ⟨u, hu⟩ := exists_ne (1 : center Q)
  have ho' : orderOf (u : Q) = p := by
    rw [orderOf_coe]
    have h1 : orderOf u ∣ p := hcc ▸ orderOf_dvd_natCard u
    exact ((Nat.dvd_prime hp).mp h1).resolve_left fun h => hu (orderOf_eq_one_iff.mp h)
  have hz : center Q = zpowers (u : Q) := by
    refine (eq_of_le_of_card_ge (zpowers_le.mpr u.2) ?_).symm
    rw [Nat.card_zpowers, ho', hcc]
  -- the derived subgroup is the centre
  have hder : (commutator Q).map Q.subtype ≤ Q ⊓ centralizer {s} := by
    have hle : (commutator Q).map Q.subtype ≤ Q := map_subtype_le _
    have hQp : IsPGroup p Q := IsPGroup.of_card hQc
    have hnil : Group.IsNilpotent Q := hQp.isNilpotent
    have hnt : Nontrivial Q := ⟨u, 1, fun h => hu (Subtype.ext h)⟩
    by_cases hbot : (commutator Q).map Q.subtype = ⊥
    · rw [hbot]; exact bot_le
    · have h3 := contains_fixed hp hr hpr ho hs hQc hne' hab' hle hbot
      rcases invariant hp hr hpr ho hs hQc hne' hle (fun w hw => Normal.conj_mem inferInstance w hw s) h3 with h | h
      · exact h.le
      · have h4 : commutator Q = ⊤ := by
          apply map_injective Q.subtype_injective
          rw [h, ← MonoidHom.range_eq_map, range_subtype]
        exact absurd h4 (Group.IsSolvable.commutator_lt_top_of_nontrivial Q).ne
  refine NormalizedExtraspecialFloor.floor (M := M) (Q := Q) (z := (u : Q)) (w := p) (r := r) hp ho' hz (fun a b => ?_) hQc
    (fun H hH hne => ?_) (fun W hW hWQ hzW hcomm => ?_) h1 ?_ M.subtype M.subtype_injective
  · rw [← hz]
    have h3 : ((a * b * a⁻¹ * b⁻¹ : Q) : M) ∈ (center Q).map Q.subtype := by
      rw [hcen]
      exact hder ⟨_, commutator_mem_commutator (mem_top a) (mem_top b), rfl⟩
    obtain ⟨c, hc, hce⟩ := h3
    have hce' : c = a * b * a⁻¹ * b⁻¹ := Subtype.ext hce
    rwa [← hce']
  · have h3 : H.index ∣ r ^ k := by
      refine (index_dvd_of_le hH).trans ?_
      have h4 : zpowers s ⊔ Q = ⊤ := by
        apply map_injective M.subtype_injective
        rw [Subgroup.map_sup, MonoidHom.map_zpowers, map_subgroupOf_eq_of_le hUM, ← MonoidHom.range_eq_map, range_subtype]
        exact sup_comm _ _
      have h5 : Q.index = Q.relIndex (zpowers s) := by
        rw [← relIndex_top_right, ← h4, relIndex_sup_right]
      rw [h5]
      refine (relIndex_dvd_card _ _).trans ?_
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one hs
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).mp h3
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd (index_eq_one.mp (by rw [hj, pow_zero])) hne
    · rw [hj]
      exact Nat.le_self_pow hj0.ne' r
  · have h3 : Q ⊓ centralizer {s} ≤ W := by
      rw [← hcen]
      rintro _ ⟨c, hc, rfl⟩
      rw [hz] at hc
      obtain ⟨k, rfl⟩ := hc
      exact W.zpow_mem hzW k
    rcases invariant hp hr hpr ho hs hQc hne' hWQ (fun w hw => Normal.conj_mem inferInstance w hw s) h3 with h | h
    · rw [h, hCc]
    · obtain ⟨a, ha, b, hb, h'⟩ := hab'
      exact absurd (hcomm a (h ▸ ha) b (h ▸ hb)) h'
  · calc b * p ≤ p ^ (2 * n + 1) * p := Nat.mul_le_mul_right p h2
      _ = p ^ (2 * n + 2) := by rw [← pow_succ]

theorem order_two_five : Order 2 2 5 := ⟨by decide, by decide, fun j h1 h2 => by interval_cases j <;> decide⟩
theorem order_five_three : Order 5 1 3 := ⟨by decide, by decide, fun j h1 h2 => by interval_cases j; decide⟩
theorem order_three_five : Order 3 2 5 := ⟨by decide, by decide, fun j h1 h2 => by interval_cases j <;> decide⟩

end SymmetricSubgroupAsymptotics.CoprimeExtraspecialFloor
