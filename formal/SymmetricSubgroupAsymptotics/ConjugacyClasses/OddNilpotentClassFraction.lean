module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddClassOrderTransfer
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OddCriticalClassAsymptotic
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassCoefficientSeries
public import SymmetricSubgroupAsymptotics.GroupTheory.OddNilpotentProbability
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedCoefficientExpansion

@[expose] public section

/-!
# The nilpotent conjugacy classes of subgroups of `S_n`, odd degree

A critical subgroup of `S_{2R+1}` is nilpotent if it has a fixed point, and it is not if it has
an orbit of length 3 with the action of `S₃`. So the nilpotent classes of odd critical subgroups
are the even critical classes of `S_{2R}` (`oddCriticalClasses_nilpotentSum`). They make up a
fraction `c̃_R/(c̃_R + c̃_{R-1})` of the classes, up to `O(2^{-cR})`. This fraction is
`(3n/2)^{-1/4} (1 + O(n^{-1/4}))` (`classFraction_main_term`). Hence, if the class form of T1
holds, a class-random subgroup of `S_n` is nilpotent with probability
`(3n/2)^{-1/4} (1 + O(n^{-1/4}))` for odd `n` (`nilpotent_classProbability_odd_of_classT1`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
open Filter MulAction

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-! ### The indicator of nilpotency -/

open scoped Classical in
/-- The indicator of nilpotency, as an isomorphism invariant. -/
def nilpotentIndicator (G : Type) [Group G] : ℝ := if Group.IsNilpotent G then 1 else 0

theorem nilpotentIndicator_of_isNilpotent (G : Type) [Group G] (h : Group.IsNilpotent G) :
    nilpotentIndicator G = 1 := by
  unfold nilpotentIndicator
  rw [if_pos h]

theorem nilpotentIndicator_of_not_isNilpotent (G : Type) [Group G] (h : ¬ Group.IsNilpotent G) :
    nilpotentIndicator G = 0 := by
  unfold nilpotentIndicator
  rw [if_neg h]

theorem nilpotentIndicator_nonneg (G : Type) [Group G] : 0 ≤ nilpotentIndicator G := by
  unfold nilpotentIndicator
  split_ifs <;> norm_num

theorem abs_nilpotentIndicator_le (G : Type) [Group G] : |nilpotentIndicator G| ≤ 1 := by
  unfold nilpotentIndicator
  split_ifs <;> norm_num

theorem isGroupInvariant_nilpotentIndicator : IsGroupInvariant nilpotentIndicator := by
  intro G H _ _ e
  have h : Group.IsNilpotent G ↔ Group.IsNilpotent H := by
    constructor
    · intro hG
      exact Group.nilpotent_of_surjective e.toMonoidHom e.surjective
    · intro hH
      exact Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective
  by_cases hG : Group.IsNilpotent G
  · rw [nilpotentIndicator_of_isNilpotent G hG, nilpotentIndicator_of_isNilpotent H (h.mp hG)]
  · rw [nilpotentIndicator_of_not_isNilpotent G hG,
      nilpotentIndicator_of_not_isNilpotent H fun hH ↦ hG (h.mpr hH)]

/-- A sum of ones over a finite type is its cardinality. -/
theorem finsum_eq_card_of_forall_eq_one {α : Type*} (hα : Finite α) {f : α → ℝ}
    (h : ∀ a, f a = 1) : ∑ᶠ a, f a = Nat.card α := by
  rw [finsum_congr h]
  cases nonempty_fintype α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one]

/-! ### The nilpotent classes of odd critical subgroups -/

/-- The nilpotent classes of odd critical subgroups of `S_{2R+1}` are those with a fixed point,
and they number the even critical classes of `S_{2R}`. -/
theorem oddCriticalClasses_nilpotentSum (R : ℕ) (hR : 0 < R) :
    ∑ᶠ c : OddCriticalClasses R, nilpotentIndicator c.1.out = Nat.card (EvenCriticalClasses R) := by
  have hf := isGroupInvariant_nilpotentIndicator
  refine (sum_assembledOrbitProfilesClasses (X := Fin (2 * R + 1))
    (P := fun t ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R t)
      oddCriticalActionSubgroup 1)
    (oddCriticalIndexMultiplicity_injective R) (fun _ _ h ↦ h) oddCriticalAction_transitive
    oddCriticalAction_types_separated (fun c ↦ nilpotentIndicator c.out)).trans ?_
  have hclass : ∀ t : OddCriticalProfileIndex R,
      ∑ᶠ c : assembledOrbitProfileClasses
          (OrbitProfileFull (m := oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup 1)
          (Fin (2 * R + 1)), nilpotentIndicator c.1.out =
        ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries oddCriticalActionPoints
            (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup)
          {K // OrbitProfileFull oddCriticalActionSubgroup 1 K} _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural
            (oddCriticalIndexMultiplicity R t) oddCriticalActionSubgroup)),
          nilpotentIndicator q.out.1 := by
    intro t
    have hcard : Nat.card (OrbitProfilePoints oddCriticalActionPoints
        (oddCriticalIndexMultiplicity R t)) = 2 * R + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact oddCriticalIndex_degree R t
    exact sum_assembledOrbitProfileClasses (fun _ h ↦ h) (orbitProfileFull_family_natural _ _)
      oddCriticalAction_transitive oddCriticalAction_types_separated
      (Finite.equivFinOfCardEq hcard) hf
  rw [Fintype.sum_sum_type, ← add_zero (Nat.card (EvenCriticalClasses R) : ℝ)]
  congr 1
  · rw [evenCriticalClasses_card_eq, Nat.cast_sum, ← Finset.sum_coe_sort (criticalProfiles R)]
    refine Finset.sum_congr rfl fun p _ ↦ (hclass (Sum.inl p)).trans ?_
    rw [← singletonClasses_eq_criticalProfileClasses p.1]
    haveI : Finite (Subgroup (Equiv.Perm (OrbitProfilePoints oddCriticalActionPoints
        (oddCriticalIndexMultiplicity R (Sum.inl p))))) := finite_subgroup_perm
    exact finsum_eq_card_of_forall_eq_one (Quotient.finite _) fun q ↦
      nilpotentIndicator_of_isNilpotent _ (OrbitProfileFullOn.isNilpotent_of_fixed (q := p.1)
        ((orbitProfileFullOn_iff _ _ _).mpr q.out.2))
  · refine Finset.sum_eq_zero fun p _ ↦ (hclass (Sum.inr p)).trans ?_
    refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    exact nilpotentIndicator_of_not_isNilpotent _
      (OrbitProfileFullOn.not_isNilpotent_of_marker (q := p.1.1)
        ((orbitProfileFullOn_iff _ _ _).mpr q.out.2))

/-- The class sum of the nilpotent indicator at degree `2R + 1` is the number of even critical
classes of `S_{2R}`, plus a nonnegative part at most the number of noncritical classes. -/
theorem classInvariantSum_nilpotent_odd (R : ℕ) (hR : 0 < R) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) ↦
        ¬ IsCriticalSubgroup (2 * R + 1) H)) ∧
      classInvariantSum (2 * R + 1) nilpotentIndicator = Nat.card (EvenCriticalClasses R) + E := by
  refine ⟨∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) //
      ¬ IsCriticalSubgroup (2 * R + 1) H}, classTerm 0 H.1 * nilpotentIndicator H.1,
    finsum_nonneg fun H ↦ mul_nonneg (classTerm_nonneg 0 H.1) (nilpotentIndicator_nonneg _),
    ?_, ?_⟩
  · have hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R + 1).factorial →
        |nilpotentIndicator G| ≤ 1 := by
      intro G _ _ _
      exact abs_nilpotentIndicator_le G
    have h := noncriticalClassInvariantSum_abs_le (f := nilpotentIndicator) (2 * R + 1) 1 hB
    rw [one_mul] at h
    exact (le_abs_self _).trans h
  · rw [classInvariantSum_split, criticalClassInvariantSum_odd R isGroupInvariant_nilpotentIndicator,
      oddCriticalClasses_nilpotentSum R hR]

/-! ### The main term -/

/-- The class fraction `c̃_R/(c̃_R + c̃_{R-1})` in terms of the weighted parity coefficients at
`s = 1`. -/
theorem classFraction_eq_parity (R : ℕ) (hR : 0 < R) :
    classCoefficient R / (classCoefficient R + classCoefficient (R - 1)) =
      (weightedParityCoefficient 1 0 R : ℝ) / weightedParityCoefficient 1 1 R := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  have ha : weightedParityCoefficient 1 0 (k + 1) = weightedCriticalCoefficient 1 (k + 1) := by
    unfold weightedParityCoefficient
    rw [if_neg (show ¬ ((0 : ℕ) = 1 ∧ 0 < k + 1) from fun h ↦ absurd h.1 (by norm_num)),
      add_zero]
  have hb : weightedParityCoefficient 1 1 (k + 1) =
      weightedCriticalCoefficient 1 (k + 1) + weightedCriticalCoefficient 1 k / 2 := by
    unfold weightedParityCoefficient
    rw [if_pos (show (1 : ℕ) = 1 ∧ 0 < k + 1 from ⟨rfl, by omega⟩), Nat.add_sub_cancel]
    ring
  have key : ∀ a b : ℝ, 0 < a → 0 < b →
      (2 : ℝ) ^ (k + 1) * a / ((2 : ℝ) ^ (k + 1) * a + (2 : ℝ) ^ k * b) = a / (a + b / 2) := by
    intro a b ha hb
    have hd1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * a + (2 : ℝ) ^ k * b :=
      add_pos (mul_pos (by positivity) ha) (mul_pos (by positivity) hb)
    have hd2 : (0 : ℝ) < a + b / 2 := by linarith
    rw [div_eq_div_iff hd1.ne' hd2.ne']
    ring
  have h1 : (0 : ℝ) < weightedCriticalCoefficient 1 (k + 1) := by
    exact_mod_cast weightedCriticalCoefficient_pos 1 (k + 1)
  have h0 : (0 : ℝ) < weightedCriticalCoefficient 1 k := by
    exact_mod_cast weightedCriticalCoefficient_pos 1 k
  rw [Nat.add_sub_cancel, classCoefficient_eq, classCoefficient_eq, orderProfileCoefficient_eq,
    orderProfileCoefficient_eq, ha, hb]
  push_cast
  exact key _ _ h1 h0

/-- `c̃_R/(c̃_R + c̃_{R-1}) (3n/2)^{1/4} = 1 + O(1/L)` at `n = 2R + 1`, with `L = (48R)^{1/4}`. -/
theorem classFraction_main_term :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      |classCoefficient R / (classCoefficient R + classCoefficient (R - 1)) *
          (3 * ((2 * R + 1 : ℕ) : ℝ) / 2) ^ (1 / 4 : ℝ) - 1| ≤ D / weightedScale 1 R := by
  obtain ⟨K0, N0, h0⟩ := weightedParityCoefficient_log_expansion 1 0 (by norm_num)
  obtain ⟨K1, N1, h1⟩ := weightedParityCoefficient_log_expansion 1 1 le_rfl
  set K : ℝ := |K0| + |K1| with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp
    ((weightedScale_tendsto_atTop 1).eventually_ge_atTop (max 1 K))
  refine ⟨4 * K + 2, by linarith, max (max N0 N1) (max N2 1),
    (le_max_right N2 1).trans (le_max_right _ _), fun R hR ↦ ?_⟩
  have hR0 : N0 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR1 : N1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR2 : N2 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hRone : 1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have hRpos : 0 < R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hRone
  rw [classFraction_eq_parity R hRpos]
  set L : ℝ := weightedScale 1 R with hLdef
  have hLge := hN2 R hR2
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLge
  have hLK : K ≤ L := le_trans (le_max_right _ _) hLge
  have hL0 : 0 < L := by linarith
  set a : ℝ := (weightedParityCoefficient 1 0 R : ℝ) with hadef
  set b : ℝ := (weightedParityCoefficient 1 1 R : ℝ) with hbdef
  have ha0 : 0 < a := by rw [hadef]; exact_mod_cast weightedParityCoefficient_pos 1 0 R
  have hb0 : 0 < b := by rw [hbdef]; exact_mod_cast weightedParityCoefficient_pos 1 1 R
  set κ : ℝ := weightedShift 1 with hκdef
  have hκ : κ = 1 / 2 := by rw [hκdef]; unfold weightedShift; norm_num
  have hκL : 0 < κ * L := by rw [hκ]; exact mul_pos (by norm_num) hL0
  -- the two log expansions
  have he0 : |Real.log a - weightedLogMain 1 0 R| ≤ |K0| / L :=
    (h0 R hR0).trans (div_le_div_of_nonneg_right (le_abs_self K0) hL0.le)
  have he1 : |Real.log b - weightedLogMain 1 1 R| ≤ |K1| / L :=
    (h1 R hR1).trans (div_le_div_of_nonneg_right (le_abs_self K1) hL0.le)
  have hM : weightedLogMain 1 1 R = weightedLogMain 1 0 R + Real.log (κ * L) := by
    rw [hκdef, hLdef]
    unfold weightedLogMain
    push_cast
    ring
  set d : ℝ := (Real.log a - weightedLogMain 1 0 R) - (Real.log b - weightedLogMain 1 1 R)
    with hd
  have hdK : |d| ≤ K / L := by
    have e0 := abs_le.mp he0
    have e1 := abs_le.mp he1
    have hsum : K / L = |K0| / L + |K1| / L := by rw [hK, add_div]
    rw [hsum, abs_le]
    constructor <;> linarith
  have hd1 : |d| ≤ 1 := hdK.trans ((div_le_one hL0).mpr hLK)
  have hlog : Real.log (a / b) = d - Real.log (κ * L) := by
    rw [Real.log_div ha0.ne' hb0.ne', hd, hM]
    ring
  have hq : a / b = Real.exp d / (κ * L) := by
    rw [← Real.exp_log (div_pos ha0 hb0), hlog, Real.exp_sub, Real.exp_log hκL]
  -- the quartic roots
  set T : ℝ := (3 * ((2 * R + 1 : ℕ) : ℝ) / 2) ^ (1 / 4 : ℝ) with hTdef
  have hT0 : 0 < T := by rw [hTdef]; positivity
  have hT4 : T ^ 4 = 3 * (2 * (R : ℝ) + 1) / 2 := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    norm_num
  have hL4 : L ^ 4 = 48 * R := by
    have h := weightedScale_pow_four 1 R
    rw [← hLdef] at h
    unfold weightedQuartic at h
    norm_num at h
    linarith
  set u : ℝ := T / (κ * L) with hudef
  have hu0 : 0 < u := div_pos hT0 hκL
  have hu4 : u ^ 4 = 1 + 1 / (2 * R) := by
    rw [hudef, div_pow, mul_pow, hT4, hL4, hκ]
    field_simp
    ring
  have hR2pos : (0 : ℝ) < 2 * R := by linarith
  have hRne : (R : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hRinv : 0 ≤ 1 / (2 * (R : ℝ)) := by positivity
  have hRhalf : 1 / (2 * (R : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR2pos (by norm_num)]
    linarith
  have hu1 : 1 ≤ u :=
    le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hu0.le (by rw [one_pow, hu4]; linarith)
  have hu4' : u ≤ u ^ 4 := le_self_pow₀ hu1 (by norm_num)
  have hu2 : u ≤ 2 := by linarith
  have hL4R : L ≤ 4 * R := by
    have hR4 : (R : ℝ) ≤ (R : ℝ) ^ 4 := le_self_pow₀ hRr (by norm_num)
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    calc L ^ 4 = 48 * R := hL4
      _ ≤ 256 * (R : ℝ) ^ 4 := by linarith
      _ = (4 * R) ^ 4 := by ring
  have hRL : 1 / (2 * (R : ℝ)) ≤ 2 / L := by
    rw [div_le_div_iff₀ hR2pos hL0]
    linarith
  have hexp : |Real.exp d - 1| ≤ 2 * (K / L) :=
    (Real.abs_exp_sub_one_le hd1).trans (by linarith)
  have hqT : a / b * T = Real.exp d * u := by
    rw [hq, hudef]
    ring
  rw [hqT]
  calc |Real.exp d * u - 1| = |(Real.exp d - 1) * u + (u - 1)| := by congr 1; ring
    _ ≤ |Real.exp d - 1| * u + (u - 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hu0, abs_of_nonneg (by linarith : 0 ≤ u - 1)]
    _ ≤ 2 * (K / L) * 2 + 2 / L := by
        have := mul_le_mul hexp hu2 hu0.le (mul_nonneg (by norm_num) (div_nonneg hK0 hL0.le))
        linarith
    _ = (4 * K + 2) / L := by ring

/-! ### The probability -/

/-- A fraction squeezed between a count and the same count plus a small part. -/
theorem abs_frac_sub_le {nil A E s L q δ : ℝ} (hs : 0 < s) (hL : 0 < L) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hnil : nil = A + E) (hE0 : 0 ≤ E)
    (hE : E ≤ δ * s) (hA : |A - q * L| ≤ δ * L) (hsL : |s - L| ≤ δ * L) :
    |nil / s - q| ≤ 5 * δ := by
  have hsL' := abs_le.mp hsL
  have hA' := abs_le.mp hA
  have hδL : δ * L ≤ 1 / 2 * L := mul_le_mul_of_nonneg_right hδ hL.le
  have hL2 : L ≤ 2 * s := by linarith
  have hδL2 : δ * L ≤ δ * (2 * s) := mul_le_mul_of_nonneg_left hL2 hδ0
  have hδLn : 0 ≤ δ * L := mul_nonneg hδ0 hL.le
  have hq_up : q * (L - s) ≤ δ * L := by
    have h1 : q * (L - s) ≤ q * (δ * L) := mul_le_mul_of_nonneg_left (by linarith) hq0
    have h2 : q * (δ * L) ≤ 1 * (δ * L) := mul_le_mul_of_nonneg_right hq1 hδLn
    linarith
  have hq_lo : -(δ * L) ≤ q * (L - s) := by
    have h1 : q * (-(δ * L)) ≤ q * (L - s) := mul_le_mul_of_nonneg_left (by linarith) hq0
    have h2 : q * (δ * L) ≤ 1 * (δ * L) := mul_le_mul_of_nonneg_right hq1 hδLn
    linarith
  have hδs : 0 ≤ δ * s := mul_nonneg hδ0 hs.le
  have hid : nil / s - q = (nil - q * s) / s := by
    rw [sub_div, mul_div_assoc, div_self hs.ne', mul_one]
  rw [hid, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
  constructor <;> linarith

theorem rpow_neg_le_geometric {c x : ℝ} (hc : 0 ≤ c) (R : ℕ) (hx : (R : ℝ) ≤ x) :
    (2 : ℝ) ^ (-c * x) ≤ ((2 : ℝ) ^ (-c)) ^ R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [mul_le_mul_of_nonneg_left hx hc])

theorem eventually_mul_geometric_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, K * ((R : ℝ) * r ^ R) ≤ ε := by
  have h := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

set_option maxHeartbeats 400000 in
/-- If the class form of T1 holds, then for odd `n` a class-random subgroup of `S_n` is
nilpotent with probability `(3n/2)^{-1/4} (1 + O(n^{-1/4}))`. -/
theorem nilpotent_classProbability_odd_of_classT1 (hT : ClassT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |classInvariantSum n nilpotentIndicator / subgroupClassCount n /
          (3 * (n : ℝ) / 2) ^ (-(1 / 4 : ℝ)) - 1| ≤ C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨c1, K1, hc1, hK1, N1, hnon⟩ := noncriticalClassCount_le_of_classT1 hT
  obtain ⟨cT, KT, hcT, hKT, NT, hTn⟩ := hT
  obtain ⟨K5, hK5, N5, -, h5⟩ := evenCriticalClasses_relative_error
  obtain ⟨D, hD, N6, hN6, h6⟩ := classFraction_main_term
  have hr (c : ℝ) (hc : 0 < c) : 0 ≤ (2 : ℝ) ^ (-c) ∧ (2 : ℝ) ^ (-c) < 1 :=
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
  have hr1 := hr c1 hc1
  have hrT := hr cT hcT
  have hr5 := hr (1 / 64) (by norm_num)
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp
    (eventually_mul_geometric_le hr1.1 hr1.2 K1 (1 / 1000) (by norm_num))
  obtain ⟨MT, hMT⟩ := eventually_atTop.mp
    (eventually_mul_geometric_le hrT.1 hrT.2 KT (1 / 1000) (by norm_num))
  obtain ⟨M5, hM5⟩ := eventually_atTop.mp
    (eventually_mul_geometric_le hr5.1 hr5.2 K5 (1 / 1000) (by norm_num))
  refine ⟨D + 1, by linarith,
    2 * (max (max (max N1 NT) (max N5 N6)) (max (max M1 MT) M5) + 1) + 1, ?_⟩
  intro n hn hodd
  obtain ⟨R, rfl⟩ := hodd
  have hR : 0 < R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRn : (R : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by push_cast; linarith
  -- the three relative errors, as geometric terms in `R`
  set δ : ℝ := K1 * ((2 : ℝ) ^ (-c1)) ^ R + KT * ((2 : ℝ) ^ (-cT)) ^ R +
    K5 * ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ R with hδdef
  have hg1 : 0 ≤ K1 * ((2 : ℝ) ^ (-c1)) ^ R := mul_nonneg hK1.le (pow_nonneg hr1.1 R)
  have hgT : 0 ≤ KT * ((2 : ℝ) ^ (-cT)) ^ R := mul_nonneg hKT.le (pow_nonneg hrT.1 R)
  have hg5 : 0 ≤ K5 * ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ R :=
    mul_nonneg hK5.le (pow_nonneg hr5.1 R)
  have hδ0 : 0 ≤ δ := by linarith
  have hRδ : (R : ℝ) * δ ≤ 3 / 1000 := by
    have e1 := hM1 R (by omega)
    have eT := hMT R (by omega)
    have e5 := hM5 R (by omega)
    have : (R : ℝ) * δ = K1 * ((R : ℝ) * ((2 : ℝ) ^ (-c1)) ^ R) +
        KT * ((R : ℝ) * ((2 : ℝ) ^ (-cT)) ^ R) +
        K5 * ((R : ℝ) * ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ R) := by rw [hδdef]; ring
    rw [this]
    linarith
  have hδ2 : δ ≤ 1 / 2 := by linarith [mul_nonneg (sub_nonneg.mpr hRr) hδ0]
  -- the counts
  set s : ℝ := (subgroupClassCount (2 * R + 1) : ℝ) with hsdef
  have hs0 : 0 < s := by
    have h : 0 < subgroupClassCount (2 * R + 1) :=
      Nat.card_pos_iff.mpr ⟨⟨subgroupConjClass ⊥⟩, inferInstance⟩
    rw [hsdef]
    exact_mod_cast h
  have hc := classCoefficient_pos R
  have hc' := classCoefficient_pos (R - 1)
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  set L : ℝ := (binaryGaussianSum R : ℝ) * (classCoefficient R + classCoefficient (R - 1))
    with hLdef
  have hL0 : 0 < L := mul_pos hG (add_pos hc hc')
  set q : ℝ := classCoefficient R / (classCoefficient R + classCoefficient (R - 1)) with hqdef
  have hden : classCoefficient R + classCoefficient (R - 1) ≠ 0 := (add_pos hc hc').ne'
  have hq0 : 0 ≤ q := div_nonneg hc.le (add_pos hc hc').le
  have hq1 : q ≤ 1 := (div_le_one (add_pos hc hc')).mpr (by linarith)
  have hqL : q * L = (binaryGaussianSum R : ℝ) * classCoefficient R := by
    rw [show q * L = (binaryGaussianSum R : ℝ) * classCoefficient R *
        ((classCoefficient R + classCoefficient (R - 1)) /
          (classCoefficient R + classCoefficient (R - 1))) by rw [hqdef, hLdef]; ring,
      div_self hden, mul_one]
  obtain ⟨E, hE0, hEnc, hnil⟩ := classInvariantSum_nilpotent_odd R hR
  have hE : E ≤ δ * s := by
    have h := hnon (2 * R + 1) (by omega)
    have hp := rpow_neg_le_geometric hc1.le R hRn
    calc E ≤ _ := hEnc
      _ ≤ K1 * (2 : ℝ) ^ (-c1 * ((2 * R + 1 : ℕ) : ℝ)) * s := h
      _ ≤ K1 * ((2 : ℝ) ^ (-c1)) ^ R * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK1.le) hs0.le
      _ ≤ δ * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have hsL : |s - L| ≤ δ * L := by
    have h := hTn (2 * R + 1) (by omega)
    rw [classBenchmark_zero_odd R hR, ← hLdef] at h
    have hp := rpow_neg_le_geometric hcT.le R hRn
    have hid : s - L = (s / L - 1) * L := by rw [sub_mul, div_mul_cancel₀ s hL0.ne', one_mul]
    rw [hid, abs_mul, abs_of_pos hL0]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) hL0.le
    have := mul_le_mul_of_nonneg_left hp hKT.le
    linarith
  have hA : |(Nat.card (EvenCriticalClasses R) : ℝ) - q * L| ≤ δ * L := by
    have h := h5 R (by omega)
    have hp : (2 : ℝ) ^ (-(R : ℝ) / 64) ≤ ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ R := by
      rw [show -(R : ℝ) / 64 = -(1 / 64 : ℝ) * R by ring]
      exact rpow_neg_le_geometric (by norm_num) R le_rfl
    have hGc : 0 < (binaryGaussianSum R : ℝ) * classCoefficient R := mul_pos hG hc
    have hid : (Nat.card (EvenCriticalClasses R) : ℝ) - q * L =
        ((Nat.card (EvenCriticalClasses R) : ℝ) / ((binaryGaussianSum R : ℝ) * classCoefficient R)
          - 1) * ((binaryGaussianSum R : ℝ) * classCoefficient R) := by
      rw [hqL, sub_mul, div_mul_cancel₀ _ hGc.ne', one_mul]
    have hGcL : (binaryGaussianSum R : ℝ) * classCoefficient R ≤ L := by
      rw [hLdef]
      exact mul_le_mul_of_nonneg_left (by linarith) hG.le
    rw [hid, abs_mul, abs_of_pos hGc]
    have h' : |(Nat.card (EvenCriticalClasses R) : ℝ) /
        ((binaryGaussianSum R : ℝ) * classCoefficient R) - 1| ≤ δ := by
      have := mul_le_mul_of_nonneg_left hp hK5.le
      linarith
    calc _ ≤ δ * ((binaryGaussianSum R : ℝ) * classCoefficient R) :=
          mul_le_mul_of_nonneg_right h' hGc.le
      _ ≤ δ * L := mul_le_mul_of_nonneg_left hGcL hδ0
  have hfrac := abs_frac_sub_le hs0 hL0 hδ0 hδ2 hq0 hq1 hnil hE0 hE hA hsL
  -- the main term
  have hmain := h6 R (by omega)
  rw [← hqdef] at hmain
  set T : ℝ := (3 * ((2 * R + 1 : ℕ) : ℝ) / 2) ^ (1 / 4 : ℝ) with hTdef
  set ν : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) with hνdef
  have hn0 : (0 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hT0 : 0 < T := by rw [hTdef]; positivity
  have hν0 : 0 < ν := by rw [hνdef]; positivity
  have hT4 : T ^ 4 = 3 * (2 * (R : ℝ) + 1) / 2 := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    norm_num
  have hν4 : ν ^ 4 = 2 * (R : ℝ) + 1 := by
    rw [hνdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    push_cast
    norm_num
  have hνT : ν ≤ T := by
    rw [hνdef, hTdef]
    exact Real.rpow_le_rpow hn0 (by linarith) (by norm_num)
  have hT1 : 1 ≤ T :=
    le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hT0.le (by rw [one_pow, hT4]; linarith)
  have hT2 : T ^ 2 ≤ 5 * R := by
    have : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    linarith
  have hLsc : ν ≤ weightedScale 1 R := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (weightedScale_nonneg 1 R) ?_
    have h := weightedScale_pow_four 1 R
    unfold weightedQuartic at h
    norm_num at h
    rw [hν4]
    linarith
  have hscale : D / weightedScale 1 R ≤ D * ν⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith) hν0).mpr hLsc) hD.le
  have hδT : 5 * δ * T ≤ ν⁻¹ := by
    rw [← one_div, le_div_iff₀ hν0]
    have hTν : T * ν ≤ T * T := mul_le_mul_of_nonneg_left hνT hT0.le
    have h := mul_le_mul_of_nonneg_left (hTν.trans (by rw [← sq]; exact hT2 : T * T ≤ 5 * R)) hδ0
    linarith
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hn0, ← hTdef, ← hνdef, div_inv_eq_mul]
  set X : ℝ := classInvariantSum (2 * R + 1) nilpotentIndicator / s with hX
  calc |X * T - 1| = |(X - q) * T + (q * T - 1)| := by congr 1; ring
    _ ≤ |X - q| * T + |q * T - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hT0]
    _ ≤ 5 * δ * T + D * ν⁻¹ := by
        have := mul_le_mul_of_nonneg_right hfrac hT0.le
        linarith [hmain.trans hscale]
    _ ≤ (D + 1) * ν⁻¹ := by linarith

end SymmetricSubgroupAsymptotics
