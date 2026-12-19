module

public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupSectors
public import SymmetricSubgroupAsymptotics.Counting.ShiftedCoefficientRatio
public import SymmetricSubgroupAsymptotics.Counting.EvenCriticalAsymptotic
public import SymmetricSubgroupAsymptotics.Analysis.Saddle

@[expose] public section

/-!
# The probability that a subgroup of `S_n` is nilpotent, for odd `n`

A critical subgroup of `S_{2R+1}` either has a fixed point, and is then a 2-group, or has an
orbit of length 3 with the action of `S₃`, and is then not nilpotent. So the nilpotent critical
subgroups are those with a fixed point, `OddFixedSector R`. There are
`(2R+1) · #EvenCriticalSubgroups R` of them (`oddFixedSector_card`), a fraction
`c_R / (c_R + c_{R-1}/6)` of `exactBenchmark (2R+1)` up to `O(2^{-R/32})`. The ratio
`c_{R-1}/c_R` differs from the saddle point `ρ_R` by `O(1)`, and so does `(48n)^{1/4}`
(`fixedFraction_main_term`). Hence, if T1 holds, a subgroup of `S_n` is nilpotent with
probability `6 (48n)^{-1/4} (1 + O(n^{-1/4}))` (`nilpotent_probability_odd_of_T1`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

/-- The symmetric group `S₃` is not nilpotent: its center is trivial. -/
theorem perm_fin_three_not_isNilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro hnil
  apply Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3))
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  rw [Subgroup.mem_bot]
  have fixes : ∀ a b c : Fin 3, Equiv.swap a b c = c →
      (∀ x : Fin 3, Equiv.swap a b x = x → x = c) → g c = c := by
    intro a b c habc huniq
    apply huniq
    have h := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f c) (hg (Equiv.swap a b))
    simp only [Equiv.Perm.mul_apply, habc] at h
    exact h
  have g0 := fixes 1 2 0 (by decide) (by decide)
  have g1 := fixes 0 2 1 (by decide) (by decide)
  have g2 := fixes 0 1 2 (by decide) (by decide)
  ext x
  fin_cases x <;> simp [g0, g1, g2]

namespace OrbitProfileFullOn

variable {X : Type*} {q : CriticalProfile} {H : Subgroup (Equiv.Perm X)}

/-- A subgroup with a full orbit profile that has an orbit of length 3 with the action of `S₃`
is not nilpotent. -/
theorem not_isNilpotent_of_marker
    {e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity true q) ≃ X}
    (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) : ¬ Group.IsNilpotent H := by
  intro hnil
  let j : Fin (oddCriticalMultiplicity true q .marker) :=
    ⟨0, by simp [oddCriticalMultiplicity]⟩
  have hsurj : Function.Surjective (hH.blockHom .marker j) := fun u ↦
    hH.exists_blockHom_eq .marker j (u := u) (Subgroup.mem_top u)
  exact perm_fin_three_not_isNilpotent (Group.nilpotent_of_surjective _ hsurj)

/-- A subgroup with a full orbit profile that has a fixed point instead of an orbit of length 3
is nilpotent. -/
theorem isNilpotent_of_fixed [Finite X]
    {e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity false q) ≃ X}
    (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) : Group.IsNilpotent H :=
  (IsCriticalSubgroup.isPGroup_two_of_fixed hH).isNilpotent

end OrbitProfileFullOn

/-- The critical subgroups of `S_{2R+1}` with a fixed point. -/
abbrev OddFixedSector (R : ℕ) :=
  OddCriticalSector R (Sum.inl : criticalProfiles R → OddCriticalProfileIndex R)

theorem OddFixedSector.isNilpotent {R : ℕ} (H : OddFixedSector R) : Group.IsNilpotent H.1 := by
  obtain ⟨t, e, K, hK, hKH⟩ := H.2
  have hfull := ((orbitProfileFullOn_iff oddCriticalActionSubgroup 1 K).mpr hK).relabel e
  rw [hKH] at hfull
  exact hfull.isNilpotent_of_fixed

/-- The critical subgroups with a fixed point are nilpotent. -/
theorem card_oddFixedSector_le (R : ℕ) :
    Nat.card (OddFixedSector R) ≤
      Nat.card {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) // Group.IsNilpotent H} :=
  Nat.card_le_card_of_injective (fun H ↦ ⟨H.1, H.isNilpotent⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- The nilpotent subgroups of `S_{2R+1}` are noncritical or critical with a fixed point. -/
theorem card_isNilpotent_le (R : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) // Group.IsNilpotent H} ≤
      Nat.card {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) //
          ¬ IsCriticalSubgroup (2 * R + 1) H} + Nat.card (OddFixedSector R) := by
  refine (natCard_subtype_le_add (fun H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) ↦
    Group.IsNilpotent H) (IsCriticalSubgroup (2 * R + 1))).trans (Nat.add_le_add_left ?_ _)
  refine (card_isCriticalSubgroup_odd_le R (fun H ↦ Group.IsNilpotent H)).trans ?_
  refine AssembledOrbitProfilesOn.card_subtype_le
    (m := oddCriticalIndexMultiplicity R)
    (P := fun t ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R t)
      oddCriticalActionSubgroup 1)
    (Sum.inl : criticalProfiles R → OddCriticalProfileIndex R)
    (fun H ↦ Group.IsNilpotent H) (fun t e K hK hQ ↦ ?_)
  rcases t with t | t
  · exact ⟨t, rfl⟩
  · exact absurd hQ (((orbitProfileFullOn_iff oddCriticalActionSubgroup 1 K).mpr hK).relabel
      e).not_isNilpotent_of_marker

/-- There are `2R+1` critical subgroups of `S_{2R+1}` with a fixed point for each critical
subgroup of `S_{2R}`. -/
theorem oddFixedSector_card (R : ℕ) :
    (Nat.card (OddFixedSector R) : ℚ) = (2 * R + 1) * Nat.card (EvenCriticalSubgroups R) := by
  have hsum (p : criticalProfiles R) :
      ((oddCriticalIndexPair R (Sum.inl p)).2.weight /
          (if (oddCriticalIndexPair R (Sum.inl p)).1 then 6 else 1)) *
        (Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R (Sum.inl p)).1
          (oddCriticalIndexPair R (Sum.inl p)).2) : ℚ) =
      p.1.weight * Nat.card (CriticalModelSubgroups p.1) := by
    simp only [oddCriticalIndexPair, Bool.false_eq_true, ↓reduceIte, div_one]
    rw [oddSingletonModel_card]
  rw [oddCriticalSector_card R _ Sum.inl_injective]
  simp only [hsum]
  rw [evenCriticalSubgroups_card R, Nat.factorial_succ]
  push_cast
  ring

/-- The critical subgroups with a fixed point, relative to the benchmark. -/
theorem oddFixedSector_ratio (R : ℕ) (hR : 0 < R) :
    (Nat.card (OddFixedSector R) : ℝ) / exactBenchmark (2 * R + 1) =
      (Nat.card (EvenCriticalSubgroups R) : ℝ) / exactBenchmark (2 * R) *
        ((criticalCoefficient R : ℝ) /
          (criticalCoefficient R + criticalCoefficient (R - 1) / 6)) := by
  have hA : (Nat.card (OddFixedSector R) : ℝ) =
      (2 * R + 1) * Nat.card (EvenCriticalSubgroups R) := by
    exact_mod_cast oddFixedSector_card R
  have hG : (binarySubspaceCount R : ℝ) ≠ 0 := by
    exact_mod_cast (binarySubspaceCount_pos R).ne'
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hc1 : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  have hS : (criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6 ≠ 0 :=
    (add_pos hc (div_pos hc1 (by norm_num))).ne'
  have hcne : (criticalCoefficient R : ℝ) ≠ 0 := hc.ne'
  have hf : ((2 * R).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
  rw [hA, exactBenchmark_two_mul_add_one R hR, exactBenchmark_two_mul R, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(48n)^{1/4}` and the saddle point of rank `R = (n-1)/2` differ by at most 128. -/
theorem saddleRadius_quarticRoot (R : ℕ) (hR : 0 < R) {T : ℝ} (hT1 : 1 ≤ T)
    (hT : T ^ 4 = 48 * (2 * R + 1)) :
    saddleRadius R ≤ T ∧ T - saddleRadius R ≤ 128 := by
  have hρ := saddleRadius_pos R hR
  have hmean := saddleMean_saddleRadius R hR
  unfold saddleMean at hmean
  have hT0 : 0 ≤ T := by linarith
  have hdiff : T ^ 4 - saddleRadius R ^ 4 =
      48 + 48 * saddleRadius R + 32 * saddleRadius R ^ 2 := by
    rw [hT]; linarith
  have hle : saddleRadius R ≤ T := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hT0
    nlinarith [sq_nonneg (saddleRadius R)]
  refine ⟨hle, ?_⟩
  have hrest : 0 ≤ T ^ 2 * saddleRadius R + T * saddleRadius R ^ 2 + saddleRadius R ^ 3 :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg T) hρ.le) (mul_nonneg hT0 (sq_nonneg _)))
      (pow_nonneg hρ.le 3)
  have hfac : (T - saddleRadius R) * T ^ 3 ≤ T ^ 4 - saddleRadius R ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hrest]
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
  have hTT3 : T ≤ T ^ 3 := le_self_pow₀ hT1 (by norm_num)
  have hT2T3 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT1 (by norm_num)
  have hρ2 : saddleRadius R ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hρ.le hle 2
  have hbound : (T - saddleRadius R) * T ^ 3 ≤ 128 * T ^ 3 := by nlinarith
  exact le_of_mul_le_mul_right hbound (by positivity)

/-- The fraction `c_R / (c_R + c_{R-1}/6)` of the critical subgroups of `S_{2R+1}` that have a
fixed point is `6 (48n)^{-1/4} (1 + O(n^{-1/4}))`, where `n = 2R+1`. -/
theorem fixedFraction_main_term :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∀ T : ℝ, 0 ≤ T →
      T ^ 4 = 48 * (2 * R + 1) →
      |(criticalCoefficient R : ℝ) / (criticalCoefficient R + criticalCoefficient (R - 1) / 6) *
          T / 6 - 1| ≤ D / T := by
  obtain ⟨Cs, hCs, Ns, hNs, hs⟩ := criticalCoefficient_shifted_ratio_absolute_error
  set D0 : ℝ := 128 + 2 * Cs with hD0
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * D0 + 1) ^ 4)
  refine ⟨2 * (6 + D0), by linarith, max Ns M + 1, fun R hR T hT0 hT ↦ ?_⟩
  have hR0 : 0 < R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hMR : (M : ℝ) ≤ R := by exact_mod_cast (show M ≤ R by omega)
  have hTbig : 2 * D0 + 1 ≤ T := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hT0
    rw [hT]
    linarith
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  obtain ⟨hle, hdiff⟩ := saddleRadius_quarticRoot R hR0 hT1 hT
  have hρ := saddleRadius_pos R hR0
  have hρR : saddleRadius R ≤ 2 * R := by
    have hmean := saddleMean_saddleRadius R hR0
    unfold saddleMean at hmean
    nlinarith [sq_nonneg (saddleRadius R), pow_nonneg hρ.le 4]
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hc1 : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  set u : ℝ := (criticalCoefficient (R - 1) : ℝ) / criticalCoefficient R with hu
  have hu0 : 0 < u := div_pos hc1 hc
  have hur : |u - saddleRadius R| ≤ 2 * Cs := by
    have h := hs R (by omega)
    refine h.trans ?_
    rw [div_le_iff₀ hRr]
    nlinarith
  have hTu : |T - u| ≤ D0 := by
    have := abs_le.mp hur
    rw [abs_le]
    constructor <;> linarith
  have h6u : T ≤ 2 * (6 + u) := by
    have := abs_le.mp hTu
    linarith
  have habs : |T - 6 - u| ≤ 6 + D0 := by
    have := abs_le.mp hTu
    rw [abs_le]
    constructor <;> linarith
  have hcne : (criticalCoefficient R : ℝ) ≠ 0 := hc.ne'
  have hSne : (criticalCoefficient R : ℝ) + criticalCoefficient (R - 1) / 6 ≠ 0 :=
    (add_pos hc (div_pos hc1 (by norm_num))).ne'
  have h6ne : 6 + u ≠ 0 := by linarith
  have hexpr : (criticalCoefficient R : ℝ) /
      (criticalCoefficient R + criticalCoefficient (R - 1) / 6) * T / 6 - 1 =
        (T - 6 - u) / (6 + u) := by
    rw [eq_div_iff h6ne, hu]
    field_simp
    ring
  rw [hexpr, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 6 + u), div_le_div_iff₀
    (by linarith) hTpos]
  have hD0pos : 0 ≤ 6 + D0 := by linarith
  nlinarith [mul_le_mul habs h6u hT0 hD0pos]

private theorem two_rpow_neg_le_pow {c x : ℝ} (hc : 0 ≤ c) (R : ℕ) (hx : (R : ℝ) ≤ x) :
    (2 : ℝ) ^ (-c * x) ≤ ((2 : ℝ) ^ (-c)) ^ R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [mul_le_mul_of_nonneg_left hx hc])

private theorem eventually_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, K * ((R : ℝ) * r ^ R) ≤ ε := by
  have h := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

/-- A ratio squeezed between two counts that are both close to the same fraction of a
benchmark. -/
private theorem ratio_sandwich {nil A B cr s L q δ : ℝ} (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hL : 0 < L) (hB0 : 0 ≤ B)
    (hA : A ≤ nil) (hnil : nil ≤ A + B) (hB : B ≤ δ * s) (hs : s = cr + B)
    (hcr : |cr / L - 1| ≤ δ) (hAq : |A / L - q| ≤ δ) :
    |nil / s - q| ≤ 4 * δ := by
  have hcr' := abs_le.mp hcr
  have hAq' := abs_le.mp hAq
  have hcr_lo : (1 - δ) * L ≤ cr := (le_div_iff₀ hL).mp (by linarith)
  have hcr_hi : cr ≤ (1 + δ) * L := (div_le_iff₀ hL).mp (by linarith)
  have hA_lo : (q - δ) * L ≤ A := (le_div_iff₀ hL).mp (by linarith)
  have hA_hi : A ≤ (q + δ) * L := (div_le_iff₀ hL).mp (by linarith)
  have hδL : δ * L ≤ 1 / 4 * L := mul_le_mul_of_nonneg_right hδ4 hL.le
  have hspos : 0 < s := by nlinarith
  have hLs : (1 - δ) * L ≤ s := by linarith
  have hL43 : L ≤ 4 / 3 * s := by nlinarith
  have hδs : 0 ≤ δ * s := mul_nonneg hδ hspos.le
  have hup : nil - q * s ≤ 4 * δ * s := by
    have h1 : q * (L - s) ≤ q * (δ * L) := mul_le_mul_of_nonneg_left (by linarith) hq0
    have h2 : q * (δ * L) ≤ 1 * (δ * L) :=
      mul_le_mul_of_nonneg_right hq1 (mul_nonneg hδ hL.le)
    have h3 : δ * L ≤ δ * (4 / 3 * s) := mul_le_mul_of_nonneg_left hL43 hδ
    nlinarith
  have hlo : q * s - nil ≤ 4 * δ * s := by
    have h1 : q * (s - L) ≤ q * (δ * L + δ * s) := mul_le_mul_of_nonneg_left (by nlinarith) hq0
    have h2 : q * (δ * L + δ * s) ≤ 1 * (δ * L + δ * s) :=
      mul_le_mul_of_nonneg_right hq1 (add_nonneg (mul_nonneg hδ hL.le) hδs)
    have h3 : δ * L ≤ δ * (4 / 3 * s) := mul_le_mul_of_nonneg_left hL43 hδ
    nlinarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hspos]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hspos]
    nlinarith

private abbrev nilpotentCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H}

private abbrev criticalCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H}

private abbrev noncriticalCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H}

/-- If T1 holds, then for odd `n` a subgroup of `S_n` is nilpotent with probability
`6 (48n)^{-1/4} (1 + O(n^{-1/4}))`. -/
theorem nilpotent_probability_odd_of_T1 (hT1 : T1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) /
          subgroupCount n / (6 * (48 * (n : ℝ)) ^ (-(1 / 4 : ℝ))) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨c1, K1, hc1, hK1, N1, h1⟩ := noncriticalSubgroupCount_le_of_T1 hT1
  obtain ⟨c3, K3, hc3, hK3, N3, h3⟩ := criticalSubgroupCount_relative_error
  obtain ⟨K5, hK5, N5, -, h5⟩ := evenCriticalSubgroups_relative_error
  obtain ⟨D, hD, N6, h6⟩ := fixedFraction_main_term
  have hr (c : ℝ) (hc : 0 < c) : 0 ≤ (2 : ℝ) ^ (-c) ∧ (2 : ℝ) ^ (-c) < 1 :=
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
  have hr1 := hr c1 hc1
  have hr3 := hr c3 hc3
  have hr5 := hr (1 / 32) (by norm_num)
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp
    (eventually_mul_pow_le hr1.1 hr1.2 K1 (1 / 600) (by norm_num))
  obtain ⟨M3, hM3⟩ := eventually_atTop.mp
    (eventually_mul_pow_le hr3.1 hr3.2 K3 (1 / 600) (by norm_num))
  obtain ⟨M5, hM5⟩ := eventually_atTop.mp
    (eventually_mul_pow_le hr5.1 hr5.2 K5 (1 / 600) (by norm_num))
  refine ⟨1 + D, by linarith,
    2 * (max (max (max N1 N3) (max N5 N6)) (max (max M1 M3) M5) + 1) + 1, ?_⟩
  intro n hn hodd
  obtain ⟨R, rfl⟩ := hodd
  have hR : 0 < R := by omega
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRn : (R : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by push_cast; linarith
  -- the three relative errors, as geometric terms in `R`
  set δ : ℝ := K1 * ((2 : ℝ) ^ (-c1)) ^ R + K3 * ((2 : ℝ) ^ (-c3)) ^ R +
    K5 * ((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ R with hδdef
  have hg1 : 0 ≤ K1 * ((2 : ℝ) ^ (-c1)) ^ R := mul_nonneg hK1.le (pow_nonneg hr1.1 R)
  have hg3 : 0 ≤ K3 * ((2 : ℝ) ^ (-c3)) ^ R := mul_nonneg hK3.le (pow_nonneg hr3.1 R)
  have hg5 : 0 ≤ K5 * ((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ R :=
    mul_nonneg hK5.le (pow_nonneg hr5.1 R)
  have hδ0 : 0 ≤ δ := by linarith
  have hRδ : (R : ℝ) * δ ≤ 1 / 200 := by
    have e1 := hM1 R (by omega)
    have e3 := hM3 R (by omega)
    have e5 := hM5 R (by omega)
    have : (R : ℝ) * δ = K1 * ((R : ℝ) * ((2 : ℝ) ^ (-c1)) ^ R) +
        K3 * ((R : ℝ) * ((2 : ℝ) ^ (-c3)) ^ R) +
        K5 * ((R : ℝ) * ((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ R) := by rw [hδdef]; ring
    rw [this]
    linarith
  have hδ4 : δ ≤ 1 / 4 := by linarith [mul_nonneg (sub_nonneg.mpr hR1) hδ0]
  -- the counts
  have hL := exactBenchmark_pos (2 * R + 1)
  have hB0 : (0 : ℝ) ≤ noncriticalCount (2 * R + 1) := Nat.cast_nonneg _
  have hAnil : (Nat.card (OddFixedSector R) : ℝ) ≤ nilpotentCount (2 * R + 1) := by
    exact_mod_cast card_oddFixedSector_le R
  have hnilAB : (nilpotentCount (2 * R + 1) : ℝ) ≤
      Nat.card (OddFixedSector R) + noncriticalCount (2 * R + 1) := by
    have h : (nilpotentCount (2 * R + 1) : ℝ) ≤
        noncriticalCount (2 * R + 1) + Nat.card (OddFixedSector R) := by
      exact_mod_cast card_isNilpotent_le R
    linarith
  have hs : (subgroupCount (2 * R + 1) : ℝ) =
      criticalCount (2 * R + 1) + noncriticalCount (2 * R + 1) := by
    have h := natCard_eq_add_compl (IsCriticalSubgroup (2 * R + 1))
    unfold subgroupCount
    exact_mod_cast h
  have hB : (noncriticalCount (2 * R + 1) : ℝ) ≤ δ * subgroupCount (2 * R + 1) := by
    have h := h1 (2 * R + 1) (by omega)
    have hp := two_rpow_neg_le_pow hc1.le R hRn
    have hs0 : (0 : ℝ) ≤ subgroupCount (2 * R + 1) := Nat.cast_nonneg _
    calc (noncriticalCount (2 * R + 1) : ℝ)
        ≤ K1 * (2 : ℝ) ^ (-c1 * ((2 * R + 1 : ℕ) : ℝ)) * subgroupCount (2 * R + 1) := h
      _ ≤ K1 * ((2 : ℝ) ^ (-c1)) ^ R * subgroupCount (2 * R + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK1.le) hs0
      _ ≤ δ * subgroupCount (2 * R + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hs0
  have hcr : |(criticalCount (2 * R + 1) : ℝ) / exactBenchmark (2 * R + 1) - 1| ≤ δ := by
    have h := h3 (2 * R + 1) (by omega)
    have hp := two_rpow_neg_le_pow hc3.le R hRn
    calc _ ≤ K3 * (2 : ℝ) ^ (-c3 * ((2 * R + 1 : ℕ) : ℝ)) := h
      _ ≤ K3 * ((2 : ℝ) ^ (-c3)) ^ R := mul_le_mul_of_nonneg_left hp hK3.le
      _ ≤ δ := by linarith
  set q : ℝ := (criticalCoefficient R : ℝ) /
    (criticalCoefficient R + criticalCoefficient (R - 1) / 6) with hqdef
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hc1' : (0 : ℝ) < criticalCoefficient (R - 1) := by
    exact_mod_cast criticalCoefficient_pos (R - 1)
  have hq0 : 0 ≤ q := div_nonneg hc.le (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hAq : |(Nat.card (OddFixedSector R) : ℝ) / exactBenchmark (2 * R + 1) - q| ≤ δ := by
    rw [oddFixedSector_ratio R hR, ← hqdef]
    have h := h5 R (by omega)
    have hp : (2 : ℝ) ^ (-(R : ℝ) / 32) ≤ ((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ R := by
      rw [show -(R : ℝ) / 32 = -(1 / 32 : ℝ) * R by ring]
      exact two_rpow_neg_le_pow (by norm_num) R le_rfl
    calc |(Nat.card (EvenCriticalSubgroups R) : ℝ) / exactBenchmark (2 * R) * q - q|
        = q * |(Nat.card (EvenCriticalSubgroups R) : ℝ) / exactBenchmark (2 * R) - 1| := by
          rw [show (Nat.card (EvenCriticalSubgroups R) : ℝ) / exactBenchmark (2 * R) * q - q =
            q * ((Nat.card (EvenCriticalSubgroups R) : ℝ) / exactBenchmark (2 * R) - 1) by ring,
            abs_mul, abs_of_nonneg hq0]
      _ ≤ 1 * (K5 * ((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ R) :=
          mul_le_mul hq1 (h.trans (mul_le_mul_of_nonneg_left hp hK5.le)) (abs_nonneg _)
            zero_le_one
      _ ≤ δ := by linarith
  have hsand := ratio_sandwich hδ0 hδ4 hq0 hq1 hL hB0 hAnil hnilAB hB hs hcr hAq
  -- the main term
  set T : ℝ := (48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) with hTdef
  have hn0 : (0 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hT0 : 0 < T := by rw [hTdef]; positivity
  have hT4 : T ^ 4 = 48 * (2 * (R : ℝ) + 1) := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    norm_num
  have hT1 : 1 ≤ T := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hT0.le
    rw [hT4]
    linarith
  have hT2 : T ^ 2 ≤ 144 * R := by
    have : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    linarith
  have hmain := h6 R (by omega) T hT0.le hT4
  rw [← hqdef] at hmain
  have hinv : (48 * ((2 * R + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) = T⁻¹ :=
    Real.rpow_neg (by positivity) _
  have hnT : T⁻¹ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [hinv]
  change |(nilpotentCount (2 * R + 1) : ℝ) / subgroupCount (2 * R + 1) / (6 * T⁻¹) - 1| ≤ _
  set x : ℝ := (nilpotentCount (2 * R + 1) : ℝ) / subgroupCount (2 * R + 1) with hxdef
  have hkey : x / (6 * T⁻¹) - 1 = (x - q) * T / 6 + (q * T / 6 - 1) := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have hδT : δ * T ≤ T⁻¹ := by
    rw [← one_div, le_div_iff₀ hT0]
    linarith [mul_le_mul_of_nonneg_left hT2 hδ0]
  have hTinv : 0 ≤ T⁻¹ := (inv_pos.mpr hT0).le
  have hfirst : |(x - q) * T / 6| ≤ 4 * δ * T / 6 := by
    rw [abs_div, abs_mul, abs_of_pos hT0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [mul_le_mul_of_nonneg_right hsand hT0.le]
  rw [div_eq_mul_inv] at hmain
  calc |x / (6 * T⁻¹) - 1| = |(x - q) * T / 6 + (q * T / 6 - 1)| := by rw [hkey]
    _ ≤ |(x - q) * T / 6| + |q * T / 6 - 1| := abs_add_le _ _
    _ ≤ 4 * δ * T / 6 + D * T⁻¹ := add_le_add hfirst hmain
    _ ≤ (1 + D) * T⁻¹ := by linarith
    _ ≤ (1 + D) * ((2 * R + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hnT (by linarith)

end SymmetricSubgroupAsymptotics

end
