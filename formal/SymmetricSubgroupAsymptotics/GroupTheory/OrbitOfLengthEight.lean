module

public import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupSectors
public import SymmetricSubgroupAsymptotics.Counting.PerturbedQuartic
public import SymmetricSubgroupAsymptotics.Counting.ShiftedCoefficientRatio
public import SymmetricSubgroupAsymptotics.Analysis.SaddleAssembly
public import SymmetricSubgroupAsymptotics.Analysis.Saddle

@[expose] public section

/-!
# Almost every subgroup has an orbit of length 8

A critical subgroup has an orbit of length 8 exactly when its orbit profile has a block with the
action of `2^{1+4}_+`. The profiles without such a block have total weight
`noEightProfileCoefficient r`, the coefficient of `x^r` in a series bounded by
`exp(x/2 + x^2/6)`. Evaluated at the saddle point, this is smaller than the coefficient
`criticalCoefficient r` of `exp(x/2 + x^2/6 + x^4/384)` by an exponentially small factor
(`noEightProfileCoefficient_ratio_le`). Hence only an `O(2^{-cn})` fraction of the critical
subgroups have no orbit of length 8 (`card_critical_no_orbit_eight_le`), and by T1 the same holds
for all subgroups of `S_n` (`card_no_orbit_eight_le_of_T1`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

/-- The total weight of the profiles of rank `r` with no block of `2^{1+4}_+`. -/
def noEightProfileCoefficient (r : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles r, if p.e8 = 0 then (p.weight : ℝ) else 0

private def noEightTerm (x : ℝ) (p : CriticalProfile) : ℝ :=
  ((x / 2) ^ p.c2 / (p.c2.factorial : ℝ)) * ((x ^ 2 / 24) ^ p.v4 / (p.v4.factorial : ℝ)) *
    ((x ^ 2 / 8) ^ p.d8 / (p.d8.factorial : ℝ)) * ((0 : ℝ) ^ p.e8 / (p.e8.factorial : ℝ))

private theorem noEightTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (p : CriticalProfile) :
    0 ≤ noEightTerm x p := by
  unfold noEightTerm
  have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ p.e8 := pow_nonneg le_rfl _
  positivity

private theorem noEightTerm_eq (x : ℝ) (p : CriticalProfile) :
    (if p.e8 = 0 then (p.weight : ℝ) else 0) * x ^ p.rank = noEightTerm x p := by
  unfold noEightTerm
  by_cases h : p.e8 = 0
  · rw [if_pos h]
    unfold CriticalProfile.weight CriticalProfile.rank
    simp only [h, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_zero, add_zero,
      div_one]
    push_cast
    simp only [pow_add, pow_mul, div_pow]
    field_simp
  · rw [if_neg h, zero_mul, zero_pow h, zero_div, mul_zero]

private abbrev BoxIndex := (ℕ × ℕ) × (ℕ × ℕ)

private def box (r : ℕ) : Finset BoxIndex :=
  ((Finset.range (r + 1)).product (Finset.range (r + 1))).product
    ((Finset.range (r + 1)).product (Finset.range (r + 1)))

private def boxValue (p : BoxIndex) : CriticalProfile :=
  ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩

private theorem boxValue_injective : Function.Injective boxValue := by
  rintro ⟨⟨a, v⟩, b, d⟩ ⟨⟨a', v'⟩, b', d'⟩ h
  have ha := congrArg CriticalProfile.c2 h
  have hv := congrArg CriticalProfile.v4 h
  have hb := congrArg CriticalProfile.d8 h
  have hd := congrArg CriticalProfile.e8 h
  simpa [boxValue, Prod.ext_iff] using And.intro (And.intro ha hv) (And.intro hb hd)

private theorem criticalProfiles_subset_box (r : ℕ) :
    criticalProfiles r ⊆ (box r).image boxValue := by
  intro p hp
  have hr := (mem_criticalProfiles r p).mp hp
  refine Finset.mem_image.mpr ⟨((p.c2, p.v4), (p.d8, p.e8)), ?_, rfl⟩
  simp only [box, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
  unfold CriticalProfile.rank at hr
  omega

/-- The profiles without a block of `2^{1+4}_+` have the majorant `exp(x/2 + x^2/6)`. -/
theorem noEightProfileCoefficient_mul_pow_le_exp (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    noEightProfileCoefficient r * x ^ r ≤ Real.exp (x / 2 + x ^ 2 / 6) := by
  have he : noEightProfileCoefficient r * x ^ r =
      ∑ p ∈ criticalProfiles r, noEightTerm x p := by
    unfold noEightProfileCoefficient
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← (mem_criticalProfiles r p).mp hp]
    exact noEightTerm_eq x p
  rw [he]
  calc
    _ ≤ ∑ p ∈ (box r).image boxValue, noEightTerm x p :=
      Finset.sum_le_sum_of_subset_of_nonneg (criticalProfiles_subset_box r)
        (fun p _ _ ↦ noEightTerm_nonneg hx p)
    _ = (∑ a ∈ Finset.range (r + 1), (x / 2) ^ a / (a.factorial : ℝ)) *
        (∑ v ∈ Finset.range (r + 1), (x ^ 2 / 24) ^ v / (v.factorial : ℝ)) *
        (∑ b ∈ Finset.range (r + 1), (x ^ 2 / 8) ^ b / (b.factorial : ℝ)) *
        (∑ d ∈ Finset.range (r + 1), (0 : ℝ) ^ d / (d.factorial : ℝ)) := by
      rw [Finset.sum_image boxValue_injective.injOn]
      simp only [box, Finset.product_eq_sprod, Finset.sum_product, boxValue, noEightTerm]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Real.exp (x / 2) * Real.exp (x ^ 2 / 24) * Real.exp (x ^ 2 / 8) * Real.exp 0 := by
      gcongr
      · exact Real.sum_le_exp_of_nonneg (by positivity) _
      · exact Real.sum_le_exp_of_nonneg (by positivity) _
      · exact Real.sum_le_exp_of_nonneg (by positivity) _
      · exact Real.sum_le_exp_of_nonneg le_rfl _
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

private theorem saddle_lower :
    ∃ N : ℕ, 69 ≤ N ∧ ∀ r : ℕ, N ≤ r →
      Real.exp (criticalPolynomial (saddleRadius r)) ≤
        2 * (criticalCoefficient r : ℝ) * saddleRadius r ^ r *
          Real.sqrt (2 * Real.pi * saddleVariance (saddleRadius r)) := by
  obtain ⟨C, hC, N, hN, h⟩ := normalizedSaddleIntegral_rank_error
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C)
  refine ⟨max 69 (max N M), le_max_left _ _, ?_⟩
  intro r hr
  have hr0 : 0 < r := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrN : N ≤ r := by omega
  have hrM : M ≤ r := by omega
  have hMr : (M : ℝ) ≤ r := by exact_mod_cast hrM
  have hhalf : C / (r : ℝ) ≤ 1 / 2 := (div_le_iff₀ hr').mpr (by linarith)
  have hI := h r hrN 0 (by norm_num) (by norm_num)
  have hl : (1 / 2 : ℝ) ≤ normalizedSaddleIntegral (saddleRadius r) 0 := by
    have := (abs_le.mp hI).1
    linarith
  rw [criticalCoefficient_normalizedSaddleIntegral_zero r hr0] at hl
  have hm := (le_div_iff₀ (Real.exp_pos _)).mp hl
  nlinarith

private theorem sqrt_mul_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x * Real.exp (-x / 16) ≤ 32 * Real.exp (-x / 32) := by
  have hs : Real.sqrt x ≤ x + 1 := by
    have hsq := Real.sq_sqrt hx
    have hnon := Real.sqrt_nonneg x
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  have he := Real.add_one_le_exp (x / 32)
  have h32 : Real.sqrt x ≤ 32 * Real.exp (x / 32) := by linarith
  calc
    _ ≤ (32 * Real.exp (x / 32)) * Real.exp (-x / 16) :=
      mul_le_mul_of_nonneg_right h32 (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem exp_negative_le_two_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x / 32) ≤ (2 : ℝ) ^ (-x / 32) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hl : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) hx]

/-- The profiles without a block of `2^{1+4}_+` carry an exponentially small part of the
total weight. -/
theorem noEightProfileCoefficient_ratio_le :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      noEightProfileCoefficient r / (criticalCoefficient r : ℝ) ≤
        (256 * Real.pi) * (2 : ℝ) ^ (-(r : ℝ) / 32) := by
  obtain ⟨N, hN, hn⟩ := saddle_lower
  refine ⟨N, fun r hr ↦ ?_⟩
  have hr69 : 69 ≤ r := hN.trans hr
  have hr0 : 0 < r := by omega
  have hρ := saddleRadius_pos r hr0
  have hc : (0 : ℝ) < criticalCoefficient r := by exact_mod_cast criticalCoefficient_pos r
  have hpower : (0 : ℝ) < saddleRadius r ^ r := pow_pos hρ r
  have hpoly : saddleRadius r / 2 + saddleRadius r ^ 2 / 6 ≤
      criticalPolynomial (saddleRadius r) - (r : ℝ) / 16 := by
    have hquartic := saddleRadius_quartic_mass_lower r hr69
    unfold criticalPolynomial
    nlinarith
  have hnum : noEightProfileCoefficient r * saddleRadius r ^ r ≤
      (2 * (criticalCoefficient r : ℝ) * saddleRadius r ^ r *
        Real.sqrt (2 * Real.pi * saddleVariance (saddleRadius r))) *
          Real.exp (-(r : ℝ) / 16) := by
    calc
      _ ≤ Real.exp (saddleRadius r / 2 + saddleRadius r ^ 2 / 6) :=
        noEightProfileCoefficient_mul_pow_le_exp r hρ.le
      _ ≤ Real.exp (criticalPolynomial (saddleRadius r) - (r : ℝ) / 16) :=
        Real.exp_le_exp.mpr hpoly
      _ = Real.exp (criticalPolynomial (saddleRadius r)) * Real.exp (-(r : ℝ) / 16) := by
        simp only [sub_eq_add_neg, Real.exp_add, neg_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hn r hr) (Real.exp_pos _).le
  have hs : Real.sqrt (2 * Real.pi * saddleVariance (saddleRadius r)) ≤
      4 * Real.pi * Real.sqrt (r : ℝ) := by
    have hb := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp (saddle_normalizer_bound r hr0)
    nlinarith
  have hratio : noEightProfileCoefficient r / (criticalCoefficient r : ℝ) ≤
      8 * Real.pi * Real.sqrt (r : ℝ) * Real.exp (-(r : ℝ) / 16) := by
    apply (div_le_iff₀ hc).mpr
    refine le_of_mul_le_mul_right ?_ hpower
    calc
      _ ≤ (2 * (criticalCoefficient r : ℝ) * saddleRadius r ^ r *
          Real.sqrt (2 * Real.pi * saddleVariance (saddleRadius r))) *
            Real.exp (-(r : ℝ) / 16) := hnum
      _ ≤ (2 * (criticalCoefficient r : ℝ) * saddleRadius r ^ r *
          (4 * Real.pi * Real.sqrt (r : ℝ))) * Real.exp (-(r : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (mul_pos (mul_pos two_pos hc) hpower).le)
          (Real.exp_pos _).le
      _ = _ := by ring
  calc
    _ ≤ 8 * Real.pi * Real.sqrt (r : ℝ) * Real.exp (-(r : ℝ) / 16) := hratio
    _ = (8 * Real.pi) * (Real.sqrt (r : ℝ) * Real.exp (-(r : ℝ) / 16)) := by ring
    _ ≤ (8 * Real.pi) * (32 * Real.exp (-(r : ℝ) / 32)) :=
      mul_le_mul_of_nonneg_left (sqrt_mul_exp_bound (by positivity)) (by positivity)
    _ ≤ (8 * Real.pi) * (32 * (2 : ℝ) ^ (-(r : ℝ) / 32)) := by
      gcongr
      exact exp_negative_le_two_rpow (by positivity)
    _ = _ := by ring

private theorem sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    ∑ s : {a // P a}, f s.1 = ∑ a, if P a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun a ↦ by simp) f).symm

/-- The sum of the profile weights over the profiles without a block of `2^{1+4}_+`. -/
private theorem sum_noEight_eq (r : ℕ) :
    (∑ s : {p : criticalProfiles r // p.1.e8 = 0}, (s.1.1.weight : ℝ)) =
      noEightProfileCoefficient r := by
  refine (sum_subtype_eq_sum_ite (fun p : criticalProfiles r ↦ p.1.e8 = 0)
    (fun p ↦ (p.1.weight : ℝ))).trans ?_
  unfold noEightProfileCoefficient
  exact Finset.sum_coe_sort (criticalProfiles r)
    (fun p ↦ if p.e8 = 0 then (p.weight : ℝ) else 0)

/-- A subgroup with a full orbit profile that has a block of `2^{1+4}_+` has an orbit of
length 8. -/
private theorem exists_orbit_eight_even {R : ℕ} {p : CriticalProfile} (hp : p.e8 ≠ 0)
    (e : OrbitProfilePoints criticalActionPoints p.multiplicity ≃ Fin (2 * R))
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity))}
    (hK : OrbitProfileFull criticalActionSubgroup 1 K) :
    ∃ x : Fin (2 * R), (MulAction.orbit (relabelSubgroup e K) x).ncard = 8 := by
  have hfull := ((orbitProfileFullOn_iff criticalActionSubgroup 1 K).mpr hK).relabel e
  have hj : 0 < p.multiplicity .e8 := Nat.pos_of_ne_zero hp
  obtain ⟨x0⟩ : Nonempty (criticalActionPoints .e8) := inferInstance
  refine ⟨_, (hfull.orbit_ncard_eq criticalAction_transitive .e8 ⟨0, hj⟩ x0).trans ?_⟩
  rw [Nat.card_eq_fintype_card, criticalAction_point_card]
  rfl

private theorem exists_orbit_eight_odd {R : ℕ} {b : Bool} {p : CriticalProfile} (hp : p.e8 ≠ 0)
    (e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity b p) ≃
      Fin (2 * R + 1))
    {K : Subgroup (Equiv.Perm (OrbitProfilePoints oddCriticalActionPoints
      (oddCriticalMultiplicity b p)))}
    (hK : OrbitProfileFull oddCriticalActionSubgroup 1 K) :
    ∃ x : Fin (2 * R + 1), (MulAction.orbit (relabelSubgroup e K) x).ncard = 8 := by
  have hfull := ((orbitProfileFullOn_iff oddCriticalActionSubgroup 1 K).mpr hK).relabel e
  have hj : 0 < oddCriticalMultiplicity b p (.binary .e8) := Nat.pos_of_ne_zero hp
  obtain ⟨x0⟩ : Nonempty (criticalActionPoints .e8) := inferInstance
  refine ⟨_,
    (hfull.orbit_ncard_eq oddCriticalAction_transitive (.binary .e8) ⟨0, hj⟩ x0).trans ?_⟩
  change Nat.card (criticalActionPoints .e8) = 8
  rw [Nat.card_eq_fintype_card, criticalAction_point_card]
  rfl

/-- The critical subgroups of `S_{2R}` with no orbit of length 8. -/
private theorem card_even_no_orbit_eight_le (R : ℕ) :
    (Nat.card {H // IsCriticalSubgroup (2 * R) H ∧
        ¬ ∃ x : Fin (2 * R), (MulAction.orbit H x).ncard = 8} : ℝ) ≤
      ((2 * R).factorial : ℝ) *
        ∑ s : {p : criticalProfiles R // p.1.e8 = 0},
          (s.1.1.weight : ℝ) * Nat.card (CriticalModelSubgroups s.1.1) := by
  have h1 := card_isCriticalSubgroup_even_le R
    (fun H ↦ ¬ ∃ x : Fin (2 * R), (MulAction.orbit H x).ncard = 8)
  have h2 := AssembledOrbitProfilesOn.card_subtype_le
    (m := fun p : (criticalProfiles R) ↦ p.1.multiplicity)
    (P := fun p ↦ OrbitProfileFull (m := p.1.multiplicity) criticalActionSubgroup 1)
    (Subtype.val : {p : criticalProfiles R // p.1.e8 = 0} → criticalProfiles R)
    (fun H ↦ ¬ ∃ x : Fin (2 * R), (MulAction.orbit H x).ncard = 8)
    (fun t e K hK hQ ↦ ⟨⟨t, by
      by_contra h
      exact hQ (exists_orbit_eight_even h e hK)⟩, rfl⟩)
  have h3 := evenCriticalSector_card R
    (Subtype.val : {p : criticalProfiles R // p.1.e8 = 0} → criticalProfiles R)
    Subtype.val_injective
  have h3' : (Nat.card (EvenCriticalSector R
      (Subtype.val : {p : criticalProfiles R // p.1.e8 = 0} → criticalProfiles R)) : ℝ) =
      ((2 * R).factorial : ℝ) * ∑ s : {p : criticalProfiles R // p.1.e8 = 0},
        (s.1.1.weight : ℝ) * Nat.card (CriticalModelSubgroups s.1.1) := by
    exact_mod_cast h3
  rw [← h3']
  exact_mod_cast h1.trans h2

/-- The critical subgroups of `S_{2R+1}` with no orbit of length 8. -/
private theorem card_odd_no_orbit_eight_le (R : ℕ) :
    (Nat.card {H // IsCriticalSubgroup (2 * R + 1) H ∧
        ¬ ∃ x : Fin (2 * R + 1), (MulAction.orbit H x).ncard = 8} : ℝ) ≤
      ((2 * R + 1).factorial : ℝ) *
        ∑ s : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0},
          ((oddCriticalIndexPair R s.1).2.weight /
              (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) *
            (Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R s.1).1
              (oddCriticalIndexPair R s.1).2) : ℝ) := by
  have h1 := card_isCriticalSubgroup_odd_le R
    (fun H ↦ ¬ ∃ x : Fin (2 * R + 1), (MulAction.orbit H x).ncard = 8)
  have h2 := AssembledOrbitProfilesOn.card_subtype_le
    (m := oddCriticalIndexMultiplicity R)
    (P := fun t ↦ OrbitProfileFull (m := oddCriticalIndexMultiplicity R t)
      oddCriticalActionSubgroup 1)
    (Subtype.val : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0} →
      OddCriticalProfileIndex R)
    (fun H ↦ ¬ ∃ x : Fin (2 * R + 1), (MulAction.orbit H x).ncard = 8)
    (fun t e K hK hQ ↦ ⟨⟨t, by
      by_contra h
      exact hQ (exists_orbit_eight_odd (b := (oddCriticalIndexPair R t).1) h e hK)⟩, rfl⟩)
  have h3 := oddCriticalSector_card R
    (Subtype.val : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0} →
      OddCriticalProfileIndex R)
    Subtype.val_injective
  have h3' : (Nat.card (OddCriticalSector R
      (Subtype.val : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0} →
        OddCriticalProfileIndex R)) : ℝ) =
      ((2 * R + 1).factorial : ℝ) *
        ∑ s : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0},
          ((oddCriticalIndexPair R s.1).2.weight /
              (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) *
            (Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R s.1).1
              (oddCriticalIndexPair R s.1).2) : ℝ) := by
    exact_mod_cast h3
  rw [← h3']
  exact_mod_cast h1.trans h2

/-- The odd sum of weights without a block of `2^{1+4}_+`, split into its two sectors. -/
private theorem sum_odd_noEight_eq (R : ℕ) (hR : 0 < R) :
    (∑ s : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0},
        (((oddCriticalIndexPair R s.1).2.weight /
          (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) : ℝ)) =
      noEightProfileCoefficient R + noEightProfileCoefficient (R - 1) / 6 := by
  refine (sum_subtype_eq_sum_ite
    (fun t : OddCriticalProfileIndex R ↦ (oddCriticalIndexPair R t).2.e8 = 0)
    (fun t ↦ (((oddCriticalIndexPair R t).2.weight /
      (if (oddCriticalIndexPair R t).1 then 6 else 1) : ℚ) : ℝ))).trans ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · unfold noEightProfileCoefficient
    rw [← Finset.sum_coe_sort (criticalProfiles R)]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    by_cases h : p.1.e8 = 0 <;> simp [h, oddCriticalIndexPair]
  · unfold noEightProfileCoefficient
    rw [← Finset.sum_coe_sort (criticalProfiles (R - 1)), Finset.sum_div]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ ↦ hR)) _ _ (fun p ↦ ?_)
    by_cases h : p.1.1.e8 = 0 <;> simp [h, oddCriticalIndexPair]

/-- Only an exponentially small fraction of the critical subgroups have no orbit of length 8. -/
theorem card_critical_no_orbit_eight_le :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H ∧
          ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8} : ℝ) ≤
        K * (2 : ℝ) ^ (-(n : ℝ) / 96) * exactBenchmark n := by
  obtain ⟨A, hA, NA, hNA⟩ := criticalModelSubgroups_le
  obtain ⟨NE, hNE⟩ := noEightProfileCoefficient_ratio_le
  refine ⟨2 * (512 * Real.pi) * A, mul_pos (by positivity) hA, 2 * (max NA NE + 2) + 2,
    fun n hn ↦ ?_⟩
  obtain ⟨R, hRn | hRn⟩ := Nat.even_or_odd' n
  · subst hRn
    have hR : max NA NE + 2 ≤ R := by omega
    have hRA : NA ≤ R := by omega
    have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
    have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
    have hmodel (s : {p : criticalProfiles R // p.1.e8 = 0}) :
        (s.1.1.weight : ℝ) * Nat.card (CriticalModelSubgroups s.1.1) ≤
          (s.1.1.weight : ℝ) * (A * binarySubspaceCount R) := by
      have hrank : s.1.1.rank = R := (mem_criticalProfiles R s.1.1).mp s.1.2
      have h := hNA s.1.1 (by omega)
      rw [hrank] at h
      exact mul_le_mul_of_nonneg_left h (by exact_mod_cast s.1.1.weight_pos.le)
    have hsum : (∑ s : {p : criticalProfiles R // p.1.e8 = 0},
        (s.1.1.weight : ℝ) * Nat.card (CriticalModelSubgroups s.1.1)) ≤
        A * binarySubspaceCount R * noEightProfileCoefficient R := by
      calc
        _ ≤ ∑ s : {p : criticalProfiles R // p.1.e8 = 0},
            (s.1.1.weight : ℝ) * (A * binarySubspaceCount R) :=
          Finset.sum_le_sum fun s _ ↦ hmodel s
        _ = _ := by rw [← Finset.sum_mul, sum_noEight_eq]; ring
    have hratio := hNE R (by omega)
    have hcoef : noEightProfileCoefficient R ≤
        (256 * Real.pi) * (2 : ℝ) ^ (-(R : ℝ) / 32) * criticalCoefficient R :=
      (div_le_iff₀ hc).mp hratio
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hexp : (2 : ℝ) ^ (-(R : ℝ) / 32) ≤ (2 : ℝ) ^ (-((2 * R : ℕ) : ℝ) / 96) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    set E := (2 : ℝ) ^ (-((2 * R : ℕ) : ℝ) / 96) with hE
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hcoef' : noEightProfileCoefficient R ≤ (256 * Real.pi) * E * criticalCoefficient R :=
      hcoef.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) hc.le)
    have hX : 0 ≤ ((2 * R).factorial : ℝ) * A * binarySubspaceCount R * E *
        criticalCoefficient R :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA.le) hG.le) hE0) hc.le
    rw [exactBenchmark_two_mul]
    calc
      _ ≤ ((2 * R).factorial : ℝ) * (A * binarySubspaceCount R * noEightProfileCoefficient R) :=
        (card_even_no_orbit_eight_le R).trans
          (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ ((2 * R).factorial : ℝ) * (A * binarySubspaceCount R *
          ((256 * Real.pi) * E * criticalCoefficient R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcoef' (mul_nonneg hA.le hG.le)) (by positivity)
      _ = (256 * Real.pi) * (((2 * R).factorial : ℝ) * A * binarySubspaceCount R * E *
          criticalCoefficient R) := by ring
      _ ≤ (2 * (512 * Real.pi)) * (((2 * R).factorial : ℝ) * A * binarySubspaceCount R * E *
          criticalCoefficient R) :=
        mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) hX
      _ = _ := by ring
  · subst hRn
    have hR : max NA NE + 2 ≤ R := by omega
    have hR0 : 0 < R := by omega
    have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
    have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
    have hc1 : (0 : ℝ) < criticalCoefficient (R - 1) := by
      exact_mod_cast criticalCoefficient_pos (R - 1)
    have hmodel (s : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0}) :
        (((oddCriticalIndexPair R s.1).2.weight /
            (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) : ℝ) *
          (Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R s.1).1
            (oddCriticalIndexPair R s.1).2) : ℝ) ≤
        (((oddCriticalIndexPair R s.1).2.weight /
            (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) : ℝ) *
          (A * binarySubspaceCount R) := by
      have hw : (0 : ℝ) ≤ (((oddCriticalIndexPair R s.1).2.weight /
          (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) : ℝ) := by
        have hw0 : (0 : ℚ) ≤ (oddCriticalIndexPair R s.1).2.weight /
            (if (oddCriticalIndexPair R s.1).1 then 6 else 1) :=
          div_nonneg (oddCriticalIndexPair R s.1).2.weight_pos.le (by split <;> norm_num)
        exact_mod_cast hw0
      apply mul_le_mul_of_nonneg_left _ hw
      rcases s with ⟨t | t, -⟩
      · simp only [oddCriticalIndexPair]
        rw [oddSingletonModel_card]
        have hrank : t.1.rank = R := (mem_criticalProfiles R t.1).mp t.2
        have h := hNA t.1 (by omega)
        rwa [hrank] at h
      · simp only [oddCriticalIndexPair]
        rw [oddS3Model_card]
        have hrank : t.1.1.addC2.rank = R := by
          rw [CriticalProfile.addC2_rank, (mem_criticalProfiles _ t.1.1).mp t.1.2]
          omega
        have h := hNA t.1.1.addC2 (by omega)
        rwa [hrank] at h
    have hsum : (∑ s : {t : OddCriticalProfileIndex R // (oddCriticalIndexPair R t).2.e8 = 0},
        (((oddCriticalIndexPair R s.1).2.weight /
            (if (oddCriticalIndexPair R s.1).1 then 6 else 1) : ℚ) : ℝ) *
          (Nat.card (OddCriticalModelSubgroups (oddCriticalIndexPair R s.1).1
            (oddCriticalIndexPair R s.1).2) : ℝ)) ≤
        A * binarySubspaceCount R *
          (noEightProfileCoefficient R + noEightProfileCoefficient (R - 1) / 6) := by
      calc
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦ hmodel s
        _ = _ := by rw [← Finset.sum_mul, sum_odd_noEight_eq R hR0]; ring
    have hcoef0 : noEightProfileCoefficient R ≤
        (256 * Real.pi) * (2 : ℝ) ^ (-(R : ℝ) / 32) * criticalCoefficient R :=
      (div_le_iff₀ hc).mp (hNE R (by omega))
    have hcoef1 : noEightProfileCoefficient (R - 1) ≤
        (256 * Real.pi) * (2 : ℝ) ^ (-((R - 1 : ℕ) : ℝ) / 32) * criticalCoefficient (R - 1) :=
      (div_le_iff₀ hc1).mp (hNE (R - 1) (by omega))
    have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hexp1 :
        (2 : ℝ) ^ (-((R - 1 : ℕ) : ℝ) / 32) ≤ 2 * (2 : ℝ) ^ (-(R : ℝ) / 32) := by
      calc
        _ ≤ (2 : ℝ) ^ (1 + (-(R : ℝ) / 32)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hcast]; linarith)
        _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
    have hexp : (2 : ℝ) ^ (-(R : ℝ) / 32) ≤ (2 : ℝ) ^ (-((2 * R + 1 : ℕ) : ℝ) / 96) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hE : 0 ≤ (2 : ℝ) ^ (-(R : ℝ) / 32) := by positivity
    have hcoef : noEightProfileCoefficient R + noEightProfileCoefficient (R - 1) / 6 ≤
        (512 * Real.pi) * (2 : ℝ) ^ (-((2 * R + 1 : ℕ) : ℝ) / 96) *
          (criticalCoefficient R + criticalCoefficient (R - 1) / 6) := by
      have h1 : noEightProfileCoefficient (R - 1) ≤
          (512 * Real.pi) * (2 : ℝ) ^ (-(R : ℝ) / 32) * criticalCoefficient (R - 1) := by
        calc
          _ ≤ _ := hcoef1
          _ ≤ (256 * Real.pi) * (2 * (2 : ℝ) ^ (-(R : ℝ) / 32)) *
              criticalCoefficient (R - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hc1.le
          _ = _ := by ring
      have hX : 0 ≤ Real.pi * (2 : ℝ) ^ (-(R : ℝ) / 32) * criticalCoefficient R :=
        mul_nonneg (mul_nonneg Real.pi_pos.le hE) hc.le
      have h2 : noEightProfileCoefficient R + noEightProfileCoefficient (R - 1) / 6 ≤
          (512 * Real.pi) * (2 : ℝ) ^ (-(R : ℝ) / 32) *
            (criticalCoefficient R + criticalCoefficient (R - 1) / 6) := by
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) (by linarith))
    rw [exactBenchmark_two_mul_add_one R hR0]
    calc
      _ ≤ ((2 * R + 1).factorial : ℝ) * (A * binarySubspaceCount R *
          (noEightProfileCoefficient R + noEightProfileCoefficient (R - 1) / 6)) :=
        (card_odd_no_orbit_eight_le R).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ ((2 * R + 1).factorial : ℝ) * (A * binarySubspaceCount R *
          ((512 * Real.pi) * (2 : ℝ) ^ (-((2 * R + 1 : ℕ) : ℝ) / 96) *
            (criticalCoefficient R + criticalCoefficient (R - 1) / 6))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcoef (mul_nonneg hA.le hG.le)) (by positivity)
      _ = (512 * Real.pi) * (((2 * R + 1).factorial : ℝ) * A * binarySubspaceCount R *
            (2 : ℝ) ^ (-((2 * R + 1 : ℕ) : ℝ) / 96) *
              (criticalCoefficient R + criticalCoefficient (R - 1) / 6)) := by ring
      _ ≤ (2 * (512 * Real.pi)) * (((2 * R + 1).factorial : ℝ) * A * binarySubspaceCount R *
            (2 : ℝ) ^ (-((2 * R + 1 : ℕ) : ℝ) / 96) *
              (criticalCoefficient R + criticalCoefficient (R - 1) / 6)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos])
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA.le) hG.le)
          (by positivity)) (by linarith)
      _ = _ := by ring

/-- If T1 holds, then a property that all but `O(2^{-cn})` of the critical subgroups have holds
for all but an `O(2^{-cn})` fraction of the subgroups of `S_n`. -/
theorem card_not_le_of_T1_of_critical (hT1 : T1)
    (P : ∀ n : ℕ, Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          IsCriticalSubgroup n H ∧ ¬ P n H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * exactBenchmark n) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ P n H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  obtain ⟨c1, K1, hc1, hK1, N1, h1⟩ := noncriticalSubgroupCount_le_of_T1 hT1
  obtain ⟨c2, K2, hc2, hK2, N2, h2⟩ := hP
  obtain ⟨c3, K3, hc3, hK3, N3, h3⟩ := criticalSubgroupCount_relative_error
  -- eventually `K3 · 2^{-c3 n} ≤ 1/2`, so that `exactBenchmark n ≤ 2 s_n`
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-c3) := by positivity
  have hq1 : (2 : ℝ) ^ (-c3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ K3 * ((2 : ℝ) ^ (-c3)) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K3
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨min c1 c2, K1 + 2 * K2, lt_min hc1 hc2, by linarith, max (max N1 N2) (max N3 N4),
    fun n hn ↦ ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hL := exactBenchmark_pos n
  have hsplit := natCard_subtype_le_add (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ ¬ P n H)
    (IsCriticalSubgroup n)
  have hcrit_le : (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H} : ℝ) ≤
      subgroupCount n := by
    exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hL2 : exactBenchmark n ≤ 2 * subgroupCount n := by
    have h := h3 n hn3
    have hpow : (2 : ℝ) ^ (-c3 * (n : ℝ)) = ((2 : ℝ) ^ (-c3)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hsmall : K3 * (2 : ℝ) ^ (-c3 * (n : ℝ)) < 1 / 2 := by rw [hpow]; exact hN4 n hn4
    have hlow := (abs_le.mp (h.trans hsmall.le)).1
    have hratio : 1 / 2 ≤ (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        IsCriticalSubgroup n H} : ℝ) / exactBenchmark n := by linarith
    have := (le_div_iff₀ hL).mp hratio
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he1 : (2 : ℝ) ^ (-c1 * (n : ℝ)) ≤ (2 : ℝ) ^ (-min c1 c2 * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [mul_le_mul_of_nonneg_right (min_le_left c1 c2) hn0])
  have he2 : (2 : ℝ) ^ (-c2 * (n : ℝ)) ≤ (2 : ℝ) ^ (-min c1 c2 * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [mul_le_mul_of_nonneg_right (min_le_right c1 c2) hn0])
  have hs0 : (0 : ℝ) ≤ subgroupCount n := Nat.cast_nonneg _
  calc
    (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ P n H} : ℝ)
        ≤ (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H} : ℝ) +
          (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
            IsCriticalSubgroup n H ∧ ¬ P n H} : ℝ) := by
      exact_mod_cast hsplit
    _ ≤ K1 * (2 : ℝ) ^ (-c1 * (n : ℝ)) * subgroupCount n +
        K2 * (2 : ℝ) ^ (-c2 * (n : ℝ)) * exactBenchmark n := add_le_add (h1 n hn1) (h2 n hn2)
    _ ≤ K1 * (2 : ℝ) ^ (-min c1 c2 * (n : ℝ)) * subgroupCount n +
        K2 * (2 : ℝ) ^ (-min c1 c2 * (n : ℝ)) * (2 * subgroupCount n) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hK1.le) hs0
      · exact mul_le_mul (mul_le_mul_of_nonneg_left he2 hK2.le) hL2 hL.le
          (mul_nonneg hK2.le (by positivity))
    _ = _ := by ring

/-- If T1 holds, then all but an `O(2^{-cn})` fraction of the subgroups of `S_n` have an orbit
of length 8. -/
theorem card_no_orbit_eight_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  apply card_not_le_of_T1_of_critical hT1
    (fun n H ↦ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8)
  obtain ⟨K, hK, N, h⟩ := card_critical_no_orbit_eight_le
  refine ⟨1 / 96, K, by norm_num, hK, N, fun n hn ↦ ?_⟩
  rw [show -(1 / 96 : ℝ) * (n : ℝ) = -(n : ℝ) / 96 by ring]
  exact h n hn

end SymmetricSubgroupAsymptotics

end
