module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassCoefficientRatio
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileMoments

@[expose] public section

/-!
# The class kernel rank

Weight a critical profile of rank `R` by its class weight `1/(c2! 6^{v4} v4! d8! 12^{e8} e8!)`.
The class weights of the profiles of rank `R` sum to `c̃_R`, and removing one orbit of a given
kind is a bijection onto the profiles of smaller rank, which multiplies the class weight by `1`,
`1/6`, `1` or `1/12` (`classProfileSum_c2_mul` and its analogues). So the first two moments of
`c2`, `v4` and `d8` are combinations of `c̃_{R-h}`, `h ≤ 4`, and so are the class mean and variance
of the kernel rank `t = d8 + e8 = R/4 - c2/4 - v4/2 + d8/2`
(`classKernelRankMean_formula`, `classKernelRankVariance_formula`). With
`c̃_{R-h}/c̃_R = ρ̃^h (1 + O(1/R))` and the expansion of `ρ̃` in `L = (48R)^{1/4}`, the class mean
of `t` is `R/4 + 5L²/48 - L/8 - 35/24 + O(1/L)` (`classKernelRankMean_error`), and its class
variance is `7L²/96 + O(L)` (`classKernelRankVariance_error`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The sum of `G` over the profiles of rank `r`, weighted by class weight. -/
def classProfileSum (r : ℕ) (G : CriticalProfile → ℝ) : ℝ :=
  ∑ p ∈ criticalProfiles r, (p.classWeight : ℝ) * G p

theorem classProfileSum_one (r : ℕ) :
    classProfileSum r (fun _ ↦ 1) = classCoefficient r := by
  simp [classProfileSum, classCoefficient]

theorem classProfileSum_add (r : ℕ) (F G : CriticalProfile → ℝ) :
    classProfileSum r (fun p ↦ F p + G p) = classProfileSum r F + classProfileSum r G := by
  simp [classProfileSum, mul_add, Finset.sum_add_distrib]

theorem classProfileSum_const_mul (r : ℕ) (a : ℝ) (G : CriticalProfile → ℝ) :
    classProfileSum r (fun p ↦ a * G p) = a * classProfileSum r G := by
  simp only [classProfileSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem classProfileSum_congr (r : ℕ) {F G : CriticalProfile → ℝ}
    (h : ∀ p : CriticalProfile, p.rank = r → F p = G p) :
    classProfileSum r F = classProfileSum r G :=
  Finset.sum_congr rfl fun p hp ↦ by rw [h p ((mem_criticalProfiles r p).mp hp)]

theorem classProfileSum_shift (r h : ℕ) (mult : CriticalProfile → ℕ)
    (bump : CriticalProfile → CriticalProfile) (hinj : Function.Injective bump) (w : ℝ)
    (hset : (criticalProfiles (r + h)).filter (fun p ↦ mult p ≠ 0) =
      (criticalProfiles r).image bump)
    (hweight : ∀ q, ((bump q).classWeight : ℝ) * mult (bump q) = w * q.classWeight)
    (G : CriticalProfile → ℝ) :
    classProfileSum (r + h) (fun p ↦ mult p * G p) =
      w * classProfileSum r (fun q ↦ G (bump q)) := by
  unfold classProfileSum
  rw [← Finset.sum_filter_of_ne (p := fun p ↦ mult p ≠ 0) (fun p _ hp hm ↦ hp (by simp [hm])),
    hset, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← mul_assoc, hweight]
  ring

theorem classWeight_ne_zero_facts (q : CriticalProfile) :
    (q.c2.factorial : ℝ) ≠ 0 ∧ (q.v4.factorial : ℝ) ≠ 0 ∧ (q.d8.factorial : ℝ) ≠ 0 ∧
      (q.e8.factorial : ℝ) ≠ 0 :=
  ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem classProfileSum_c2_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    classProfileSum (r + 1) (fun p ↦ p.c2 * G p) =
      1 * classProfileSum r (fun q ↦ G q.addC2) := by
  refine classProfileSum_shift r 1 CriticalProfile.c2 CriticalProfile.addC2 ?_ 1 ?_ ?_ G
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [CriticalProfile.addC2, CriticalProfile.mk.injEq] at h ⊢
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hr, hm⟩
      rw [mem_criticalProfiles] at hr
      obtain ⟨a, b, c, d⟩ := x
      simp only [CriticalProfile.rank] at hr
      dsimp only at hm
      refine ⟨⟨a - 1, b, c, d⟩, ?_, ?_⟩
      · rw [mem_criticalProfiles]
        simp only [CriticalProfile.rank]
        omega
      · simp only [CriticalProfile.addC2, CriticalProfile.mk.injEq, and_true, true_and]
        omega
    · rintro ⟨y, hy, rfl⟩
      rw [mem_criticalProfiles] at hy ⊢
      obtain ⟨a, b, c, d⟩ := y
      simp only [CriticalProfile.rank, CriticalProfile.addC2] at hy ⊢
      omega
  · rintro ⟨a, b, c, d⟩
    obtain ⟨h1, h2, h3, h4⟩ := classWeight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addC2, CriticalProfile.classWeight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp <;> ring

theorem classProfileSum_v4_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    classProfileSum (r + 2) (fun p ↦ p.v4 * G p) =
      1 / 6 * classProfileSum r (fun q ↦ G q.addV4) := by
  refine classProfileSum_shift r 2 CriticalProfile.v4 CriticalProfile.addV4 ?_ (1 / 6) ?_ ?_ G
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [CriticalProfile.addV4, CriticalProfile.mk.injEq] at h ⊢
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hr, hm⟩
      rw [mem_criticalProfiles] at hr
      obtain ⟨a, b, c, d⟩ := x
      simp only [CriticalProfile.rank] at hr
      dsimp only at hm
      refine ⟨⟨a, b - 1, c, d⟩, ?_, ?_⟩
      · rw [mem_criticalProfiles]
        simp only [CriticalProfile.rank]
        omega
      · simp only [CriticalProfile.addV4, CriticalProfile.mk.injEq, and_true, true_and]
        omega
    · rintro ⟨y, hy, rfl⟩
      rw [mem_criticalProfiles] at hy ⊢
      obtain ⟨a, b, c, d⟩ := y
      simp only [CriticalProfile.rank, CriticalProfile.addV4] at hy ⊢
      omega
  · rintro ⟨a, b, c, d⟩
    obtain ⟨h1, h2, h3, h4⟩ := classWeight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addV4, CriticalProfile.classWeight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp <;> ring

theorem classProfileSum_d8_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    classProfileSum (r + 2) (fun p ↦ p.d8 * G p) =
      1 * classProfileSum r (fun q ↦ G q.addD8) := by
  refine classProfileSum_shift r 2 CriticalProfile.d8 CriticalProfile.addD8 ?_ 1 ?_ ?_ G
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [CriticalProfile.addD8, CriticalProfile.mk.injEq] at h ⊢
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hr, hm⟩
      rw [mem_criticalProfiles] at hr
      obtain ⟨a, b, c, d⟩ := x
      simp only [CriticalProfile.rank] at hr
      dsimp only at hm
      refine ⟨⟨a, b, c - 1, d⟩, ?_, ?_⟩
      · rw [mem_criticalProfiles]
        simp only [CriticalProfile.rank]
        omega
      · simp only [CriticalProfile.addD8, CriticalProfile.mk.injEq, and_true, true_and]
        omega
    · rintro ⟨y, hy, rfl⟩
      rw [mem_criticalProfiles] at hy ⊢
      obtain ⟨a, b, c, d⟩ := y
      simp only [CriticalProfile.rank, CriticalProfile.addD8] at hy ⊢
      omega
  · rintro ⟨a, b, c, d⟩
    obtain ⟨h1, h2, h3, h4⟩ := classWeight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addD8, CriticalProfile.classWeight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp <;> ring

theorem classProfileSum_e8_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    classProfileSum (r + 4) (fun p ↦ p.e8 * G p) =
      1 / 12 * classProfileSum r (fun q ↦ G q.addE8) := by
  refine classProfileSum_shift r 4 CriticalProfile.e8 CriticalProfile.addE8 ?_ (1 / 12) ?_ ?_ G
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [CriticalProfile.addE8, CriticalProfile.mk.injEq] at h ⊢
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hr, hm⟩
      rw [mem_criticalProfiles] at hr
      obtain ⟨a, b, c, d⟩ := x
      simp only [CriticalProfile.rank] at hr
      dsimp only at hm
      refine ⟨⟨a, b, c, d - 1⟩, ?_, ?_⟩
      · rw [mem_criticalProfiles]
        simp only [CriticalProfile.rank]
        omega
      · simp only [CriticalProfile.addE8, CriticalProfile.mk.injEq, and_true, true_and]
        omega
    · rintro ⟨y, hy, rfl⟩
      rw [mem_criticalProfiles] at hy ⊢
      obtain ⟨a, b, c, d⟩ := y
      simp only [CriticalProfile.rank, CriticalProfile.addE8] at hy ⊢
      omega
  · rintro ⟨a, b, c, d⟩
    obtain ⟨h1, h2, h3, h4⟩ := classWeight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addE8, CriticalProfile.classWeight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp <;> ring

/-! ### First and second moments, for profiles of rank `s + 4` -/

theorem classProfileSum_c2 (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.c2 : ℝ)) = classCoefficient (s + 3) := by
  have h := classProfileSum_c2_mul (s + 3) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, classProfileSum_one, one_mul]

theorem classProfileSum_v4 (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.v4 : ℝ)) = classCoefficient (s + 2) / 6 := by
  have h := classProfileSum_v4_mul (s + 2) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, classProfileSum_one]
  ring

theorem classProfileSum_d8 (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.d8 : ℝ)) = classCoefficient (s + 2) := by
  have h := classProfileSum_d8_mul (s + 2) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, classProfileSum_one, one_mul]

theorem classProfileSum_c2_sq (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.c2 : ℝ) * p.c2) =
      classCoefficient (s + 2) + classCoefficient (s + 3) := by
  have h := classProfileSum_c2_mul (s + 3) (fun p ↦ (p.c2 : ℝ))
  rw [h]
  simp only [CriticalProfile.addC2, Nat.cast_add, Nat.cast_one]
  rw [classProfileSum_add, classProfileSum_one]
  have h2 := classProfileSum_c2_mul (s + 2) (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, classProfileSum_one]
  ring

theorem classProfileSum_v4_sq (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.v4 : ℝ) * p.v4) =
      classCoefficient s / 36 + classCoefficient (s + 2) / 6 := by
  have h := classProfileSum_v4_mul (s + 2) (fun p ↦ (p.v4 : ℝ))
  rw [h]
  simp only [CriticalProfile.addV4, Nat.cast_add, Nat.cast_one]
  rw [classProfileSum_add, classProfileSum_one]
  have h2 := classProfileSum_v4_mul s (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, classProfileSum_one]
  ring

theorem classProfileSum_d8_sq (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.d8 : ℝ) * p.d8) =
      classCoefficient s + classCoefficient (s + 2) := by
  have h := classProfileSum_d8_mul (s + 2) (fun p ↦ (p.d8 : ℝ))
  rw [h]
  simp only [CriticalProfile.addD8, Nat.cast_add, Nat.cast_one]
  rw [classProfileSum_add, classProfileSum_one]
  have h2 := classProfileSum_d8_mul s (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, classProfileSum_one]
  ring

theorem classProfileSum_c2_v4 (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.c2 : ℝ) * p.v4) = classCoefficient (s + 1) / 6 := by
  have h := classProfileSum_c2_mul (s + 3) (fun p ↦ (p.v4 : ℝ))
  rw [h]
  simp only [CriticalProfile.addC2]
  have h2 := classProfileSum_v4_mul (s + 1) (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, classProfileSum_one]
  ring

theorem classProfileSum_c2_d8 (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.c2 : ℝ) * p.d8) = classCoefficient (s + 1) := by
  have h := classProfileSum_c2_mul (s + 3) (fun p ↦ (p.d8 : ℝ))
  rw [h]
  simp only [CriticalProfile.addC2]
  have h2 := classProfileSum_d8_mul (s + 1) (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, classProfileSum_one]
  ring

theorem classProfileSum_v4_d8 (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.v4 : ℝ) * p.d8) = classCoefficient s / 6 := by
  have h := classProfileSum_v4_mul (s + 2) (fun p ↦ (p.d8 : ℝ))
  rw [h]
  simp only [CriticalProfile.addV4]
  have h2 := classProfileSum_d8_mul s (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, classProfileSum_one]
  ring

/-- The class-weighted sum of the kernel rank over the profiles of rank `s + 4`. -/
theorem classProfileSum_kernelRank (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) =
      (s + 4 : ℝ) / 4 * classCoefficient (s + 4) - classCoefficient (s + 3) / 4 +
        5 * classCoefficient (s + 2) / 12 := by
  have h : classProfileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) =
      classProfileSum (s + 4) (fun p ↦ (s + 4 : ℝ) / 4 * 1 + (-1 / 4 * (p.c2 : ℝ) +
        (-1 / 2 * (p.v4 : ℝ) + 1 / 2 * (p.d8 : ℝ)))) := by
    refine classProfileSum_congr _ fun p hp ↦ ?_
    rw [kernelRank_eq, hp]
    push_cast
    ring
  rw [h, classProfileSum_add, classProfileSum_add, classProfileSum_add,
    classProfileSum_const_mul, classProfileSum_const_mul, classProfileSum_const_mul,
    classProfileSum_const_mul, classProfileSum_one, classProfileSum_c2, classProfileSum_v4,
    classProfileSum_d8]
  ring

/-- The class-weighted sum of `(t - (s+4)/4)²` over the profiles of rank `s + 4`. -/
theorem classProfileSum_kernelRank_sq (s : ℕ) :
    classProfileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - (s + 4 : ℝ) / 4) ^ 2) =
      25 * classCoefficient s / 144 - 5 * classCoefficient (s + 1) / 24 +
        17 * classCoefficient (s + 2) / 48 + classCoefficient (s + 3) / 16 := by
  have h : classProfileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - (s + 4 : ℝ) / 4) ^ 2) =
      classProfileSum (s + 4) (fun p ↦ 1 / 16 * ((p.c2 : ℝ) * p.c2) +
        (1 / 4 * ((p.v4 : ℝ) * p.v4) + (1 / 4 * ((p.d8 : ℝ) * p.d8) +
        (1 / 4 * ((p.c2 : ℝ) * p.v4) + (-1 / 4 * ((p.c2 : ℝ) * p.d8) +
        -1 / 2 * ((p.v4 : ℝ) * p.d8)))))) := by
    refine classProfileSum_congr _ fun p hp ↦ ?_
    rw [kernelRank_eq, hp]
    push_cast
    ring
  rw [h]
  simp only [classProfileSum_add, classProfileSum_const_mul]
  rw [classProfileSum_c2_sq, classProfileSum_v4_sq, classProfileSum_d8_sq, classProfileSum_c2_v4,
    classProfileSum_c2_d8, classProfileSum_v4_d8]
  ring

/-! ### The class mean and variance of the kernel rank -/

/-- The class mean of the kernel rank `d8 + e8` over the profiles of rank `r`. -/
def classKernelRankMean (r : ℕ) : ℝ :=
  classProfileSum r (fun p ↦ (p.kernelRank : ℝ)) / classCoefficient r

/-- The class variance of the kernel rank over the profiles of rank `r`. -/
def classKernelRankVariance (r : ℕ) : ℝ :=
  classProfileSum r (fun p ↦ ((p.kernelRank : ℝ) - classKernelRankMean r) ^ 2) /
    classCoefficient r

theorem classKernelRankVariance_nonneg (r : ℕ) : 0 ≤ classKernelRankVariance r := by
  unfold classKernelRankVariance classProfileSum
  refine div_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ (sq_nonneg _))
    (classCoefficient_pos r).le
  unfold CriticalProfile.classWeight
  push_cast
  positivity

theorem classKernelRankMean_formula (s : ℕ) :
    classKernelRankMean (s + 4) = (s + 4 : ℝ) / 4 -
      classCoefficient (s + 3) / classCoefficient (s + 4) / 4 +
      5 * (classCoefficient (s + 2) / classCoefficient (s + 4)) / 12 := by
  have hc := (classCoefficient_pos (s + 4)).ne'
  unfold classKernelRankMean
  rw [classProfileSum_kernelRank]
  field_simp <;> ring

theorem classKernelRankVariance_formula (s : ℕ) :
    classKernelRankVariance (s + 4) =
      25 * (classCoefficient s / classCoefficient (s + 4)) / 144 -
      5 * (classCoefficient (s + 1) / classCoefficient (s + 4)) / 24 +
      17 * (classCoefficient (s + 2) / classCoefficient (s + 4)) / 48 +
      classCoefficient (s + 3) / classCoefficient (s + 4) / 16 -
      (classKernelRankMean (s + 4) - (s + 4 : ℝ) / 4) ^ 2 := by
  have hc := (classCoefficient_pos (s + 4)).ne'
  have hsum : classProfileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) =
      classKernelRankMean (s + 4) * classCoefficient (s + 4) := by
    rw [classKernelRankMean, div_mul_cancel₀ _ hc]
  have hexp : classProfileSum (s + 4)
      (fun p ↦ ((p.kernelRank : ℝ) - classKernelRankMean (s + 4)) ^ 2) =
      classProfileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - (s + 4 : ℝ) / 4) ^ 2) +
        (-2 * (classKernelRankMean (s + 4) - (s + 4 : ℝ) / 4)) *
          classProfileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) +
        (classKernelRankMean (s + 4) ^ 2 - ((s + 4 : ℝ) / 4) ^ 2) *
          classProfileSum (s + 4) (fun _ ↦ 1) := by
    rw [← classProfileSum_const_mul, ← classProfileSum_const_mul, ← classProfileSum_add,
      ← classProfileSum_add]
    refine classProfileSum_congr _ fun p _ ↦ ?_
    ring
  unfold classKernelRankVariance
  rw [hexp, classProfileSum_kernelRank_sq, hsum, classProfileSum_one]
  field_simp <;> ring

/-- The ratio bounds against `L = (48R)^{1/4}`: `|c̃_{R-h}/c̃_R - ρ̃^h| L^{4-h} ≤ A`, together with
the expansion of `ρ̃`. -/
theorem classRatio_scale_bounds :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ s : ℕ, N ≤ s + 4 →
      8 ≤ weightedScale 1 (s + 4) ∧ 0 < classRadius (s + 4) ∧
      classRadius (s + 4) ≤ weightedScale 1 (s + 4) ∧
      |classRadius (s + 4) - weightedScale 1 (s + 4) / 2| * weightedScale 1 (s + 4) ≤ 28 ∧
      |classRadius (s + 4) ^ 2 - (weightedScale 1 (s + 4) ^ 2 / 4 - 7 / 2)| *
          weightedScale 1 (s + 4) ≤ 300 ∧
      |classCoefficient (s + 3) / classCoefficient (s + 4) - classRadius (s + 4)| *
          weightedScale 1 (s + 4) ^ 3 ≤ A ∧
      |classCoefficient (s + 2) / classCoefficient (s + 4) - classRadius (s + 4) ^ 2| *
          weightedScale 1 (s + 4) ^ 2 ≤ A ∧
      |classCoefficient (s + 1) / classCoefficient (s + 4) - classRadius (s + 4) ^ 3| *
          weightedScale 1 (s + 4) ≤ A ∧
      |classCoefficient s / classCoefficient (s + 4) - classRadius (s + 4) ^ 4| ≤ A := by
  obtain ⟨K, hK, N, hN, h⟩ := classCoefficient_ratio_pow_error
  obtain ⟨N', hN', hexp⟩ := classRadius_expansion
  refine ⟨48 * K, by linarith, N + N' + 4, by omega, fun s hs ↦ ?_⟩
  have hr : 0 < s + 4 := by omega
  have hrR : (0 : ℝ) < ((s + 4 : ℕ) : ℝ) := by exact_mod_cast hr
  obtain ⟨hL8, hle, h1, h2⟩ := hexp (s + 4) (by omega)
  have hρ := classRadius_pos hr
  have h4 := weightedScale_pow_four 1 (s + 4)
  have hc : weightedQuartic 1 = 1 / 192 := by unfold weightedQuartic; norm_num
  rw [hc] at h4
  have hL4 : weightedScale 1 (s + 4) ^ 4 = 48 * ((s + 4 : ℕ) : ℝ) := by linarith
  have hL : 0 < weightedScale 1 (s + 4) := by linarith
  have key : ∀ k : ℕ, k ≤ 4 → classRadius (s + 4) ^ k * weightedScale 1 (s + 4) ^ (4 - k) ≤
      48 * ((s + 4 : ℕ) : ℝ) := by
    intro k hk
    rw [← hL4]
    calc classRadius (s + 4) ^ k * weightedScale 1 (s + 4) ^ (4 - k)
        ≤ weightedScale 1 (s + 4) ^ k * weightedScale 1 (s + 4) ^ (4 - k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hle k) (by positivity)
      _ = weightedScale 1 (s + 4) ^ 4 := by rw [← pow_add]; congr 1; omega
  have bound : ∀ k : ℕ, k ≤ 4 →
      |classCoefficient (s + 4 - k) / classCoefficient (s + 4) - classRadius (s + 4) ^ k| *
        weightedScale 1 (s + 4) ^ (4 - k) ≤ 48 * K := by
    intro k hk
    have hk' := h (s + 4) (by omega) k hk
    calc _ ≤ K * classRadius (s + 4) ^ k / ((s + 4 : ℕ) : ℝ) *
            weightedScale 1 (s + 4) ^ (4 - k) :=
          mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = K * (classRadius (s + 4) ^ k * weightedScale 1 (s + 4) ^ (4 - k)) /
            ((s + 4 : ℕ) : ℝ) := by ring
      _ ≤ K * (48 * ((s + 4 : ℕ) : ℝ)) / ((s + 4 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (key k hk) hK.le) hrR.le
      _ = 48 * K := by field_simp
  refine ⟨hL8, hρ, hle, (le_div_iff₀ hL).mp h1, (le_div_iff₀ hL).mp h2, ?_, ?_, ?_, ?_⟩
  · simpa using bound 1 (by norm_num)
  · simpa using bound 2 (by norm_num)
  · simpa using bound 3 (by norm_num)
  · simpa using bound 4 (by norm_num)

/-- The class mean of the kernel rank: with `L = (48R)^{1/4}`, it is
`R/4 + 5L²/48 - L/8 - 35/24 + O(1/L)`. -/
theorem classKernelRankMean_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ R : ℕ, N ≤ R →
      |classKernelRankMean R - ((R : ℝ) / 4 + 5 * weightedScale 1 R ^ 2 / 48 -
          weightedScale 1 R / 8 - 35 / 24)| ≤ K / weightedScale 1 R := by
  obtain ⟨A, hA, N, hN, h⟩ := classRatio_scale_bounds
  refine ⟨A + 132, by linarith, N, by omega, fun R hR ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, R = s + 4 := ⟨R - 4, by omega⟩
  obtain ⟨hL8, hρ, hle, hc1, hc2, h1, h2, -, -⟩ := h s hR
  rw [classKernelRankMean_formula]
  set L := weightedScale 1 (s + 4)
  set ρ := classRadius (s + 4)
  set R1 := classCoefficient (s + 3) / classCoefficient (s + 4)
  set R2 := classCoefficient (s + 2) / classCoefficient (s + 4)
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
  have e1 : |R1 - ρ| * L ≤ A :=
    (mul_le_mul_of_nonneg_left hL3 (abs_nonneg _)).trans h1
  have e2 : |R2 - ρ ^ 2| * L ≤ A :=
    (mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)).trans h2
  have hcast : ((s + 4 : ℕ) : ℝ) = (s : ℝ) + 4 := by push_cast; ring
  rw [hcast, le_div_iff₀ hL]
  have hid : (s + 4 : ℝ) / 4 - R1 / 4 + 5 * R2 / 12 -
      ((s + 4 : ℝ) / 4 + 5 * L ^ 2 / 48 - L / 8 - 35 / 24) =
      -(R1 - ρ) / 4 - (ρ - L / 2) / 4 + 5 * (R2 - ρ ^ 2) / 12 +
        5 * (ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)) / 12 := by ring
  rw [hid]
  have habs : |-(R1 - ρ) / 4 - (ρ - L / 2) / 4 + 5 * (R2 - ρ ^ 2) / 12 +
      5 * (ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)) / 12| ≤
      |R1 - ρ| / 4 + |ρ - L / 2| / 4 + 5 * |R2 - ρ ^ 2| / 12 +
        5 * |ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)| / 12 := by
    have a1 := abs_add_le (-(R1 - ρ) / 4 - (ρ - L / 2) / 4 + 5 * (R2 - ρ ^ 2) / 12)
      (5 * (ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)) / 12)
    have a2 := abs_add_le (-(R1 - ρ) / 4 - (ρ - L / 2) / 4) (5 * (R2 - ρ ^ 2) / 12)
    have a3 := abs_sub (-(R1 - ρ) / 4) ((ρ - L / 2) / 4)
    simp only [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      at a1 a2 a3 ⊢
    linarith
  have hexpand : (|R1 - ρ| / 4 + |ρ - L / 2| / 4 + 5 * |R2 - ρ ^ 2| / 12 +
      5 * |ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)| / 12) * L =
      (|R1 - ρ| * L) / 4 + (|ρ - L / 2| * L) / 4 + 5 * (|R2 - ρ ^ 2| * L) / 12 +
        5 * (|ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)| * L) / 12 := by ring
  calc _ ≤ (|R1 - ρ| / 4 + |ρ - L / 2| / 4 + 5 * |R2 - ρ ^ 2| / 12 +
        5 * |ρ ^ 2 - (L ^ 2 / 4 - 7 / 2)| / 12) * L :=
        mul_le_mul_of_nonneg_right habs hL.le
    _ ≤ A + 132 := by rw [hexpand]; linarith

/-- The class variance of the kernel rank: with `L = (48R)^{1/4}`, it is `7L²/96 + O(L)`. -/
theorem classKernelRankVariance_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ R : ℕ, N ≤ R →
      |classKernelRankVariance R - 7 * weightedScale 1 R ^ 2 / 96| ≤ K * weightedScale 1 R := by
  obtain ⟨A, hA, N, hN, h⟩ := classRatio_scale_bounds
  set B : ℝ := 2 * A + A ^ 2 + 91 with hB
  refine ⟨B, by positivity, N, by omega, fun R hR ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, R = s + 4 := ⟨R - 4, by omega⟩
  obtain ⟨hL8, hρ, hle, -, hc2, h1, h2, h3, h4⟩ := h s hR
  rw [classKernelRankVariance_formula, classKernelRankMean_formula]
  set L := weightedScale 1 (s + 4)
  set ρ := classRadius (s + 4)
  set R1 := classCoefficient (s + 3) / classCoefficient (s + 4)
  set R2 := classCoefficient (s + 2) / classCoefficient (s + 4)
  set R3 := classCoefficient (s + 1) / classCoefficient (s + 4)
  set R4 := classCoefficient s / classCoefficient (s + 4)
  set e1 := R1 - ρ with he1
  set e2 := R2 - ρ ^ 2 with he2
  set e3 := R3 - ρ ^ 3 with he3
  set e4 := R4 - ρ ^ 4 with he4
  set E := ρ ^ 2 - (L ^ 2 / 4 - 7 / 2) with hE
  have hid : 25 * R4 / 144 - 5 * R3 / 24 + 17 * R2 / 48 + R1 / 16 -
      ((s + 4 : ℝ) / 4 - R1 / 4 + 5 * R2 / 12 - (s + 4 : ℝ) / 4) ^ 2 - 7 * L ^ 2 / 96 =
      25 * (e4 - 2 * ρ ^ 2 * e2 - e2 ^ 2) / 144 - 5 * (e3 - ρ * e2 - ρ ^ 2 * e1 - e1 * e2) / 24 +
        17 * e2 / 48 + (e1 - 2 * (ρ * e1) - e1 ^ 2) / 16 + 7 * E / 24 - 49 / 48 + ρ / 16 := by
    simp only [e1, e2, e3, e4, E]
    ring
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  rw [hid]
  have hx2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hx3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have b1 : |e1| ≤ A := (le_mul_of_one_le_right (abs_nonneg _) hx3).trans h1
  have b2 : |e2| ≤ A := (le_mul_of_one_le_right (abs_nonneg _) hx2).trans h2
  have b3 : |e3| ≤ A := (le_mul_of_one_le_right (abs_nonneg _) hL1).trans h3
  have b4 : |e4| ≤ A := h4
  have hρ2 : ρ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hρ.le hle 2
  have b22 : |ρ ^ 2 * e2| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right hρ2 (abs_nonneg _)).trans (by linarith [h2])
  have b12 : |ρ * e2| ≤ A := by
    rw [abs_mul, abs_of_nonneg hρ.le]
    have : ρ ≤ L ^ 2 := hle.trans (le_self_pow₀ hL1 (by norm_num))
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans (by linarith [h2])
  have hρ3 : ρ ^ 2 ≤ L ^ 3 := hρ2.trans (pow_le_pow_right₀ hL1 (by norm_num))
  have b21 : |ρ ^ 2 * e1| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right hρ3 (abs_nonneg _)).trans (by linarith [h1])
  have b11 : |ρ * e1| ≤ A := by
    rw [abs_mul, abs_of_nonneg hρ.le]
    have : ρ ≤ L ^ 3 := hle.trans (le_self_pow₀ hL1 (by norm_num))
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans (by linarith [h1])
  have bsq2 : |e2 ^ 2| ≤ A ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have bsq1 : |e1 ^ 2| ≤ A ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have b1e2 : |e1 * e2| ≤ A ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul b1 b2 (abs_nonneg _) hA.le
  have e5 : |E| ≤ 300 := (le_mul_of_one_le_right (abs_nonneg _) hL1).trans hc2
  have hB0 : 2 * A + A ^ 2 + 90 ≤ (2 * A + A ^ 2 + 90) * L :=
    le_mul_of_one_le_right (by positivity) hL1
  have hBx : 2 * A + A ^ 2 + 90 + L ≤ B * L := by rw [hB]; linarith
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  rw [abs_le] at b1 b2 b3 b4 b22 b12 b21 b11 bsq2 bsq1 b1e2 e5 ⊢
  constructor <;> linarith [hρ.le, hle]

end SymmetricSubgroupAsymptotics
