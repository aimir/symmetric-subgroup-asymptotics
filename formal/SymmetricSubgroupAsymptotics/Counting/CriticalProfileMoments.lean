module

public import SymmetricSubgroupAsymptotics.Counting.CriticalProfiles
public import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalProfiles

@[expose] public section

/-!
# Moments of the orbit counts of a critical profile

A profile of rank `r` has `c2`, `v4`, `d8` and `e8` orbits with actions `C₂`, `V₄`, `D₈` and
`2^{1+4}_+`, and weight `1/(2^{c2} c2! 24^{v4} v4! 8^{d8} d8! 384^{e8} e8!)`. The weights of
the profiles of rank `r` sum to `c_r` (`criticalProfileSum_eq_criticalCoefficient`).

Removing one orbit of a given kind is a bijection onto the profiles of smaller rank, so the
weighted sums of `c2 · G`, `v4 · G`, `d8 · G` and `e8 · G` are `1/2`, `1/24`, `1/8` and `1/384`
times weighted sums of smaller rank (`profileSum_c2_mul` and its analogues). This gives the first
and second moments of `c2`, `v4` and `d8` in terms of the coefficients `c_{r-h}`, `h ≤ 4`, and so
the mean and variance of `d8 + e8` (`profileSum_orbitKernelRank`, `profileSum_orbitKernelRank_sq`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

namespace CriticalProfile

/-- The profile with one more orbit with action `V₄`. -/
def addV4 (p : CriticalProfile) : CriticalProfile := ⟨p.c2, p.v4 + 1, p.d8, p.e8⟩

/-- The profile with one more orbit with action `D₈`. -/
def addD8 (p : CriticalProfile) : CriticalProfile := ⟨p.c2, p.v4, p.d8 + 1, p.e8⟩

/-- The profile with one more orbit with action `2^{1+4}_+`. -/
def addE8 (p : CriticalProfile) : CriticalProfile := ⟨p.c2, p.v4, p.d8, p.e8 + 1⟩

/-- The number of orbits whose action has a kernel of order 2 over its binary quotient: the
orbits with action `D₈` or `2^{1+4}_+`. -/
def kernelRank (p : CriticalProfile) : ℕ := p.d8 + p.e8

end CriticalProfile

/-- The weighted sum of `G` over the profiles of rank `r`. -/
def profileSum (r : ℕ) (G : CriticalProfile → ℝ) : ℝ :=
  ∑ p ∈ criticalProfiles r, (p.weight : ℝ) * G p

theorem profileSum_one (r : ℕ) :
    profileSum r (fun _ ↦ 1) = (criticalCoefficient r : ℝ) := by
  rw [← criticalProfileSum_eq_criticalCoefficient]
  simp [profileSum, criticalProfileSum]

theorem profileSum_add (r : ℕ) (F G : CriticalProfile → ℝ) :
    profileSum r (fun p ↦ F p + G p) = profileSum r F + profileSum r G := by
  simp [profileSum, mul_add, Finset.sum_add_distrib]

theorem profileSum_const_mul (r : ℕ) (a : ℝ) (G : CriticalProfile → ℝ) :
    profileSum r (fun p ↦ a * G p) = a * profileSum r G := by
  simp only [profileSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem profileSum_congr (r : ℕ) {F G : CriticalProfile → ℝ}
    (h : ∀ p : CriticalProfile, p.rank = r → F p = G p) : profileSum r F = profileSum r G :=
  Finset.sum_congr rfl fun p hp ↦ by rw [h p ((mem_criticalProfiles r p).mp hp)]

private theorem profileSum_shift (r h : ℕ) (mult : CriticalProfile → ℕ)
    (bump : CriticalProfile → CriticalProfile) (hinj : Function.Injective bump) (w : ℝ)
    (hset : (criticalProfiles (r + h)).filter (fun p ↦ mult p ≠ 0) =
      (criticalProfiles r).image bump)
    (hweight : ∀ q, ((bump q).weight : ℝ) * mult (bump q) = w * q.weight)
    (G : CriticalProfile → ℝ) :
    profileSum (r + h) (fun p ↦ mult p * G p) = w * profileSum r (fun q ↦ G (bump q)) := by
  unfold profileSum
  rw [← Finset.sum_filter_of_ne (p := fun p ↦ mult p ≠ 0) (fun p _ hp hm ↦ hp (by simp [hm])),
    hset, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← mul_assoc, hweight]
  ring

private theorem weight_ne_zero_facts (q : CriticalProfile) :
    (q.c2.factorial : ℝ) ≠ 0 ∧ (q.v4.factorial : ℝ) ≠ 0 ∧ (q.d8.factorial : ℝ) ≠ 0 ∧
      (q.e8.factorial : ℝ) ≠ 0 :=
  ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem profileSum_c2_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    profileSum (r + 1) (fun p ↦ p.c2 * G p) =
      1 / 2 * profileSum r (fun q ↦ G q.addC2) := by
  refine profileSum_shift r 1 CriticalProfile.c2 CriticalProfile.addC2 ?_ (1 / 2) ?_ ?_ G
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
    obtain ⟨h1, h2, h3, h4⟩ := weight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addC2, CriticalProfile.weight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp
    ring

theorem profileSum_v4_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    profileSum (r + 2) (fun p ↦ p.v4 * G p) =
      1 / 24 * profileSum r (fun q ↦ G q.addV4) := by
  refine profileSum_shift r 2 CriticalProfile.v4 CriticalProfile.addV4 ?_ (1 / 24) ?_ ?_ G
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
    obtain ⟨h1, h2, h3, h4⟩ := weight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addV4, CriticalProfile.weight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp
    ring

theorem profileSum_d8_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    profileSum (r + 2) (fun p ↦ p.d8 * G p) =
      1 / 8 * profileSum r (fun q ↦ G q.addD8) := by
  refine profileSum_shift r 2 CriticalProfile.d8 CriticalProfile.addD8 ?_ (1 / 8) ?_ ?_ G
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
    obtain ⟨h1, h2, h3, h4⟩ := weight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addD8, CriticalProfile.weight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp
    ring

theorem profileSum_e8_mul (r : ℕ) (G : CriticalProfile → ℝ) :
    profileSum (r + 4) (fun p ↦ p.e8 * G p) =
      1 / 384 * profileSum r (fun q ↦ G q.addE8) := by
  refine profileSum_shift r 4 CriticalProfile.e8 CriticalProfile.addE8 ?_ (1 / 384) ?_ ?_ G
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
    obtain ⟨h1, h2, h3, h4⟩ := weight_ne_zero_facts ⟨a, b, c, d⟩
    simp only [CriticalProfile.addE8, CriticalProfile.weight, Nat.factorial_succ] at h1 h2 h3 h4 ⊢
    push_cast at h1 h2 h3 h4 ⊢
    field_simp
    ring

/-! ### First and second moments, for profiles of rank `s + 4` -/

theorem profileSum_c2 (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.c2 : ℝ)) = (criticalCoefficient (s + 3) : ℝ) / 2 := by
  have h := profileSum_c2_mul (s + 3) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, profileSum_one]
  ring

theorem profileSum_v4 (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.v4 : ℝ)) = (criticalCoefficient (s + 2) : ℝ) / 24 := by
  have h := profileSum_v4_mul (s + 2) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, profileSum_one]
  ring

theorem profileSum_d8 (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.d8 : ℝ)) = (criticalCoefficient (s + 2) : ℝ) / 8 := by
  have h := profileSum_d8_mul (s + 2) (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, profileSum_one]
  ring

theorem profileSum_c2_sq (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.c2 : ℝ) * p.c2) = (criticalCoefficient (s + 2) : ℝ) / 4 + (criticalCoefficient (s + 3) : ℝ) / 2 := by
  have h := profileSum_c2_mul (s + 3) (fun p ↦ (p.c2 : ℝ))
  rw [h]
  simp only [CriticalProfile.addC2, Nat.cast_add, Nat.cast_one]
  rw [profileSum_add, profileSum_one]
  have h2 := profileSum_c2_mul (s + 2) (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, profileSum_one]
  ring

theorem profileSum_v4_sq (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.v4 : ℝ) * p.v4) = (criticalCoefficient s : ℝ) / 576 + (criticalCoefficient (s + 2) : ℝ) / 24 := by
  have h := profileSum_v4_mul (s + 2) (fun p ↦ (p.v4 : ℝ))
  rw [h]
  simp only [CriticalProfile.addV4, Nat.cast_add, Nat.cast_one]
  rw [profileSum_add, profileSum_one]
  have h2 := profileSum_v4_mul s (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, profileSum_one]
  ring

theorem profileSum_d8_sq (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.d8 : ℝ) * p.d8) = (criticalCoefficient s : ℝ) / 64 + (criticalCoefficient (s + 2) : ℝ) / 8 := by
  have h := profileSum_d8_mul (s + 2) (fun p ↦ (p.d8 : ℝ))
  rw [h]
  simp only [CriticalProfile.addD8, Nat.cast_add, Nat.cast_one]
  rw [profileSum_add, profileSum_one]
  have h2 := profileSum_d8_mul s (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, profileSum_one]
  ring

theorem profileSum_c2_v4 (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.c2 : ℝ) * p.v4) = (criticalCoefficient (s + 1) : ℝ) / 48 := by
  have h := profileSum_c2_mul (s + 3) (fun p ↦ (p.v4 : ℝ))
  rw [h]
  simp only [CriticalProfile.addC2]
  have h2 := profileSum_v4_mul (s + 1) (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, profileSum_one]
  ring

theorem profileSum_c2_d8 (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.c2 : ℝ) * p.d8) = (criticalCoefficient (s + 1) : ℝ) / 16 := by
  have h := profileSum_c2_mul (s + 3) (fun p ↦ (p.d8 : ℝ))
  rw [h]
  simp only [CriticalProfile.addC2]
  have h2 := profileSum_d8_mul (s + 1) (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, profileSum_one]
  ring

theorem profileSum_v4_d8 (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.v4 : ℝ) * p.d8) = (criticalCoefficient s : ℝ) / 192 := by
  have h := profileSum_v4_mul (s + 2) (fun p ↦ (p.d8 : ℝ))
  rw [h]
  simp only [CriticalProfile.addV4]
  have h2 := profileSum_d8_mul s (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [h2, profileSum_one]
  ring

/-- On a profile of rank `r`, `d8 + e8 = r/4 - c2/4 - v4/2 + d8/2`. -/
theorem kernelRank_eq (p : CriticalProfile) :
    (p.kernelRank : ℝ) = p.rank / 4 - p.c2 / 4 - p.v4 / 2 + p.d8 / 2 := by
  simp only [CriticalProfile.kernelRank, CriticalProfile.rank]
  push_cast
  ring

/-- The weighted sum of `d8 + e8` over the profiles of rank `s + 4`. -/
theorem profileSum_orbitKernelRank (s : ℕ) :
    profileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) =
      (s + 4 : ℝ) / 4 * (criticalCoefficient (s + 4) : ℝ) - (criticalCoefficient (s + 3) : ℝ) / 8 + (criticalCoefficient (s + 2) : ℝ) / 24 := by
  have h : profileSum (s + 4) (fun p ↦ (p.kernelRank : ℝ)) =
      profileSum (s + 4) (fun p ↦ (s + 4 : ℝ) / 4 * 1 + (-1 / 4 * (p.c2 : ℝ) +
        (-1 / 2 * (p.v4 : ℝ) + 1 / 2 * (p.d8 : ℝ)))) := by
    refine profileSum_congr _ fun p hp ↦ ?_
    rw [kernelRank_eq, hp]
    push_cast
    ring
  rw [h, profileSum_add, profileSum_add, profileSum_add, profileSum_const_mul,
    profileSum_const_mul, profileSum_const_mul, profileSum_const_mul, profileSum_one,
    profileSum_c2, profileSum_v4, profileSum_d8]
  ring

/-- The weighted sum of `(d8 + e8 - (s+4)/4)²` over the profiles of rank `s + 4`. -/
theorem profileSum_orbitKernelRank_sq (s : ℕ) :
    profileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - (s + 4 : ℝ) / 4) ^ 2) =
      (criticalCoefficient s : ℝ) / 576 - (criticalCoefficient (s + 1) : ℝ) / 96 + 11 * (criticalCoefficient (s + 2) : ℝ) / 192 + (criticalCoefficient (s + 3) : ℝ) / 32 := by
  have h : profileSum (s + 4) (fun p ↦ ((p.kernelRank : ℝ) - (s + 4 : ℝ) / 4) ^ 2) =
      profileSum (s + 4) (fun p ↦ 1 / 16 * ((p.c2 : ℝ) * p.c2) +
        (1 / 4 * ((p.v4 : ℝ) * p.v4) + (1 / 4 * ((p.d8 : ℝ) * p.d8) +
        (1 / 4 * ((p.c2 : ℝ) * p.v4) + (-1 / 4 * ((p.c2 : ℝ) * p.d8) +
        -1 / 2 * ((p.v4 : ℝ) * p.d8)))))) := by
    refine profileSum_congr _ fun p hp ↦ ?_
    rw [kernelRank_eq, hp]
    push_cast
    ring
  rw [h]
  simp only [profileSum_add, profileSum_const_mul]
  rw [profileSum_c2_sq, profileSum_v4_sq, profileSum_d8_sq, profileSum_c2_v4,
    profileSum_c2_d8, profileSum_v4_d8]
  ring

end SymmetricSubgroupAsymptotics

end
