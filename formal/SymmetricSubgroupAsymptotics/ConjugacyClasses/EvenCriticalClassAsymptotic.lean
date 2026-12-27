module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenCriticalClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalClassConditions
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalClassWeights
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileEstimates

@[expose] public section

/-!
# The number of conjugacy classes of even critical subgroups

The conjugacy classes of subgroups of `S_{2R}` with a critical profile of rank `R` number
`G_R c̃_R (1 + O(2^{-R/64}))`, where `G_R` is the number of subspaces of `𝔽_2^R` and `c̃_R` is the
sum of the class weights of the profiles of rank `R` (`evenCriticalClasses_relative_error`).
So all conjugacy classes of subgroups of `S_{2R}` number at least `G_R c̃_R (1 - O(2^{-R/64}))`
(`subgroupClassCount_even_lower`).

For one profile, the canonical classes are the class weight times the canonical subgroups, up to
the rigidity error (`criticalCanonicalClasses_sub_le`). The noncanonical classes are bounded by
the profile factor `2^{-Δ}` (`criticalNoncanonicalClasses_le`). Summing over the profiles, the
profile factors cost `2^{-3R/16}` against the class weights (`perturbedClassCoefficient_le`).
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace SymmetricSubgroupAsymptotics

open MulAction

/-- The conjugacy classes of full subgroups of one critical profile, canonical and
noncanonical. -/
def criticalProfileClasses (p : CriticalProfile) : ℕ :=
  Nat.card (@orbitRel.Quotient
      (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
      (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
      (profileCanonicalAction criticalBinaryQuotients)) +
    Nat.card (@orbitRel.Quotient
      (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
      (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
      (profileNoncanonicalAction criticalBinaryQuotients))

theorem evenCriticalClasses_card_eq (R : ℕ) :
    Nat.card (EvenCriticalClasses R) = ∑ p ∈ criticalProfiles R, criticalProfileClasses p := by
  rw [evenCriticalClasses_card, ← Finset.sum_coe_sort (criticalProfiles R)]
  rfl

/-- The error of a sum of two class counts, from the errors of its parts. -/
theorem abs_add_sub_le_of_split {oc on w G can nc full X Y E K D : ℝ}
    (hw : 0 ≤ w) (hG : 0 < G) (hfull : full = can + nc)
    (hoc : |oc - w * can| ≤ w * (G * X))
    (hY : |full / G - 1| ≤ Y) (hnc0 : 0 ≤ nc) (hnc : nc ≤ E * G * D)
    (hon0 : 0 ≤ on) (hon : on ≤ w * K * G * D) :
    |oc + on - w * G| ≤ w * G * (X + Y + (E + K) * D) := by
  have hfG : |full - G| ≤ Y * G := by
    have h : full / G - 1 = (full - G) / G := by rw [sub_div, div_self hG.ne']
    rw [h, abs_div, abs_of_pos hG, div_le_iff₀ hG] at hY
    exact hY
  obtain ⟨h1, h2⟩ := abs_le.mp hoc
  obtain ⟨h3, h4⟩ := abs_le.mp hfG
  have h5 := mul_le_mul_of_nonneg_left h4 hw
  have h6 := mul_le_mul_of_nonneg_left h3 hw
  have h7 := mul_le_mul_of_nonneg_left hnc hw
  have h8 := mul_nonneg hw hnc0
  subst hfull
  rw [abs_le]
  constructor <;> linarith

theorem classWeight_nonneg (p : CriticalProfile) : (0 : ℝ) ≤ p.classWeight := by
  have h : (0 : ℚ) ≤ p.classWeight := by
    unfold CriticalProfile.classWeight
    positivity
  exact_mod_cast h

/-- Two class counts `oc` and `on` with the canonical and noncanonical bounds of a critical
profile for a weight `w` sum to `w G_R`, up to the rigidity error, the error of the full
subgroups, and the noncanonical part. -/
theorem profileClasses_sub_le_of_bounds (p : CriticalProfile) (a C : ℝ)
    (hfull : |(Nat.card (CriticalModelSubgroups p) : ℝ) / (binaryGaussianSum p.rank : ℝ) - 1| ≤
      C * ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
        (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))))
    {oc on w : ℝ} (hw : 0 ≤ w)
    (hcan : |oc - w * Nat.card (CriticalCanonicalModelSubgroups p)| ≤
      w * (2 * rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4)))
    (hon0 : 0 ≤ on)
    (hnon : on ≤ w * criticalNoncanonicalConstant p.rank a * (binaryGaussianSum p.rank : ℝ) *
      (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) :
    |oc + on - w * binaryGaussianSum p.rank| ≤
      w * binaryGaussianSum p.rank *
        (4 / eulerProduct * (rigidityBase p.rank *
            (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
          C * ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2)) +
          (C + exceptionalGaussianConstant / eulerProduct + criticalNoncanonicalConstant p.rank a) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  have hφ := euler_positive
  have hB := one_le_rigidityBase p.rank
  have hG : (0 : ℝ) < binaryGaussianSum p.rank := by exact_mod_cast binaryGaussianSum_pos p.rank
  have ht0 : 0 ≤ rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  -- The rigidity error against `G_R`.
  have hX : 2 * rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) ≤
      (binaryGaussianSum p.rank : ℝ) * (4 / eulerProduct * (rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2))) := by
    have hs : 0 ≤ 2 * rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg ht0 _)
    calc
      _ ≤ 2 * rigidityBase p.rank *
            (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
            (2 * (binaryGaussianSum p.rank : ℝ) / eulerProduct) :=
        mul_le_mul_of_nonneg_left (two_pow_quadratic_le p.rank) hs
      _ = _ := by ring
  have hoc := hcan.trans (mul_le_mul_of_nonneg_left hX hw)
  refine (abs_add_sub_le_of_split hw hG
    (by exact_mod_cast criticalModelSubgroups_card_split p) hoc hfull (Nat.cast_nonneg _)
    (criticalNoncanonicalModelSubgroups_card_le p) hon0 hnon).trans (le_of_eq ?_)
  ring

/-- The classes of one critical profile are its class weight times `G_R`, up to the rigidity
error, the error of the full subgroups, and the noncanonical part. -/
theorem criticalProfileClasses_sub_le (R : ℕ) (p : CriticalProfile) (hp : p.rank = R)
    (a C : ℝ)
    (hfull : |(Nat.card (CriticalModelSubgroups p) : ℝ) / (binaryGaussianSum R : ℝ) - 1| ≤
      C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) + (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))))
    (hR : 2 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32))
    (ha : 72 * ((24 : ℝ) * R) ^ 256 ≤ (2 : ℝ) ^ a) :
    |(criticalProfileClasses p : ℝ) - (p.classWeight : ℝ) * binaryGaussianSum R| ≤
      (p.classWeight : ℝ) * binaryGaussianSum R *
        (4 / eulerProduct *
            (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
          C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
          (C + exceptionalGaussianConstant / eulerProduct + criticalNoncanonicalConstant R a) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  subst hp
  have hR1 : 1 ≤ p.rank := by omega
  have hcan := criticalCanonicalClasses_sub_le p (rigidity_le_one hR1 hP)
    (canonical_small_of_le hR1 hP)
  have hnon := criticalNoncanonicalClasses_le p a hR (rigidity_le_one hR1 hP)
    (noncanonical_small_of_le hR1 hP) ha
  unfold criticalProfileClasses
  rw [Nat.cast_add]
  exact profileClasses_sub_le_of_bounds p a C hfull (classWeight_nonneg p) hcan
    (Nat.cast_nonneg _) hnon

/-- The sum of errors bounded by weights times a common error and a profile error. -/
theorem sum_profile_error_le {s : Finset CriticalProfile} (o w D : CriticalProfile → ℝ)
    {G Z V : ℝ} (h : ∀ p ∈ s, |o p - w p * G| ≤ w p * G * (Z + V * D p)) :
    |∑ p ∈ s, o p - G * ∑ p ∈ s, w p| ≤
      G * Z * ∑ p ∈ s, w p + G * V * ∑ p ∈ s, w p * D p := by
  have hL : ∑ p ∈ s, o p - G * ∑ p ∈ s, w p = ∑ p ∈ s, (o p - w p * G) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hR : G * Z * ∑ p ∈ s, w p + G * V * ∑ p ∈ s, w p * D p =
      ∑ p ∈ s, w p * G * (Z + V * D p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hL, hR]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- The relative error from the absolute error. -/
theorem abs_div_sub_one_le {N G c Z V A v K : ℝ} (hG : 0 < G) (hc : 0 < c)
    (h : |N - G * c| ≤ G * Z * c + G * V * (A * v * c)) (hK : Z + V * (A * v) ≤ K) :
    |N / (G * c) - 1| ≤ K := by
  have hGc : 0 < G * c := mul_pos hG hc
  have hdiv : N / (G * c) - 1 = (N - G * c) / (G * c) := by
    rw [sub_div, div_self hGc.ne']
  rw [hdiv, abs_div, abs_of_pos hGc, div_le_iff₀ hGc]
  calc
    |N - G * c| ≤ G * Z * c + G * V * (A * v * c) := h
    _ = (Z + V * (A * v)) * (G * c) := by ring
    _ ≤ K * (G * c) := mul_le_mul_of_nonneg_right hK hGc.le

/-- The constant of the total relative error. -/
def evenCriticalClassConstant (A C : ℝ) : ℝ :=
  C + 4 / eulerProduct + A * (C + 2 * (exceptionalGaussianConstant / eulerProduct)) +
    8 * A / eulerProduct ^ 2 + 8 * A * halfLatticeGaussianSum / eulerProduct ^ 4

/-- The scalar bound of the total relative error. -/
theorem criticalClassError_le {R : ℕ} (hR : 25 ≤ R) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32)) :
    4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
        (C + exceptionalGaussianConstant / eulerProduct +
            criticalNoncanonicalConstant R (criticalClassParameter R)) *
          (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) ≤
      evenCriticalClassConstant A C * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  have hR1 : 1 ≤ R := by omega
  have hφ := euler_positive
  have hE : 0 < exceptionalGaussianConstant / eulerProduct :=
    div_pos exceptionalGaussianConstant_pos hφ
  have hH := halfLatticeGaussianSum_pos
  have h1 := mul_le_mul_of_nonneg_left (rigidity_error_le hR1 hP)
    (by positivity : (0 : ℝ) ≤ 4 / eulerProduct)
  have h2 := mul_le_mul_of_nonneg_left (rank_error_le hR1 hP) hC
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hv : (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hv
    (mul_nonneg hA (by linarith) : (0 : ℝ) ≤
      A * (C + 2 * (exceptionalGaussianConstant / eulerProduct)))
  have h4 := mul_le_mul_of_nonneg_left (rigidityBase_pow_error_le hR1 hP)
    (by positivity : (0 : ℝ) ≤ 8 * A / eulerProduct ^ 2)
  have h5 := mul_le_mul_of_nonneg_left (parameter_error_le hR)
    (by positivity : (0 : ℝ) ≤ 8 * A * halfLatticeGaussianSum / eulerProduct ^ 4)
  have heq : (C + exceptionalGaussianConstant / eulerProduct +
          criticalNoncanonicalConstant R (criticalClassParameter R)) *
        (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) =
      A * (C + 2 * (exceptionalGaussianConstant / eulerProduct)) *
          (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) +
        8 * A / eulerProduct ^ 2 * (rigidityBase R ^ 33 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) +
        8 * A * halfLatticeGaussianSum / eulerProduct ^ 4 *
          ((2 : ℝ) ^ ((criticalClassParameter R + 1) ^ 2 / 3) *
            (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) := by
    unfold criticalNoncanonicalConstant
    ring
  rw [heq]
  unfold evenCriticalClassConstant
  linarith [h1, h2, h3, h4, h5]

/-- The conjugacy classes of subgroups of `S_{2R}` with a critical profile of rank `R` number
`G_R c̃_R (1 + O(2^{-R/64}))`. -/
theorem evenCriticalClasses_relative_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      |(Nat.card (EvenCriticalClasses R) : ℝ) /
          ((binaryGaussianSum R : ℝ) * classCoefficient R) - 1| ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  obtain ⟨C, hC, N₁, -, hfull⟩ := criticalModelSubgroups_relative_error
  obtain ⟨A, hA, hcoef⟩ := perturbedClassCoefficient_le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rigidityBase_pow_le.and eventually_parameter_le)
  have hφ := euler_positive
  have hEGC := exceptionalGaussianConstant_pos
  have hH := halfLatticeGaussianSum_pos
  refine ⟨evenCriticalClassConstant A C, by unfold evenCriticalClassConstant; positivity,
    max (max N₁ N₂) 25, le_max_of_le_right (by norm_num), fun R hR ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₂ R hR₂
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hKn : 0 ≤ criticalNoncanonicalConstant R (criticalClassParameter R) := by
    unfold criticalNoncanonicalConstant
    have hB : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
    positivity
  have hsum := sum_profile_error_le (s := criticalProfiles R)
    (fun p ↦ (criticalProfileClasses p : ℝ)) (fun p ↦ (p.classWeight : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (binaryGaussianSum R : ℝ))
    (Z := 4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)))
    (V := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R)) fun p hp ↦ by
      have hpR := (mem_criticalProfiles R p).mp hp
      refine criticalProfileClasses_sub_le R p hpR (criticalClassParameter R) C ?_ (by omega)
        hP ha
      have h := hfull p (by rw [hpR]; exact hR₁)
      rw [hpR] at h
      exact h
  beta_reduce at hsum
  have hN : ∑ p ∈ criticalProfiles R, (criticalProfileClasses p : ℝ) =
      Nat.card (EvenCriticalClasses R) := by
    rw [evenCriticalClasses_card_eq, Nat.cast_sum]
  have hw : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) = classCoefficient R := rfl
  rw [hN, hw] at hsum
  have hV : (0 : ℝ) ≤ (binaryGaussianSum R : ℝ) *
      (C + exceptionalGaussianConstant / eulerProduct +
        criticalNoncanonicalConstant R (criticalClassParameter R)) := by
    positivity
  exact abs_div_sub_one_le hG (classCoefficient_pos R)
    (hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcoef R) hV)))
    (criticalClassError_le hR25 hA.le hC.le hP)

/-- The number of conjugacy classes of subgroups of `S_n`. -/
def subgroupClassCount (n : ℕ) : ℕ :=
  Nat.card (SubgroupConjClasses (Fin n))

instance subgroupConjClasses_finite (n : ℕ) : Finite (SubgroupConjClasses (Fin n)) := by
  haveI : Finite (Subgroup (Equiv.Perm (Fin n))) :=
    Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ (H : Set (Equiv.Perm (Fin n))))
      SetLike.coe_injective
  exact Quotient.finite _

theorem evenCriticalClasses_card_le (R : ℕ) :
    Nat.card (EvenCriticalClasses R) ≤ subgroupClassCount (2 * R) :=
  Finite.card_subtype_le _

/-- The even critical classes give the same lower bound for all conjugacy classes of subgroups
of `S_{2R}`. -/
theorem subgroupClassCount_even_lower :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ R : ℕ, N ≤ R →
      1 - K * (2 : ℝ) ^ (-(R : ℝ) / 64) ≤
        (subgroupClassCount (2 * R) : ℝ) / ((binaryGaussianSum R : ℝ) * classCoefficient R) := by
  obtain ⟨K, hK, N, hN, h⟩ := evenCriticalClasses_relative_error
  refine ⟨K, hK, N, hN, fun R hR ↦ ?_⟩
  have hl := (abs_le.mp (h R hR)).1
  have hc : (Nat.card (EvenCriticalClasses R) : ℝ) ≤ subgroupClassCount (2 * R) := by
    exact_mod_cast evenCriticalClasses_card_le R
  have hpos : 0 < (binaryGaussianSum R : ℝ) * classCoefficient R :=
    mul_pos (by exact_mod_cast binaryGaussianSum_pos R) (classCoefficient_pos R)
  have hd := div_le_div_of_nonneg_right hc hpos.le
  linarith

end SymmetricSubgroupAsymptotics
