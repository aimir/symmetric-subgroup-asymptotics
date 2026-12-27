module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenWeightedClassMoment

@[expose] public section

/-!
# The class moments of the critical subgroups

Let `s` be fixed. The class sum of the critical subgroups `H` of `S_n` with weight `|H|^s` is the
class benchmark `B̃_s(n)` up to a relative error `O(2^{-n/128})`
(`criticalClassMoment_relative_error_weighted`).

For `n = 2R` this is `evenCriticalClassMoment_relative_error`. For `n = 2R + 1`, the classes come
from the critical profiles of rank `R` and from the profiles `p` of rank `R - 1` with an `S_3`
orbit (`oddCriticalClasses_orderSum`). The classes of the second kind are the orbits of the
subgroup `markerSymmetries p` on the model subgroups of `p` with one more `C_2` block. This
subgroup contains the symmetries with identity linear map, and these are the class weight of `p`
times its order (`markerIdentitySymmetries_div_card`). So the bounds of `WeightedCriticalClasses`
for subgroups of the symmetries apply (`markerProfileOrderClasses_sub_le`). The `S_3` orbit multiplies the order by 3, and
the weights sum to `c̃_R(s) + 3^s c̃_{R-1}(s)` (`oddCriticalClassMoment_relative_error`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance oddWeightedClassMomentPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module MulAction OrderMoments

/-! ### The marker symmetries with identity linear map -/

/-- The proportion of marker symmetries with identity linear map is the class weight of `p`. -/
theorem markerIdentitySymmetries_div_card (p : CriticalProfile) :
    ((subgroupIdentitySymmetries p.addC2 (markerSymmetries p)).card : ℝ) /
      Nat.card (markerSymmetries p) = p.classWeight := by
  have hk : (0 : ℝ) < (p.c2 : ℝ) + 1 := by positivity
  have hMA : (Nat.card (markerSymmetries p) : ℝ) * ((p.c2 : ℝ) + 1) =
      Nat.card (orbitProfileSymmetries criticalActionPoints p.addC2.multiplicity
        criticalActionSubgroup) := by
    exact_mod_cast markerSymmetries_card_mul p
  have hT : ((subgroupIdentitySymmetries p.addC2 (markerSymmetries p)).card : ℝ) =
      (identitySymmetries p.addC2).card := by
    exact_mod_cast subgroupIdentitySymmetries_card p.addC2 (markerSymmetries p)
      (mem_markerSymmetries_of_linear_eq p)
  rw [hT, ← classWeight_addC2_mul p, ← identitySymmetries_div_card p.addC2, ← hMA,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hk.ne']

/-! ### One profile with an `S_3` orbit -/

/-- The weighted sum over the marker classes of `p` is `w(p) 2^{st} G_R(s)` up to the relative
error `ε_s(R) + V 2^{-(c2/2 + v4 + e8)}`, where `R`, `t`, `c2`, `v4` and `e8` are those of `p`
with one more `C_2` block. -/
theorem markerProfileOrderClasses_sub_le (s : ℕ) (p : CriticalProfile) (a : ℝ)
    (hR : 2 ≤ p.addC2.rank) (ht : weightedRigidityBase s p.addC2.rank ≤ 1)
    (hcan : (p.addC2.rank : ℝ) * 12 * weightedRigidityBase s p.addC2.rank ^ ((1 : ℝ) / 4) ≤
      1 / 2)
    (hy : weightedLargeBase s p.addC2.rank ≤ 1)
    (hnon : (p.addC2.rank : ℝ) * 12 * Real.sqrt (weightedLargeBase s p.addC2.rank) ≤ 1 / 2)
    (ha : 72 * ((24 : ℝ) * p.addC2.rank) ^ 256 ≤ (2 : ℝ) ^ a) :
    |markerProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s) -
        (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.addC2.kernelRank) *
          (weightedGaussianSum s p.addC2.rank : ℝ)| ≤
      (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.addC2.kernelRank) *
          (weightedGaussianSum s p.addC2.rank : ℝ) *
        (weightedProfileError s p.addC2.rank +
          (noncanonicalOrderConstant s + 2 * scaledWeightedConstant s a) *
            (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8))) := by
  have hsplit := sum_subgroup_orbits_split (markerSymmetries p)
    (ProfileCanonical criticalBinaryQuotients)
    (orbitProfileFull_family_natural p.addC2.multiplicity criticalActionSubgroup)
    (profileCanonicalFull_natural criticalBinaryQuotients)
    (profileNoncanonicalFull_natural criticalBinaryQuotients)
    (isGroupInvariant_orderInvariant fun n ↦ (n : ℝ) ^ s)
  have hw := markerIdentitySymmetries_div_card p
  have hlo := subgroupCanonicalOrbits_orderSum_ge p.addC2 (markerSymmetries p) s
  have hhi := subgroupCanonicalOrbits_orderSum_le p.addC2 (markerSymmetries p)
    (mem_markerSymmetries_of_linear_eq p) s ht hcan
  have hOn := subgroupNoncanonicalOrbits_orderSum_le p.addC2 (markerSymmetries p)
    (mem_markerSymmetries_of_linear_eq p) s a hR ht hy hnon ha
  rw [hw] at hlo hhi hOn
  unfold markerProfileInvariantClasses
  rw [hsplit]
  exact profileOrderClasses_sub_le s p.addC2 a _ _ _ (classWeight_nonneg p) hR hlo hhi
    (finsum_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) s) hOn

/-! ### All profiles -/

/-- The marker classes weighted by `(3|K|)^s` are `3^s` times the marker classes weighted by
`|K|^s`. -/
theorem markerProfileInvariantClasses_three_mul (s : ℕ) (p : CriticalProfile) :
    markerProfileInvariantClasses p (orderInvariant fun n ↦ ((3 * n : ℕ) : ℝ) ^ s) =
      (3 : ℝ) ^ s * markerProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s) := by
  unfold markerProfileInvariantClasses
  rw [mul_finsum]
  refine finsum_congr fun q ↦ ?_
  unfold orderInvariant
  push_cast
  ring

/-- The weighted class sum of the critical subgroups of `S_{2R+1}` is the sum over the profiles
of rank `R` plus `3^s` times the sum over the marker classes of the profiles of rank `R - 1`. -/
theorem criticalClassMoment_odd_eq (s R : ℕ) (hR : 0 < R) :
    criticalClassMoment s (2 * R + 1) =
      ∑ p ∈ criticalProfiles R,
          criticalProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s) +
        (3 : ℝ) ^ s * ∑ p ∈ criticalProfiles (R - 1),
          markerProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s) := by
  have h3 : criticalClassMoment s (2 * R + 1) =
      ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R + 1))) // IsCriticalSubgroup (2 * R + 1) H},
        classTerm 0 H.1 * orderInvariant (fun n ↦ (n : ℝ) ^ s) H.1 := by
    unfold criticalClassMoment
    refine finsum_congr fun H ↦ ?_
    unfold classTerm orderInvariant
    beta_reduce
    ring
  rw [h3, criticalClassInvariantSum_odd R (isGroupInvariant_orderInvariant fun n ↦ (n : ℝ) ^ s),
    oddCriticalClasses_orderSum R hR, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ markerProfileInvariantClasses_three_mul s p

/-- `∑_p w(p) 2^{st} = c̃_R(s)`, with the kernel rank of `p` with one more `C_2` block. -/
theorem sum_marker_classWeight_mul_two_pow (s R : ℕ) :
    ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.addC2.kernelRank) =
      (classCriticalCoefficient s R : ℝ) :=
  sum_classWeight_mul_two_pow s R

/-- The factor `2^{-(c2/2 + v4 + e8)}` of `p` with one more `C_2` block costs `O(2^{-3R/16})` in
the sum. -/
theorem sum_marker_classWeight_perturbed_le (s R : ℕ) {A : ℝ}
    (h : perturbedOrderCoefficient (s + 1) R ≤
      A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * orderProfileCoefficient (s + 1) R) :
    ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.addC2.kernelRank) *
        (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)) ≤
      A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s R : ℝ) := by
  refine le_trans (Finset.sum_le_sum fun p _ ↦ ?_) (sum_classWeight_perturbed_le s R h)
  have hw : 0 ≤ (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) :=
    mul_nonneg (classWeight_nonneg p) (pow_nonneg (by norm_num) _)
  refine mul_le_mul_of_nonneg_left ?_ hw
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have e1 : p.addC2.c2 = p.c2 + 1 := rfl
  have e2 : p.addC2.v4 = p.v4 := rfl
  have e3 : p.addC2.e8 = p.e8 := rfl
  rw [e1, e2, e3]
  push_cast
  linarith

/-- The relative error of a profile sum plus `c` times a second profile sum. -/
theorem relative_error_of_two_profile_sums {M₁ M₂ G C₁ C₂ c Z V S₁ S₂ A δ ε K₁ K₂ : ℝ}
    (hG : 0 < G) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hc : 0 ≤ c) (hV : 0 ≤ V)
    (h₁ : |M₁ - C₁ * G| ≤ G * Z * C₁ + G * V * S₁)
    (h₂ : |M₂ - C₂ * G| ≤ G * Z * C₂ + G * V * S₂)
    (hS₁ : S₁ ≤ A * δ * C₁) (hS₂ : S₂ ≤ A * δ * C₂)
    (hZ : Z ≤ K₁ * ε) (hVA : V * (A * δ) ≤ K₂ * ε) :
    |(M₁ + c * M₂) / (G * (C₁ + c * C₂)) - 1| ≤ (K₁ + K₂) * ε := by
  have hC : 0 < C₁ + c * C₂ := add_pos_of_pos_of_nonneg hC₁ (mul_nonneg hc hC₂)
  have hsum : |M₁ + c * M₂ - (C₁ + c * C₂) * G| ≤
      G * Z * (C₁ + c * C₂) + G * V * (S₁ + c * S₂) := by
    have e : M₁ + c * M₂ - (C₁ + c * C₂) * G = (M₁ - C₁ * G) + c * (M₂ - C₂ * G) := by ring
    rw [e]
    have h₂' : |c * (M₂ - C₂ * G)| ≤ c * (G * Z * C₂ + G * V * S₂) := by
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left h₂ hc
    calc
      _ ≤ |M₁ - C₁ * G| + |c * (M₂ - C₂ * G)| := abs_add_le _ _
      _ ≤ (G * Z * C₁ + G * V * S₁) + c * (G * Z * C₂ + G * V * S₂) := add_le_add h₁ h₂'
      _ = _ := by ring
  have hS : S₁ + c * S₂ ≤ A * δ * (C₁ + c * C₂) := by
    have h := mul_le_mul_of_nonneg_left hS₂ hc
    calc
      _ ≤ A * δ * C₁ + c * (A * δ * C₂) := add_le_add hS₁ h
      _ = _ := by ring
  exact relative_error_of_profile_sum hG hC hV hsum hS hZ hVA

theorem classBenchmark_odd (s R : ℕ) (hR : 0 < R) :
    classBenchmark s (2 * R + 1) =
      (weightedGaussianSum s R : ℝ) * ((classCriticalCoefficient s R : ℝ) +
        (3 : ℝ) ^ s * (classCriticalCoefficient s (R - 1) : ℝ)) := by
  have hm : halfDegree (2 * R + 1) = R := by unfold halfDegree; omega
  have hp : parity (2 * R + 1) = 1 := by unfold parity; omega
  unfold classBenchmark
  rw [hm, hp]
  congr 1
  simp [classParityCoefficient, hR]

/-- The class sum of the critical subgroups of `S_{2R+1}` with weight `|H|^s` is
`G_R(s) (c̃_R(s) + 3^s c̃_{R-1}(s)) (1 + O(2^{-R/64}))`. -/
theorem oddCriticalClassMoment_relative_error (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      |criticalClassMoment s (2 * R + 1) /
          ((weightedGaussianSum s R : ℝ) * ((classCriticalCoefficient s R : ℝ) +
            (3 : ℝ) ^ s * (classCriticalCoefficient s (R - 1) : ℝ))) - 1| ≤
        K * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
  obtain ⟨A, hA, hcoef⟩ := perturbedOrderCoefficient_le (s + 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_weightedRigidity_pow_le s).and eventually_parameter_le)
  have hφ := euler_positive
  have hH := halfLatticeGaussianSum_pos
  have hc : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hnc := noncanonicalOrderConstant_pos s
  have hA2 : (0 : ℝ) < 2 * A := by linarith
  have hK₁ : 0 < weightedProfileConstant s := by
    unfold weightedProfileConstant
    have := canonicalOrderConstant_pos s
    have : 0 < 2 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct :=
      div_pos (by linarith) hφ
    have : 0 < 4 * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 2 :=
      div_pos (by linarith) (pow_pos hφ 2)
    linarith
  have hK₂0 : 0 ≤ 8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
      eulerProduct ^ 4 * (2 * A) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) hc.le)
      (pow_nonneg hφ.le 4)) hA2.le
  refine ⟨weightedProfileConstant s + (noncanonicalOrderConstant s * (2 * A) +
      8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
        eulerProduct ^ 4 * (2 * A)),
    by linarith [mul_pos hnc hA2], max N₁ 25, fun R hR ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₁ R hR₁
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have ht := weightedRigidityBase_le_one hR1 hP
  have hcan := weighted_canonical_small hR1 hP
  have hy := weightedLargeBase_le_one hR1 hP
  have hnon := weighted_noncanonical_small hR1 hP
  have hG : (0 : ℝ) < weightedGaussianSum s R := by exact_mod_cast weightedGaussianSum_pos s R
  have hC₁ : (0 : ℝ) < classCriticalCoefficient s R := by
    exact_mod_cast classCriticalCoefficient_pos s R
  have hC₂ : (0 : ℝ) ≤ classCriticalCoefficient s (R - 1) := by
    exact_mod_cast classCriticalCoefficient_nonneg s (R - 1)
  have hV : 0 ≤ noncanonicalOrderConstant s +
      2 * scaledWeightedConstant s (criticalClassParameter R) := by
    have := scaledWeightedConstant_nonneg s (criticalClassParameter R)
    linarith
  -- The profiles of rank `R`.
  have hsum₁ := sum_profile_weighted_error_le (s := criticalProfiles R)
    (fun p ↦ criticalProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s))
    (fun p ↦ (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank))
    (fun _ ↦ (weightedGaussianSum s R : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (weightedGaussianSum s R : ℝ))
    (Z := weightedProfileError s R)
    (V := noncanonicalOrderConstant s + 2 * scaledWeightedConstant s (criticalClassParameter R))
    (B := 1) fun p hp ↦ by
      have hpR := (mem_criticalProfiles R p).mp hp
      have h := criticalProfileOrderClasses_sub_le s p (criticalClassParameter R)
        (by rw [hpR]; exact hR2) (by rw [hpR]; exact ht) (by rw [hpR]; exact hcan)
        (by rw [hpR]; exact hy) (by rw [hpR]; exact hnon) (by rw [hpR]; exact ha)
      rw [hpR] at h
      rw [one_mul]
      exact h
  beta_reduce at hsum₁
  rw [← Finset.sum_mul, sum_classWeight_mul_two_pow, one_mul] at hsum₁
  -- The profiles of rank `R - 1` with an `S_3` orbit.
  have hsum₂ := sum_profile_weighted_error_le (s := criticalProfiles (R - 1))
    (fun p ↦ markerProfileInvariantClasses p (orderInvariant fun n ↦ (n : ℝ) ^ s))
    (fun p ↦ (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.addC2.kernelRank))
    (fun _ ↦ (weightedGaussianSum s R : ℝ))
    (fun p ↦ (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)))
    (G := (weightedGaussianSum s R : ℝ))
    (Z := weightedProfileError s R)
    (V := noncanonicalOrderConstant s + 2 * scaledWeightedConstant s (criticalClassParameter R))
    (B := 1) fun p hp ↦ by
      have hpR : p.addC2.rank = R := by
        rw [CriticalProfile.addC2_rank, (mem_criticalProfiles (R - 1) p).mp hp]
        omega
      have h := markerProfileOrderClasses_sub_le s p (criticalClassParameter R)
        (by rw [hpR]; exact hR2) (by rw [hpR]; exact ht) (by rw [hpR]; exact hcan)
        (by rw [hpR]; exact hy) (by rw [hpR]; exact hnon) (by rw [hpR]; exact ha)
      rw [hpR] at h
      rw [one_mul]
      exact h
  beta_reduce at hsum₂
  rw [← Finset.sum_mul, sum_marker_classWeight_mul_two_pow, one_mul] at hsum₂
  -- The perturbed sums.
  have hδ : (2 : ℝ) ^ (-(3 * ((R - 1 : ℕ) : ℝ)) / 16) ≤ 2 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := by
    have e : (2 : ℝ) * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) =
        (2 : ℝ) ^ (1 + -(3 * (R : ℝ)) / 16) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub hR1, Nat.cast_one]
    linarith
  have hS₁ : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank) *
        (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤
      2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s R : ℝ) := by
    have h1 := sum_classWeight_perturbed_le s R (hcoef R)
    have h0 : 0 ≤ A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s R : ℝ) :=
      mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by norm_num) _)) hC₁.le
    calc
      _ ≤ A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s R : ℝ) := h1
      _ ≤ 2 * (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s R : ℝ)) := by
        linarith only [h0]
      _ = _ := by ring
  have hS₂ : ∑ p ∈ criticalProfiles (R - 1),
        (p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.addC2.kernelRank) *
          (2 : ℝ) ^ (-((p.addC2.c2 : ℝ) / 2 + p.addC2.v4 + p.addC2.e8)) ≤
      2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * (classCriticalCoefficient s (R - 1) : ℝ) := by
    have h1 := sum_marker_classWeight_perturbed_le s (R - 1) (hcoef (R - 1))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hA.le) hC₂
    calc
      _ ≤ _ := h1
      _ ≤ A * (2 * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) * (classCriticalCoefficient s (R - 1) : ℝ) :=
        h2
      _ = _ := by ring
  have h316 : (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) ≤ (2 : ℝ) ^ (-(R : ℝ) / 64) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    linarith
  have hpar := parameter_error_le hR25
  have hVA : (noncanonicalOrderConstant s +
        2 * scaledWeightedConstant s (criticalClassParameter R)) *
        (2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) ≤
      (noncanonicalOrderConstant s * (2 * A) +
        8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
          eulerProduct ^ 4 * (2 * A)) * (2 : ℝ) ^ (-(R : ℝ) / 64) := by
    have e : (noncanonicalOrderConstant s +
          2 * scaledWeightedConstant s (criticalClassParameter R)) *
          (2 * A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) =
        noncanonicalOrderConstant s * (2 * A) * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) +
          8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
            eulerProduct ^ 4 * (2 * A) *
            ((2 : ℝ) ^ ((criticalClassParameter R + 1) ^ 2 / 3) *
              (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16)) := by
      unfold scaledWeightedConstant
      ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left h316 (mul_nonneg hnc.le hA2.le)
    have h2 := mul_le_mul_of_nonneg_left hpar hK₂0
    calc
      _ ≤ noncanonicalOrderConstant s * (2 * A) * (2 : ℝ) ^ (-(R : ℝ) / 64) +
          8 * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
            eulerProduct ^ 4 * (2 * A) * (2 : ℝ) ^ (-(R : ℝ) / 64) := add_le_add h1 h2
      _ = _ := by ring
  rw [criticalClassMoment_odd_eq s R (by omega)]
  exact relative_error_of_two_profile_sums hG hC₁ hC₂ (pow_nonneg (by norm_num) s) hV hsum₁
    hsum₂ hS₁ hS₂ (weightedProfileError_le hR1 hP) hVA

/-- The class sum of the critical subgroups of `S_n` with weight `|H|^s` is the class benchmark
up to a relative error `O(2^{-n/128})`. -/
theorem criticalClassMoment_relative_error_weighted (s : ℕ) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      |criticalClassMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-a * (n : ℝ)) := by
  obtain ⟨K₁, hK₁, N₁, h₁⟩ := evenCriticalClassMoment_relative_error s
  obtain ⟨K₂, hK₂, N₂, h₂⟩ := oddCriticalClassMoment_relative_error s
  refine ⟨2 * max K₁ K₂, 1 / 128, by positivity, by norm_num, 2 * (N₁ + N₂) + 2, ?_⟩
  intro n hn
  obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hR₁ : N₁ ≤ R := by omega
    have h := h₁ R hR₁
    unfold criticalClassMomentRatio
    rw [classBenchmark_even]
    calc
      _ ≤ K₁ * (2 : ℝ) ^ (-(R : ℝ) / 64) := h
      _ ≤ max K₁ K₂ * (2 * (2 : ℝ) ^ (-(1 / 128 : ℝ) * ((2 * R : ℕ) : ℝ))) :=
        mul_le_mul (le_max_left _ _) (two_rpow_half_le R (2 * R) (by omega)) (by positivity)
          (by positivity)
      _ = _ := by ring
  · have hR₂ : N₂ ≤ R := by omega
    have hR : 0 < R := by omega
    have h := h₂ R hR₂
    unfold criticalClassMomentRatio
    rw [classBenchmark_odd s R hR]
    calc
      _ ≤ K₂ * (2 : ℝ) ^ (-(R : ℝ) / 64) := h
      _ ≤ max K₁ K₂ * (2 * (2 : ℝ) ^ (-(1 / 128 : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) :=
        mul_le_mul (le_max_right _ _) (two_rpow_half_le R (2 * R + 1) le_rfl) (by positivity)
          (by positivity)
      _ = _ := by ring

end SymmetricSubgroupAsymptotics
