module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalCanonicalClasses
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalProfileOrderRatio

@[expose] public section

/-!
# The class weights of critical profiles

The class weight of a critical profile is `2^R` times its labelled weight with the order factor
`2^t` (`classWeight_eq_orderProfileWeight`). So the sum of the class weights of the profiles of
rank `R`, the coefficient `c̃_R` of `x^R` in `exp(x + 7x^2/6 + x^4/12)`, is `2^R` times the
first order coefficient (`classCoefficient_eq`). The noncanonical factor
`2^{-(c_2/2 + v_4 + e_8)}` costs a factor `A 2^{-3R/16}` (`perturbedClassCoefficient_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open OrderMoments

theorem classWeight_eq_orderProfileWeight (p : CriticalProfile) :
    (p.classWeight : ℝ) = (2 : ℝ) ^ p.rank * orderProfileWeight 1 p := by
  unfold CriticalProfile.classWeight orderProfileWeight CriticalProfile.weight
    CriticalProfile.rank CriticalProfile.kernelRank
  push_cast
  have h24 : (24 : ℝ) ^ p.v4 = 4 ^ p.v4 * 6 ^ p.v4 := by rw [← mul_pow]; norm_num
  have h8 : (8 : ℝ) ^ p.d8 = 4 ^ p.d8 * 2 ^ p.d8 := by rw [← mul_pow]; norm_num
  have h384 : (384 : ℝ) ^ p.e8 = 16 ^ p.e8 * 2 ^ p.e8 * 12 ^ p.e8 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h2R : (2 : ℝ) ^ (p.c2 + 2 * p.v4 + 2 * p.d8 + 4 * p.e8) =
      2 ^ p.c2 * 4 ^ p.v4 * 4 ^ p.d8 * 16 ^ p.e8 := by
    rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    norm_num
  rw [h24, h8, h384, h2R, one_mul, pow_add]
  field_simp

/-- The sum of the class weights of the critical profiles of rank `R`. -/
def classCoefficient (R : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ)

theorem classCoefficient_eq (R : ℕ) :
    classCoefficient R = (2 : ℝ) ^ R * orderProfileCoefficient 1 R := by
  unfold classCoefficient orderProfileCoefficient
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [classWeight_eq_orderProfileWeight, (mem_criticalProfiles R p).mp hp]

theorem classCoefficient_pos (R : ℕ) : 0 < classCoefficient R := by
  rw [classCoefficient_eq, orderProfileCoefficient_eq]
  exact mul_pos (by positivity) (by exact_mod_cast weightedCriticalCoefficient_pos 1 R)

/-- The noncanonical profile factor costs a factor `A 2^{-3R/16}` against the class weights. -/
theorem perturbedClassCoefficient_le :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ,
      ∑ p ∈ criticalProfiles R,
          (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) ≤
        A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient R := by
  obtain ⟨A, hA, h⟩ := perturbedOrderCoefficient_le 1
  refine ⟨A, hA, fun R ↦ ?_⟩
  have hsum : ∑ p ∈ criticalProfiles R,
      (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) =
        (2 : ℝ) ^ R * perturbedOrderCoefficient 1 R := by
    unfold perturbedOrderCoefficient
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [classWeight_eq_orderProfileWeight, (mem_criticalProfiles R p).mp hp, mul_assoc]
  rw [hsum, classCoefficient_eq]
  calc
    _ ≤ (2 : ℝ) ^ R * (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * orderProfileCoefficient 1 R) :=
      mul_le_mul_of_nonneg_left (h R) (by positivity)
    _ = _ := by ring

end SymmetricSubgroupAsymptotics
