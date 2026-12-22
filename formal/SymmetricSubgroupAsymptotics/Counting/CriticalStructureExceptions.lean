module

public import SymmetricSubgroupAsymptotics.Counting.CriticalStructureCounts
public import SymmetricSubgroupAsymptotics.Counting.KernelRankLimitLaw
public import SymmetricSubgroupAsymptotics.GroupTheory.OrbitOfLengthEight
public import SymmetricSubgroupAsymptotics.GroupTheory.WeightedCounting
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderTransfer

@[expose] public section

/-!
# Few canonical model subgroups lack the typical structure

Weight the profiles `p` of rank `r` by `w_p`, and the subspaces `U` of `F_2^r` uniformly. Then the
canonical model subgroup over `U` has the typical structure (`CriticalLiftTypical`) except with
probability `O(2^{-cr})` (`criticalLift_atypical_weight_le`).

By `card_lift_not_structured_le`, the subspaces with an atypical canonical model subgroup are
those of a profile without a block of `2^{1+4}_+`, those whose canonical model subgroup is not
full, a set of relative size `O(r^2 2^{-r/10})`, and at most `2^{c_2 + 2 v_4} g_{r-1}` more. The
weight `∑ w_p 2^{c_2} 4^{v_4}` is the coefficient of `x^r` in `exp(P(x) + x/2 + x^2/8)`, where
`P(x) = x/2 + x^2/6 + x^4/384`. At the saddle point `ρ`, with `ρ^2 ≤ √(96 r)`, it is at most
`c_r` times `O(r 2^{r/8})` (`abelianCoordinateCoefficient_ratio_le`), while
`g_{r-1}/g_r = O(2^{-r/2})`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter Module

namespace SymmetricSubgroupAsymptotics

/-- `∑ w_p 2^{c_2} 4^{v_4}` over the profiles of rank `r`. -/
def abelianCoordinateCoefficient (r : ℕ) : ℝ :=
  ∑ p ∈ criticalProfiles r, (p.weight : ℝ) * 2 ^ p.c2 * 4 ^ p.v4

theorem abelianCoordinateCoefficient_nonneg (r : ℕ) : 0 ≤ abelianCoordinateCoefficient r := by
  apply Finset.sum_nonneg
  intro p _
  have := profileWeight_nonneg_real p
  positivity

/-- The majorant `exp(P(x) + x/2 + x^2/8)` of `∑ w_p 2^{c_2} 4^{v_4} x^r`. -/
theorem abelianCoordinateCoefficient_mul_pow_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    abelianCoordinateCoefficient r * x ^ r ≤
      Real.exp (criticalPolynomial x + x / 2 + x ^ 2 / 8) := by
  have h := Complex.hasSum_re (weightedProfileSum_hasSum 2 4 1 (x : ℂ))
  have hterm : ∀ k : ℕ, (weightedProfileSum k 2 4 1 * (x : ℂ) ^ k).re =
      abelianCoordinateCoefficient k * x ^ k := by
    intro k
    have hw : weightedProfileSum k 2 4 1 = ((abelianCoordinateCoefficient k : ℝ) : ℂ) := by
      unfold weightedProfileSum abelianCoordinateCoefficient
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun p _ ↦ ?_)
      push_cast
      ring
    rw [hw, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hexp : (Complex.exp (weightPerturbation 2 4 1 (x : ℂ) +
      criticalComplexPolynomial (x : ℂ))).re =
      Real.exp (criticalPolynomial x + x / 2 + x ^ 2 / 8) := by
    have h1 : weightPerturbation 2 4 1 (x : ℂ) + criticalComplexPolynomial (x : ℂ) =
        ((criticalPolynomial x + x / 2 + x ^ 2 / 8 : ℝ) : ℂ) := by
      unfold weightPerturbation criticalComplexPolynomial criticalPolynomial
      push_cast
      ring
    rw [h1, ← Complex.ofReal_exp, Complex.ofReal_re]
  simp only [hterm, hexp] at h
  exact le_hasSum h r (fun k _ ↦
    mul_nonneg (abelianCoordinateCoefficient_nonneg k) (pow_nonneg hx k))

/-- `∑ w_p 2^{c_2} 4^{v_4}` is at most `c_r` times `O(r 2^{r/8})`. -/
theorem abelianCoordinateCoefficient_ratio_le :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      abelianCoordinateCoefficient r / criticalCoefficient r ≤
        8 * Real.pi * Real.exp 25 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((r : ℝ) / 8) := by
  obtain ⟨N, hN, hlow⟩ := criticalCoefficient_saddle_lower
  refine ⟨N, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le hN hr
  have hρ : 0 < saddleRadius r := saddleRadius_pos r hr0
  have hc : (0 : ℝ) < criticalCoefficient r := by exact_mod_cast criticalCoefficient_pos r
  have hpow : 0 < saddleRadius r ^ r := pow_pos hρ r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  have hsq96 := saddleRadius_sq_le_sqrt r hr0
  have hs96 : Real.sqrt (96 * r) / 4 ≤ (r : ℝ) / 16 + 24 := by
    have h0 := Real.sqrt_nonneg (96 * (r : ℝ))
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 96 * r by positivity)
    nlinarith [sq_nonneg (Real.sqrt (96 * (r : ℝ)) - 192)]
  have hexpo : saddleRadius r / 2 + saddleRadius r ^ 2 / 8 ≤ (r : ℝ) / 16 + 25 := by
    nlinarith [sq_nonneg (saddleRadius r - 2)]
  have hexp2 : Real.exp ((r : ℝ) / 16) ≤ (2 : ℝ) ^ ((r : ℝ) / 8) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9
    nlinarith
  have h8 : 0 < 8 * Real.pi * Real.sqrt r := by
    have := Real.sqrt_pos.mpr hrpos
    positivity
  have hC := hlow r hr
  rw [div_le_iff₀ h8] at hC
  have hkey : abelianCoordinateCoefficient r * saddleRadius r ^ r ≤
      (8 * Real.pi * Real.sqrt r * Real.exp ((r : ℝ) / 16 + 25) * criticalCoefficient r) *
        saddleRadius r ^ r := by
    calc abelianCoordinateCoefficient r * saddleRadius r ^ r
        ≤ Real.exp (criticalPolynomial (saddleRadius r) + saddleRadius r / 2 +
            saddleRadius r ^ 2 / 8) := abelianCoordinateCoefficient_mul_pow_le r hρ.le
      _ = Real.exp (criticalPolynomial (saddleRadius r)) *
            Real.exp (saddleRadius r / 2 + saddleRadius r ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ ((criticalCoefficient r : ℝ) * saddleRadius r ^ r * (8 * Real.pi * Real.sqrt r)) *
            Real.exp ((r : ℝ) / 16 + 25) :=
          mul_le_mul hC (Real.exp_le_exp.mpr hexpo) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hA := le_of_mul_le_mul_right hkey hpow
  rw [div_le_iff₀ hc]
  have hsqrt : Real.sqrt (r : ℝ) ≤ (r : ℝ) + 1 := by
    have h0 := Real.sqrt_nonneg (r : ℝ)
    have h1 := Real.sq_sqrt hrpos.le
    nlinarith [sq_nonneg (Real.sqrt (r : ℝ) - 1)]
  have hexp25 : Real.exp ((r : ℝ) / 16 + 25) ≤ Real.exp 25 * (2 : ℝ) ^ ((r : ℝ) / 8) := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
  refine hA.trans ?_
  have hπ : 0 ≤ 8 * Real.pi := by positivity
  calc 8 * Real.pi * Real.sqrt r * Real.exp ((r : ℝ) / 16 + 25) * criticalCoefficient r
      ≤ 8 * Real.pi * ((r : ℝ) + 1) * (Real.exp 25 * (2 : ℝ) ^ ((r : ℝ) / 8)) *
          criticalCoefficient r := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hπ) hexp25 (Real.exp_pos _).le
          (by positivity)
    _ = _ := by ring

/-- The bound on the atypical subspaces of one profile, in a form uniform in the profile. -/
theorem card_lift_atypical_le (p : CriticalProfile) (h22 : 22 ≤ p.rank)
    {e : ℝ} (he : (binarySubspaceCount p.rank : ℝ) -
        Nat.card (CriticalCanonicalModelSubgroups p) +
      (p.rank + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        ((1 + (2 : ℝ) ^ (-(p.rank : ℝ) / 10 + 11 / 5)) ^
          Fintype.card (CriticalProfileOccurrence p) - 1) * binarySubspaceCount p.rank ≤
      e * binarySubspaceCount p.rank) (he0 : 0 ≤ e) :
    (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} : ℝ) ≤
      e * binarySubspaceCount p.rank +
        (if p.e8 = 0 then (binarySubspaceCount p.rank : ℝ) else 0) +
        2 ^ p.c2 * 4 ^ p.v4 * binarySubspaceCount (p.rank - 1) := by
  have hG : (0 : ℝ) ≤ binarySubspaceCount p.rank := Nat.cast_nonneg _
  have hG' : (0 : ℝ) ≤ 2 ^ p.c2 * 4 ^ p.v4 * binarySubspaceCount (p.rank - 1) := by positivity
  by_cases h8 : p.e8 = 0
  · rw [if_pos h8]
    have hle : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ¬ CriticalLiftTypical p U} ≤ binarySubspaceCount p.rank := by
      unfold binarySubspaceCount
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    have : (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ¬ CriticalLiftTypical p U} : ℝ) ≤ binarySubspaceCount p.rank := by exact_mod_cast hle
    linarith [mul_nonneg he0 hG]
  · rw [if_neg h8, add_zero]
    have h := card_lift_not_structured_le p h8 h22
    have hpow : (2 : ℝ) ^ (p.c2 + 2 * p.v4) = 2 ^ p.c2 * 4 ^ p.v4 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow] at h
    linarith

/-- With the profiles weighted by `w_p` and the subspaces uniformly, the canonical model subgroup
has the typical structure except with probability `O(2^{-cr})`. -/
theorem criticalLift_atypical_weight_le :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} ≤
        K * (2 : ℝ) ^ (-c * R) * ((criticalCoefficient R : ℝ) * binarySubspaceCount R) := by
  obtain ⟨C₁, hC₁, N₁, -, hcan⟩ := criticalCanonicalModelSubgroups_relative_error
  obtain ⟨C₂, hC₂, N₂, -, hpred⟩ := binarySubspaceCount_predecessor_ratio
  obtain ⟨N₃, hN₃⟩ := noEightProfileCoefficient_ratio_le
  obtain ⟨N₄, hN₄⟩ := abelianCoordinateCoefficient_ratio_le
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨N₇, hN₇⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 20))
  obtain ⟨N₈, hN₈⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 3 / 8))
  set K₀ : ℝ := eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ) with hK₀def
  have hK₀ : 0 < K₀ := by
    have := euler_positive
    positivity
  refine ⟨1 / 40, C₁ + 4 * K₀ * (2 : ℝ) ^ (11 / 5 : ℝ) + 256 * Real.pi +
      16 * Real.pi * Real.exp 25 * C₂, by norm_num, by positivity,
    max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) (max (max N₇ N₈) 88)), fun R hR ↦ ?_⟩
  have hR1 : N₁ ≤ R := by omega
  have hR2 : N₂ ≤ R := by omega
  have hR3 : N₃ ≤ R := by omega
  have hR4 : N₄ ≤ R := by omega
  have hR5 : N₅ ≤ R := by omega
  have hR6 : N₆ ≤ R := by omega
  have hR7 : N₇ ≤ R := by omega
  have hR8 : N₈ ≤ R := by omega
  have hR88 : 88 ≤ R := by omega
  have hRr : (88 : ℝ) ≤ R := by exact_mod_cast hR88
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hcR : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hG' : (0 : ℝ) ≤ binarySubspaceCount (R - 1) := Nat.cast_nonneg _
  -- the exponentials
  set y : ℝ := (2 : ℝ) ^ (-(R : ℝ) / 10 + 11 / 5) with hy
  have hy0 : 0 ≤ y := by positivity
  have hsq : (R : ℝ) * ((R : ℝ) * (2 : ℝ) ^ (-(1 / 10) * (R : ℝ))) ≤
      (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hN₆ R hR6) hR0
    have h2 := hN₇ R hR7
    have e1 : (2 : ℝ) ^ (-(1 / 10 / 2) * (R : ℝ)) = (2 : ℝ) ^ (-(1 / 20) * (R : ℝ)) := by
      norm_num
    have e2 : (2 : ℝ) ^ (-(1 / 20 / 2) * (R : ℝ)) = (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
      norm_num
    rw [e1] at h1
    rw [e2] at h2
    linarith
  have hRy : (R : ℝ) * ((R : ℝ) * y) ≤ (2 : ℝ) ^ (11 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have hy' : y = (2 : ℝ) ^ (11 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 10) * (R : ℝ)) := by
      rw [hy, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [hy']
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (11 / 5 : ℝ))
    linarith
  have hsmall : (2 : ℝ) ^ (11 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add two_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hRy1 : (R : ℝ) * y ≤ 1 := by
    have h1 : (R : ℝ) * y ≤ (R : ℝ) * ((R : ℝ) * y) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ R by linarith)
        (by positivity : (0 : ℝ) ≤ (R : ℝ) * y)
      linarith
    linarith
  -- the uniform bound for each profile
  set e : ℝ := C₁ * R * (2 : ℝ) ^ (-(R : ℝ) / 2) + 4 * K₀ * (R * (R * y)) with he
  have he0 : 0 ≤ e := by positivity
  have hprofile : ∀ p ∈ criticalProfiles R,
      (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
        ¬ CriticalLiftTypical p U} : ℝ) ≤
        e * binarySubspaceCount R + (if p.e8 = 0 then (binarySubspaceCount R : ℝ) else 0) +
          2 ^ p.c2 * 4 ^ p.v4 * binarySubspaceCount (R - 1) := by
    intro p hp
    have hpR : p.rank = R := (mem_criticalProfiles R p).mp hp
    have h22 : 22 ≤ p.rank := by omega
    have hrel := hcan p (by omega)
    rw [hpR] at hrel
    refine (card_lift_atypical_le p h22 ?_ he0).trans (le_of_eq ?_)
    · rw [hpR, ← hK₀def, ← hy]
      have hocc : (Fintype.card (CriticalProfileOccurrence p) : ℝ) ≤ R := by
        have := criticalOccurrence_card_le_rank p
        rw [hpR] at this
        exact_mod_cast this
      have hpow := one_add_pow_sub_one_le hy0
        (m := Fintype.card (CriticalProfileOccurrence p))
        (le_trans (mul_le_mul_of_nonneg_right hocc hy0) hRy1)
      have hpow' : (1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1 ≤ 2 * (R * y) := by
        have := mul_le_mul_of_nonneg_right hocc hy0
        linarith
      have hcanon : (binarySubspaceCount R : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) ≤
          C₁ * R * (2 : ℝ) ^ (-(R : ℝ) / 2) * binarySubspaceCount R := by
        have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hrel).1 hG.le
        have h2 : (Nat.card (CriticalCanonicalModelSubgroups p) : ℝ) / binarySubspaceCount R *
            binarySubspaceCount R = Nat.card (CriticalCanonicalModelSubgroups p) := by
          field_simp
        rw [sub_mul, h2, one_mul] at h1
        linarith
      have hM : ((R : ℝ) + 1) * K₀ ≤ 2 * R * K₀ := by
        have := mul_le_mul_of_nonneg_right (show (R : ℝ) + 1 ≤ 2 * R by linarith) hK₀.le
        linarith
      have hpos1 : (0 : ℝ) ≤ (1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1 := by
        have : (1 : ℝ) ≤ (1 + y) ^ Fintype.card (CriticalProfileOccurrence p) :=
          one_le_pow₀ (by linarith)
        linarith
      have hterm : ((R : ℝ) + 1) * K₀ *
          ((1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1) * binarySubspaceCount R ≤
          4 * K₀ * (R * (R * y)) * binarySubspaceCount R := by
        have h1 : ((R : ℝ) + 1) * K₀ *
            ((1 + y) ^ Fintype.card (CriticalProfileOccurrence p) - 1) ≤
            (2 * R * K₀) * (2 * (R * y)) :=
          mul_le_mul hM hpow' hpos1 (by positivity)
        have := mul_le_mul_of_nonneg_right h1 hG.le
        linarith
      rw [he]
      linarith
    · rw [hpR]
  -- sum over the profiles
  have hsum : ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
      Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CriticalLiftTypical p U} ≤
      e * binarySubspaceCount R * criticalCoefficient R +
        binarySubspaceCount R * noEightProfileCoefficient R +
        abelianCoordinateCoefficient R * binarySubspaceCount (R - 1) := by
    calc _ ≤ ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          (e * binarySubspaceCount R + (if p.e8 = 0 then (binarySubspaceCount R : ℝ) else 0) +
            2 ^ p.c2 * 4 ^ p.v4 * binarySubspaceCount (R - 1)) :=
          Finset.sum_le_sum (fun p hp ↦
            mul_le_mul_of_nonneg_left (hprofile p hp) (profileWeight_nonneg_real p))
      _ = _ := by
          unfold noEightProfileCoefficient abelianCoordinateCoefficient
          rw [← profileWeight_sum_real, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          split_ifs <;> ring
  -- the three ratios
  have hnoEight := hN₃ R hR3
  rw [div_le_iff₀ hcR] at hnoEight
  have hab := hN₄ R hR4
  rw [div_le_iff₀ hcR] at hab
  have hpr := hpred R hR2
  rw [div_le_iff₀ hG] at hpr
  have hx1 : (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have h := hN₅ R hR5
    refine (le_of_eq (by rw [show -(R : ℝ) / 2 = -(1 / 2) * R by ring])).trans
      (h.trans (two_rpow_mono hR0 (by norm_num)))
  have hx2 : (2 : ℝ) ^ (-(R : ℝ) / 32) ≤ (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    rw [show -(R : ℝ) / 32 = -(1 / 32) * R by ring]
    exact two_rpow_mono hR0 (by norm_num)
  have hx3 : ((R : ℝ) + 1) * ((2 : ℝ) ^ ((R : ℝ) / 8) * (2 : ℝ) ^ (-(R : ℝ) / 2)) ≤
      2 * (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) := by
    have h1 : (2 : ℝ) ^ ((R : ℝ) / 8) * (2 : ℝ) ^ (-(R : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 / 8) * (R : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h1]
    have h2 := hN₈ R hR8
    have h3 : (2 : ℝ) ^ (-(3 / 8 / 2) * (R : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) :=
      two_rpow_mono hR0 (by norm_num)
    have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 8) * (R : ℝ)) := by positivity
    have h5 : (2 : ℝ) ^ (-(3 / 8) * (R : ℝ)) ≤ (R : ℝ) * (2 : ℝ) ^ (-(3 / 8) * (R : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ R by linarith) h4
      linarith
    linarith
  set z : ℝ := (2 : ℝ) ^ (-(1 / 40) * (R : ℝ)) with hz
  have hz0 : 0 ≤ z := by positivity
  have he' : e ≤ (C₁ + 4 * K₀ * (2 : ℝ) ^ (11 / 5 : ℝ)) * z := by
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hx1 hC₁.le
    have h2 := mul_le_mul_of_nonneg_left hRy (by positivity : (0 : ℝ) ≤ 4 * K₀)
    linarith
  have hA : abelianCoordinateCoefficient R * binarySubspaceCount (R - 1) ≤
      16 * Real.pi * Real.exp 25 * C₂ * z * (criticalCoefficient R * binarySubspaceCount R) := by
    have hA0 := abelianCoordinateCoefficient_nonneg R
    calc abelianCoordinateCoefficient R * binarySubspaceCount (R - 1)
        ≤ (8 * Real.pi * Real.exp 25 * ((R : ℝ) + 1) * (2 : ℝ) ^ ((R : ℝ) / 8) *
            criticalCoefficient R) *
          (C₂ * (2 : ℝ) ^ (-(R : ℝ) / 2) * binarySubspaceCount R) :=
          mul_le_mul hab hpr hG' (by positivity)
      _ = 8 * Real.pi * Real.exp 25 * C₂ *
            (((R : ℝ) + 1) * ((2 : ℝ) ^ ((R : ℝ) / 8) * (2 : ℝ) ^ (-(R : ℝ) / 2))) *
            (criticalCoefficient R * binarySubspaceCount R) := by ring
      _ ≤ 8 * Real.pi * Real.exp 25 * C₂ * (2 * z) *
            (criticalCoefficient R * binarySubspaceCount R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hx3 (by positivity)
      _ = _ := by ring
  have hN : binarySubspaceCount R * noEightProfileCoefficient R ≤
      256 * Real.pi * z * (criticalCoefficient R * binarySubspaceCount R) := by
    have h1 := mul_le_mul_of_nonneg_left hnoEight hG.le
    have h2 : (256 * Real.pi) * (2 : ℝ) ^ (-(R : ℝ) / 32) ≤ 256 * Real.pi * z :=
      mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hG.le hcR.le)
    linarith
  have hE : e * binarySubspaceCount R * criticalCoefficient R ≤
      (C₁ + 4 * K₀ * (2 : ℝ) ^ (11 / 5 : ℝ)) * z *
        (criticalCoefficient R * binarySubspaceCount R) := by
    have := mul_le_mul_of_nonneg_right he' (mul_nonneg hG.le hcR.le)
    linarith
  linarith

end SymmetricSubgroupAsymptotics
