module

public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryNativeOrderRecurrence
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderFrontierClosure

@[expose] public section

/-!
# The binary order frontier estimate

The weighted form of `BinaryFrontierTransport`. The recurrence of `BinaryNativeOrderRecurrence`
is indexed by the half-degree `N`. Multiplied by the frontier coefficient, which is `1` in even
degree and at most `(1 + 3^s)(N+1)` in odd degree, it is a forward estimate for
`binaryFrontierOrderRatio` in the original degree (`nonempty_binaryFrontierEstimate`). The
polynomial coefficient costs half of the exponential rate, and the change from `N` to the
degree another half.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.BinaryOrderFrontierTransport

open OrderFrontierClosure RemainderOrderFrontier

/-- The coefficient of the binary error ratio in the binary frontier. -/
def coefficient (s n : ℕ) : ℝ :=
  if parity n = 0 then 1 else oddCoefficient s (halfDegree n)

theorem coefficient_nonneg (s n : ℕ) : 0 ≤ coefficient s n := by
  unfold coefficient
  split_ifs
  · exact zero_le_one
  · exact zero_le_one.trans (one_le_oddCoefficient _ _)

theorem coefficient_le (s n : ℕ) :
    coefficient s n ≤ (1 + 3 ^ s) * ((halfDegree n + 1 : ℕ) : ℝ) := by
  have h3 : (0 : ℝ) ≤ 3 ^ s := by positivity
  have hN : (0 : ℝ) ≤ (halfDegree n : ℝ) := Nat.cast_nonneg _
  unfold coefficient oddCoefficient
  push_cast
  split_ifs
  · nlinarith [mul_nonneg h3 hN]
  · nlinarith [mul_nonneg h3 hN]

def scalar (s n : ℕ) : ℝ :=
  coefficient s n * BinaryNativeOrderRecurrence.scalar s (halfDegree n)

def kernel (s n m : ℕ) : ℝ :=
  coefficient s n * BinaryNativeOrderRecurrence.kernel s (halfDegree n) m

theorem kernel_nonneg (s n m : ℕ) : 0 ≤ kernel s n m :=
  mul_nonneg (coefficient_nonneg s n) (BinaryNativeOrderRecurrence.kernel_nonneg _ _ _)

/-- The native kernel vanishes from `2N` on, so its sums up to the degree stop at `2N`. -/
theorem sum_range_eq (s n : ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ Finset.range n, BinaryNativeOrderRecurrence.kernel s (halfDegree n) m * a m) =
      ∑ m ∈ Finset.range (2 * halfDegree n),
        BinaryNativeOrderRecurrence.kernel s (halfDegree n) m * a m := by
  have hle : 2 * halfDegree n ≤ n := by unfold halfDegree; omega
  symm
  apply Finset.sum_subset (Finset.range_mono hle)
  intro m _ hm
  rw [BinaryNativeOrderRecurrence.kernel_forward s (by simpa using hm), zero_mul]

theorem recurrence (s n : ℕ) (hn : 2048 ≤ n) :
    binaryFrontierOrderRatio s n ≤
      scalar s n + ∑ m ∈ Finset.range n, kernel s n m * orderMomentRatio s m := by
  have hN : 1024 ≤ halfDegree n := by unfold halfDegree; omega
  have h := BinaryNativeOrderRecurrence.recurrence s (halfDegree n) hN
  rw [← sum_range_eq] at h
  calc
    binaryFrontierOrderRatio s n =
        coefficient s n * binaryErrorOrderRatio s (halfDegree n) := rfl
    _ ≤ coefficient s n * (BinaryNativeOrderRecurrence.scalar s (halfDegree n) +
          ∑ m ∈ Finset.range n,
            BinaryNativeOrderRecurrence.kernel s (halfDegree n) m * orderMomentRatio s m) :=
      mul_le_mul_of_nonneg_left h (coefficient_nonneg s n)
    _ = scalar s n + ∑ m ∈ Finset.range n, kernel s n m * orderMomentRatio s m := by
      rw [mul_add, Finset.mul_sum]
      simp only [scalar, kernel, mul_assoc]

/-- Half the rate in `N` is a quarter of the rate in the degree. -/
theorem halfDegree_decay_le (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (2 : ℝ) ^ (-(r / 2) * (halfDegree n : ℝ)) ≤
      (2 : ℝ) ^ (r / 4) * (2 : ℝ) ^ (-(r / 4) * (n : ℝ)) := by
  have hreal : (n : ℝ) ≤ 2 * (halfDegree n : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * halfDegree n + 1 by unfold halfDegree; omega)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith

/-- A polynomial factor times a decay at rate `r` in `N`, for `N` past the threshold of the
absorption lemma. -/
theorem coefficient_mul_le (s n : ℕ) {x r : ℝ} (hr : 0 < r)
    (hx : x ≤ (2 : ℝ) ^ (-r * (halfDegree n : ℝ)))
    (hpoly : ((halfDegree n + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-r * (halfDegree n : ℝ)) ≤
      ((1 + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(r / 2) * (halfDegree n : ℝ))) :
    coefficient s n * x ≤
      (2 * (1 + 3 ^ s) * (2 : ℝ) ^ (r / 4)) * (2 : ℝ) ^ (-(r / 4) * (n : ℝ)) := by
  have h3 : (0 : ℝ) ≤ 1 + 3 ^ s := by positivity
  have hpoly' : ((halfDegree n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-r * (halfDegree n : ℝ)) ≤
      2 * (2 : ℝ) ^ (-(r / 2) * (halfDegree n : ℝ)) := by
    simpa only [pow_one, Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat] using hpoly
  calc
    coefficient s n * x ≤ coefficient s n * (2 : ℝ) ^ (-r * (halfDegree n : ℝ)) :=
      mul_le_mul_of_nonneg_left hx (coefficient_nonneg s n)
    _ ≤ ((1 + 3 ^ s) * ((halfDegree n + 1 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-r * (halfDegree n : ℝ)) :=
      mul_le_mul_of_nonneg_right (coefficient_le s n) (by positivity)
    _ = (1 + 3 ^ s) * (((halfDegree n + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-r * (halfDegree n : ℝ))) := by ring
    _ ≤ (1 + 3 ^ s) * (2 * ((2 : ℝ) ^ (r / 4) * (2 : ℝ) ^ (-(r / 4) * (n : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ h3
      exact hpoly'.trans (mul_le_mul_of_nonneg_left (halfDegree_decay_le r hr n) (by norm_num))
    _ = _ := by ring

theorem nonempty_binaryFrontierEstimate (s : ℕ) :
    Nonempty (OrderForwardEstimate s (binaryFrontierOrderRatio s)) := by
  obtain ⟨C, κ, hC, hκ, hrow⟩ := BinaryNativeOrderRecurrence.kernel_decay s
  set r : ℝ := min κ S16PositiveResidualOrderEstimate.rate with hr_def
  have hr : 0 < r := lt_min hκ S16PositiveResidualOrderEstimate.rate_pos
  have hrκ : r ≤ κ := min_le_left _ _
  have hrρ : r ≤ S16PositiveResidualOrderEstimate.rate := min_le_right _ _
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (hrow.and ((BinaryNativeOrderRecurrence.eventually_scalar_le s).and
      ((eventually_shifted_natpow_mul_exponential_le 1 1 hr).and (eventually_ge_atTop 1024))))
  have hpow : ∀ t : ℝ, r ≤ t → ∀ N : ℕ,
      (2 : ℝ) ^ (-t * (N : ℝ)) ≤ (2 : ℝ) ^ (-r * (N : ℝ)) := by
    intro t ht N
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hhalf : ∀ n, 2 * N1 + 2 ≤ n → N1 ≤ halfDegree n := by
    intro n hn
    unfold halfDegree
    omega
  refine ⟨{
    scalar := scalar s
    kernel := kernel s
    threshold := 2 * N1 + 2
    rate := r / 4
    scalarConst := 2 * (1 + 3 ^ s) * (2 : ℝ) ^ (r / 4)
    rowConst := 2 * (1 + 3 ^ s) * (2 : ℝ) ^ (r / 4) * C
    rate_pos := by positivity
    scalarConst_pos := by positivity
    rowConst_nonneg := by positivity
    kernel_nonneg := fun n _ m _ => kernel_nonneg s n m
    recurrence := fun n hn => by
      have h := (hN1 (halfDegree n) (hhalf n hn)).2.2.2
      exact recurrence s n (by unfold halfDegree at h; omega)
    scalar_decay := fun n hn => by
      obtain ⟨_, hsc, hpoly, _⟩ := hN1 (halfDegree n) (hhalf n hn)
      exact coefficient_mul_le s n hr (hsc.trans (hpow _ hrρ _)) hpoly
    row_decay := fun n hn => by
      obtain ⟨hk, _, hpoly, _⟩ := hN1 (halfDegree n) (hhalf n hn)
      have hsum : (∑ m ∈ Finset.range n, kernel s n m) =
          coefficient s n *
            ∑ m ∈ Finset.range (2 * halfDegree n),
              BinaryNativeOrderRecurrence.kernel s (halfDegree n) m := by
        have h := sum_range_eq s n (fun _ => 1)
        simp only [mul_one] at h
        rw [← h, Finset.mul_sum]
        rfl
      have hk' : (∑ m ∈ Finset.range (2 * halfDegree n),
          BinaryNativeOrderRecurrence.kernel s (halfDegree n) m) / C ≤
          (2 : ℝ) ^ (-r * (halfDegree n : ℝ)) := by
        rw [div_le_iff₀ hC]
        calc _ ≤ C * (2 : ℝ) ^ (-κ * (halfDegree n : ℝ)) := hk
          _ ≤ C * (2 : ℝ) ^ (-r * (halfDegree n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hpow _ hrκ _) hC.le
          _ = _ := by ring
      have h := coefficient_mul_le s n hr hk' hpoly
      rw [hsum]
      calc
        _ = (coefficient s n * ((∑ m ∈ Finset.range (2 * halfDegree n),
              BinaryNativeOrderRecurrence.kernel s (halfDegree n) m) / C)) * C := by
          field_simp
        _ ≤ (2 * (1 + 3 ^ s) * (2 : ℝ) ^ (r / 4) * (2 : ℝ) ^ (-(r / 4) * (n : ℝ))) * C :=
          mul_le_mul_of_nonneg_right h hC.le
        _ = _ := by ring }⟩

end SymmetricSubgroupAsymptotics.OrderMoments.BinaryOrderFrontierTransport

end
