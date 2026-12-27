module

public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentMainTerms
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentAssembly
public import SymmetricSubgroupAsymptotics.GroupTheory.OrderStatistics

@[expose] public section

/-!
# The mean and variance of the order of a random subgroup

Let `G` be a uniform random subgroup of `S_n` and `n = 2m + ε` with `ε ∈ {0, 1}`. With
`θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`,
* `E|G| = (1 + O(n^{-1/4})) (θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4}
  exp((7/√2 - 4)√(m/6) + ((2^{-1/4} - 1)/2)(96m)^{1/4} - 17/24) (3·2^{-1/4})^ε`,
* `Var(|G|) = (1 + O(n^{-1/4})) 2^{(3m+2)/2}
  exp((5/2)√(m/6) + ((2^{-1/2} - 1)/2)(96m)^{1/4} - 35/16) (9·2^{-1/2})^ε`.

Both follow from the weighted analog of T1 (`WeightedT1`): `E|G| = M_1/M_0` and
`Var(|G|) = M_2/M_0 - (M_1/M_0)²`, where `M_s = ∑_{H ≤ S_n} |H|^s = (1 + O(2^{-cn})) B_s(n)`, and
`log(B_s(n)/B_0(n))` is expanded in `OrderMomentMainTerms`. In the variance, `(M_1/M_0)²` is
`exp(-(21/2 - 7√2)√(m/6) + O(m^{1/4}))` times the main term.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The weighted analog of T1: for every `s`, `∑_{H ≤ S_n} |H|^s = (1 + O(2^{-cn})) B_s(n)`. -/
def WeightedT1 : Prop :=
  ∀ s : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
    |orderMoment s n / weightedBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ))

theorem orderMoment_zero (n : ℕ) : orderMoment 0 n = subgroupCount n := by
  haveI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold orderMoment subgroupCount
  simp only [pow_zero]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

theorem orderMoment_one (n : ℕ) :
    orderMoment 1 n = ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ) := by
  simp only [orderMoment, pow_one]

/-! ### Elementary estimates -/

/-- `|(1+a)(1+b)/(1+d) - 1| ≤ 8η` if `|a|, |b|, |d| ≤ η ≤ 1/2`. -/
theorem ratio_error {a b d η : ℝ} (hη : η ≤ 1 / 2) (ha : |a| ≤ η) (hb : |b| ≤ η)
    (hd : |d| ≤ η) : |(1 + a) * (1 + b) / (1 + d) - 1| ≤ 8 * η := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  have hη0 : 0 ≤ η := (abs_nonneg a).trans ha
  have h1d : 1 / 2 ≤ 1 + d := by linarith
  have h1d0 : 0 < 1 + d := by linarith
  have hab : |a * b| ≤ η * η := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hη0
  have hab' := abs_le.mp hab
  have hηη : η * η ≤ η / 2 := by nlinarith
  have h4 : 4 * η ≤ 8 * η * (1 + d) := by nlinarith
  rw [div_sub_one h1d0.ne', abs_div, abs_of_pos h1d0, div_le_iff₀ h1d0]
  rw [abs_le]
  constructor <;> nlinarith

/-- `exp(K + βw - 2αw²) ≤ 1/w` if `K + βw ≤ αw²` and `αw ≥ 1`. -/
theorem exp_quadratic_le {K β α w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (h1 : K + β * w ≤ α * w ^ 2) (h2 : 1 ≤ α * w) :
    Real.exp (K + β * w - 2 * α * w ^ 2) ≤ 1 / w := by
  have hexp := Real.add_one_le_exp (α * w ^ 2)
  have hw2 : w ≤ α * w ^ 2 := by nlinarith
  calc Real.exp (K + β * w - 2 * α * w ^ 2) ≤ Real.exp (-(α * w ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp (α * w ^ 2) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / w := one_div_le_one_div_of_le hw (by linarith)

/-- `2 meanLogMain ε m - varianceLogMain ε m ≤ K + βw - (21/2 - 2·7/√2)√(m/6)`, with
`w = (96m)^{1/4}`. -/
theorem two_meanLogMain_sub_varianceLogMain_le (ε m : ℕ) (hε : ε ≤ 1) :
    2 * meanLogMain ε m - varianceLogMain ε m ≤
      (2 * |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| + 1 +
          |2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) -
            Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))|) +
        (((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) - ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2) *
          (96 * (m : ℝ)) ^ (1 / 4 : ℝ) -
        (21 / 2 - 2 * (7 / Real.sqrt 2)) * Real.sqrt ((m : ℝ) / 6) := by
  have h1 : (-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0) ≤
      |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| := by
    refine (le_abs_self ((-1 : ℝ) ^ m * Real.log (binaryTheta (1 / 2) / binaryTheta 0))).trans
      (le_of_eq ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hε' : (ε : ℝ) * (2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) -
        Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))) ≤
      |2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) - Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))| := by
    rcases Nat.lt_or_ge ε 1 with h | h
    · have : ε = 0 := by omega
      subst this
      simp
    · have : ε = 1 := by omega
      subst this
      simpa using le_abs_self (2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) -
        Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold meanLogMain varianceLogMain
  linarith [h1, hε', hlog2]

/-- `θ_{1/2}/θ_0` with the sums written out. -/
theorem theta_ratio_eq :
    (∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) / (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2))) =
      binaryTheta (1 / 2) / binaryTheta 0 := by
  rw [binaryTheta_zero]
  rfl

theorem orderMeanMain_eq (n : ℕ) :
    ((∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) /
          (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2)))) ^ ((-1 : ℝ) ^ (n / 2)) *
        (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4) *
        Real.exp ((7 / Real.sqrt 2 - 4) * Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) +
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) / 2 * (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
            17 / 24) *
        (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n % 2) =
      Real.exp (meanLogMain (n % 2) (n / 2)) := by
  have hr : 0 < binaryTheta (1 / 2) / binaryTheta 0 :=
    div_pos binaryTheta_half_pos binaryTheta_zero_pos
  have h3 : (0 : ℝ) < 3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  rw [theta_ratio_eq, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_log h3, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold meanLogMain
  ring

theorem orderVarianceMain_eq (n : ℕ) :
    (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2) *
        Real.exp (5 / 2 * Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) +
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 * (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
            35 / 16) *
        (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n % 2) =
      Real.exp (varianceLogMain (n % 2) (n / 2)) := by
  have h9 : (0 : ℝ) < 9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log h9, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold varianceLogMain
  ring

/-! ### The moments relative to the benchmarks -/

/-- Eventually `M_s(n) = B_s(n)(1 + δ)` with `|δ| ≤ n^{-1/4}`. -/
theorem eventually_orderMoment_eq (hT : WeightedT1) (s : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ δ : ℝ, |δ| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      orderMoment s n = weightedBenchmark s n * (1 + δ) := by
  obtain ⟨c, A, hc, hA, N₀, h⟩ := hT s
  obtain ⟨E, hE⟩ := eventually_pow_mul_exp_le hc 1
  refine ⟨N₀ + E + ⌈A⌉₊, ?_⟩
  intro n hn
  refine ⟨orderMoment s n / weightedBenchmark s n - 1, ?_, ?_⟩
  · have hAn : A ≤ (n : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast (by omega : ⌈A⌉₊ ≤ n))
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by positivity
    calc _ ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) := h n (by omega)
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ)) := mul_le_mul_of_nonneg_right hAn h2
      _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by simpa using hE n (by omega)
  · have hB := weightedBenchmark_pos s n
    field_simp
    ring

/-- Eventually `B_s(n)/B_0(n) = exp(main)(1 + a)` with `|a| ≤ 2|K| n^{-1/4}`. -/
theorem eventually_ratio_eq {s : ℕ} {L : ℕ → ℝ}
    (h : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (weightedBenchmark s n / weightedBenchmark 0 n) - L n| ≤
        K * (n : ℝ) ^ (-(1 / 4 : ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ a : ℝ, |a| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      weightedBenchmark s n / weightedBenchmark 0 n = Real.exp (L n) * (1 + a) := by
  obtain ⟨K, N, hK⟩ := h
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nt, hNt⟩ := eventually_atTop.mp
    (ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (|K| + 1))))
  refine ⟨2 * |K|, by positivity, N + Nt, ?_⟩
  intro n hn
  set t := (n : ℝ) ^ (-(1 / 4 : ℝ)) with htdef
  have ht0 : 0 ≤ t := by positivity
  have htK : t ≤ 1 / (|K| + 1) := hNt n (by omega)
  have hx : |Real.log (weightedBenchmark s n / weightedBenchmark 0 n) - L n| ≤ |K| * t :=
    (hK n (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) ht0)
  have hKt : |K| * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htK
    nlinarith [abs_nonneg K]
  refine ⟨Real.exp (Real.log (weightedBenchmark s n / weightedBenchmark 0 n) - L n) - 1, ?_, ?_⟩
  · calc _ ≤ 2 * |Real.log (weightedBenchmark s n / weightedBenchmark 0 n) - L n| :=
          Real.abs_exp_sub_one_le (hx.trans hKt)
      _ ≤ 2 * |K| * t := by linarith
  · have hB := div_pos (weightedBenchmark_pos s n) (weightedBenchmark_pos 0 n)
    rw [add_sub_cancel, ← Real.exp_add, add_sub_cancel, Real.exp_log hB]

/-- `n^{-1/4} → 0`. -/
theorem eventually_rpow_neg_quarter_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp (ht.eventually (ge_mem_nhds hε))

/-! ### The mean -/

/-- The mean of `|G|` for a uniform random subgroup `G` of `S_n`, from the weighted T1. -/
theorem orderMean_of_weightedT1 (hT : WeightedT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ)) / subgroupCount n /
          (((∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) /
              (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2)))) ^ ((-1 : ℝ) ^ (n / 2)) *
            (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4) *
            Real.exp ((7 / Real.sqrt 2 - 4) * Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) +
              ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) / 2 * (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                17 / 24) *
            (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K, hK, NK, hR⟩ := eventually_ratio_eq log_weightedBenchmark_ratio_one
  obtain ⟨N0, h0⟩ := eventually_orderMoment_eq hT 0
  obtain ⟨N1, h1⟩ := eventually_orderMoment_eq hT 1
  obtain ⟨Nt, hNt⟩ := eventually_rpow_neg_quarter_le (by positivity : (0 : ℝ) < 1 / (2 * (K + 1)))
  refine ⟨8 * (K + 1), by positivity, NK + N0 + N1 + Nt, ?_⟩
  intro n hn
  rw [orderMeanMain_eq, ← orderMoment_one, ← orderMoment_zero]
  set t := (n : ℝ) ^ (-(1 / 4 : ℝ)) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hηt : (K + 1) * t ≤ 1 / 2 := by
    have := hNt n (by omega)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨a, ha, hBa⟩ := hR n (by omega)
  obtain ⟨d, hd, hMd⟩ := h0 n (by omega)
  obtain ⟨b, hb, hMb⟩ := h1 n (by omega)
  have hB0 := weightedBenchmark_pos 0 n
  have hd' := abs_le.mp hd
  have htK : t ≤ (K + 1) * t := le_mul_of_one_le_left ht0 (by linarith)
  have hd1 : 0 < 1 + d := by linarith
  have hE := Real.exp_pos (meanLogMain (n % 2) (n / 2))
  have hB1 : weightedBenchmark 1 n =
      Real.exp (meanLogMain (n % 2) (n / 2)) * (1 + a) * weightedBenchmark 0 n := by
    rw [← hBa]
    field_simp
  have key : orderMoment 1 n / orderMoment 0 n / Real.exp (meanLogMain (n % 2) (n / 2)) =
      (1 + a) * (1 + b) / (1 + d) := by
    rw [hMb, hMd, hB1]
    field_simp
  rw [key]
  have hle : ∀ x : ℝ, |x| ≤ t → |x| ≤ (K + 1) * t := fun x hx ↦ hx.trans htK
  have ha' : |a| ≤ (K + 1) * t := ha.trans (mul_le_mul_of_nonneg_right (by linarith) ht0)
  calc _ ≤ 8 * ((K + 1) * t) := ratio_error hηt ha' (hle b hb) (hle d hd)
    _ = 8 * (K + 1) * t := by ring

/-! ### The variance -/

/-- Eventually `exp(2 meanLogMain - varianceLogMain) ≤ n^{-1/4}`. -/
theorem eventually_exp_two_meanLogMain_sub_le :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.exp (2 * meanLogMain (n % 2) (n / 2) - varianceLogMain (n % 2) (n / 2)) ≤
        (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set K := 2 * |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| + 1 +
    |2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) - Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))|
    with hKdef
  set β := ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) - ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 with hβdef
  set a := 21 / 2 - 2 * (7 / Real.sqrt 2) with hadef
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ha : 0 < a := by
    have h7 : 7 / Real.sqrt 2 < 21 / 4 := by
      rw [div_lt_iff₀ hs0]
      nlinarith
    rw [hadef]
    linarith
  set α := a / 48 with hαdef
  have hα : 0 < α := by positivity
  set W := max 1 ((|K| + |β| + 1) / α) with hWdef
  have hW1 : 1 ≤ W := le_max_left _ _
  refine ⟨2 * ⌈W ^ 4⌉₊ + 2, ?_⟩
  intro n hn
  set m := n / 2 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmW : W ^ 4 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈W ^ 4⌉₊ ≤ m))
  set w := (96 * (m : ℝ)) ^ (1 / 4 : ℝ) with hwdef
  have hw0 : 0 ≤ w := by positivity
  have hwW : W ≤ w := by
    have h4 : (W ^ 4) ^ (1 / 4 : ℝ) = W := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [← h4, hwdef]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hw1 : 1 ≤ w := hW1.trans hwW
  have hαw : |K| + |β| + 1 ≤ α * w := by
    have := (le_max_right 1 ((|K| + |β| + 1) / α)).trans hwW
    rw [div_le_iff₀ hα] at this
    linarith
  have hbound := two_meanLogMain_sub_varianceLogMain_le (n % 2) m (by omega)
  have hw2 := ninetySix_rpow_quarter_sq m
  rw [← hKdef, ← hβdef, ← hadef, ← hwdef] at hbound
  rw [← hwdef] at hw2
  have hsq : Real.sqrt ((m : ℝ) / 6) = w ^ 2 / 24 := by linarith
  rw [hsq] at hbound
  have hexp : Real.exp (2 * meanLogMain (n % 2) m - varianceLogMain (n % 2) m) ≤
      Real.exp (K + β * w - 2 * α * w ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [hαdef]
    linarith
  have h1 : K + β * w ≤ α * w ^ 2 := by
    have hK : K ≤ |K| := le_abs_self K
    have hβ : β * w ≤ |β| * w := mul_le_mul_of_nonneg_right (le_abs_self β) hw0
    nlinarith [mul_le_mul_of_nonneg_right hαw hw0, mul_le_mul_of_nonneg_left hw1 (abs_nonneg K),
      abs_nonneg β]
  have h2 : 1 ≤ α * w := by linarith [abs_nonneg K, abs_nonneg β]
  have hwn : (n : ℝ) ^ (1 / 4 : ℝ) ≤ w := by
    rw [hwdef]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have : n ≤ 96 * m := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  calc _ ≤ Real.exp (K + β * w - 2 * α * w ^ 2) := hexp
    _ ≤ 1 / w := exp_quadratic_le hα (by linarith) h1 h2
    _ ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := one_div_le_one_div_of_le hn0 hwn
    _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_neg (by positivity), one_div]

/-- The variance of `|G|` for a uniform random subgroup `G` of `S_n`, from the weighted T1. -/
theorem orderVariance_of_weightedT1 (hT : WeightedT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), ((Nat.card H : ℝ) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), (Nat.card K : ℝ)) / subgroupCount n) ^ 2) /
            subgroupCount n /
          ((2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2) *
            Real.exp (5 / 2 * Real.sqrt (((n / 2 : ℕ) : ℝ) / 6) +
              ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / 2 * (96 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                35 / 16) *
            (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K1, hK1, NK1, hR1⟩ := eventually_ratio_eq log_weightedBenchmark_ratio_one
  obtain ⟨K2, hK2, NK2, hR2⟩ := eventually_ratio_eq log_weightedBenchmark_ratio_two
  obtain ⟨N0, h0⟩ := eventually_orderMoment_eq hT 0
  obtain ⟨N1, h1⟩ := eventually_orderMoment_eq hT 1
  obtain ⟨N2, h2⟩ := eventually_orderMoment_eq hT 2
  obtain ⟨NE, hNE⟩ := eventually_exp_two_meanLogMain_sub_le
  set κ := K1 + K2 + 1 with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨Nt, hNt⟩ := eventually_rpow_neg_quarter_le (by positivity : (0 : ℝ) < 1 / (2 * κ))
  refine ⟨8 * κ + 21, by positivity, NK1 + NK2 + N0 + N1 + N2 + NE + Nt, ?_⟩
  intro n hn
  have hvar := finsum_variance_eq (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ (Nat.card H : ℝ)) 0
  have hcard : (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) = subgroupCount n := rfl
  simp only [sub_zero, hcard] at hvar
  rw [hvar, orderVarianceMain_eq, ← orderMoment_one, ← orderMoment_zero]
  rw [show (∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Nat.card H : ℝ) ^ 2) = orderMoment 2 n by
    simp only [orderMoment]]
  set t := (n : ℝ) ^ (-(1 / 4 : ℝ)) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hηt : κ * t ≤ 1 / 2 := by
    have := hNt n (by omega)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨a1, ha1, hBa1⟩ := hR1 n (by omega)
  obtain ⟨a2, ha2, hBa2⟩ := hR2 n (by omega)
  obtain ⟨d, hd, hMd⟩ := h0 n (by omega)
  obtain ⟨b1, hb1, hMb1⟩ := h1 n (by omega)
  obtain ⟨b2, hb2, hMb2⟩ := h2 n (by omega)
  have hQ := hNE n (by omega)
  have hB0 := weightedBenchmark_pos 0 n
  have htκ : t ≤ κ * t := le_mul_of_one_le_left ht0 (by linarith)
  have hle : ∀ x : ℝ, |x| ≤ t → |x| ≤ κ * t := fun x hx ↦ hx.trans htκ
  have ha1' : |a1| ≤ κ * t := ha1.trans (mul_le_mul_of_nonneg_right (by linarith) ht0)
  have ha2' : |a2| ≤ κ * t := ha2.trans (mul_le_mul_of_nonneg_right (by linarith) ht0)
  have hb1' := hle b1 hb1
  have hb2' := hle b2 hb2
  have hd' := hle d hd
  have hκt0 : 0 ≤ κ * t := by positivity
  have hdab := abs_le.mp hd'
  have hd1 : 1 / 2 ≤ 1 + d := by linarith
  set Em := Real.exp (meanLogMain (n % 2) (n / 2)) with hEmdef
  set Ev := Real.exp (varianceLogMain (n % 2) (n / 2)) with hEvdef
  have hEm : 0 < Em := Real.exp_pos _
  have hEv : 0 < Ev := Real.exp_pos _
  have hB1 : weightedBenchmark 1 n = Em * (1 + a1) * weightedBenchmark 0 n := by
    rw [← hBa1]
    field_simp
  have hB2 : weightedBenchmark 2 n = Ev * (1 + a2) * weightedBenchmark 0 n := by
    rw [← hBa2]
    field_simp
  set Q := Em ^ 2 / Ev with hQdef
  have hQt : Q ≤ t := by
    rw [hQdef, hEmdef, hEvdef, ← Real.exp_nat_mul, ← Real.exp_sub]
    push_cast
    exact hQ
  have hQ0 : 0 ≤ Q := by positivity
  have key : orderMoment 2 n / orderMoment 0 n - (orderMoment 1 n / orderMoment 0 n) ^ 2 =
      Ev * ((1 + a2) * (1 + b2) / (1 + d) - Q * ((1 + a1) * (1 + b1) / (1 + d)) ^ 2) := by
    rw [hMb2, hMb1, hMd, hB1, hB2, hQdef]
    field_simp
  rw [key, mul_div_cancel_left₀ _ hEv.ne']
  set u := (1 + a1) * (1 + b1) / (1 + d) with hudef
  have hu : u ^ 2 ≤ 21 := by
    have ha1a := abs_le.mp ha1'
    have hb1a := abs_le.mp hb1'
    have hA0 : 0 ≤ 1 + a1 := by linarith
    have hB0' : 0 ≤ 1 + b1 := by linarith
    have hnum0 : 0 ≤ (1 + a1) * (1 + b1) := mul_nonneg hA0 hB0'
    have hnum : (1 + a1) * (1 + b1) ≤ 3 / 2 * (3 / 2) :=
      mul_le_mul (by linarith) (by linarith) hB0' (by norm_num)
    have hu0 : 0 ≤ u := div_nonneg hnum0 (by linarith)
    have hule : u ≤ 9 / 2 := by
      rw [hudef, div_le_iff₀ (by linarith)]
      linarith
    calc u ^ 2 ≤ (9 / 2) ^ 2 := pow_le_pow_left₀ hu0 hule 2
      _ ≤ 21 := by norm_num
  have hfirst := ratio_error hηt ha2' hb2' hd'
  have hQu : Q * u ^ 2 ≤ 21 * t := by
    calc Q * u ^ 2 ≤ t * 21 := mul_le_mul hQt hu (sq_nonneg u) ht0
      _ = 21 * t := by ring
  have hQu0 : 0 ≤ Q * u ^ 2 := by positivity
  calc |(1 + a2) * (1 + b2) / (1 + d) - Q * u ^ 2 - 1| ≤
        |(1 + a2) * (1 + b2) / (1 + d) - 1| + Q * u ^ 2 := by
        rw [show (1 + a2) * (1 + b2) / (1 + d) - Q * u ^ 2 - 1 =
          ((1 + a2) * (1 + b2) / (1 + d) - 1) + -(Q * u ^ 2) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg hQu0]
    _ ≤ 8 * (κ * t) + 21 * t := by linarith
    _ = (8 * κ + 21) * t := by ring

end SymmetricSubgroupAsymptotics.OrderMoments
