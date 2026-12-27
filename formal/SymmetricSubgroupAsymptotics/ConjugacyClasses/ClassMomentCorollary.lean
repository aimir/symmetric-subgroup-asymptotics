module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMomentMainTerms
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassOrderLimitLaw
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentCorollary

@[expose] public section

/-!
# The mean and variance of the order of a random conjugacy class of subgroups

Let `G` be a subgroup of `S_n` whose conjugacy class is uniform among the conjugacy classes of
subgroups, and `n = 2m + ε` with `ε ∈ {0, 1}`. With `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`,
* `E|G| = (1 + O(n^{-1/4})) (θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4}
  exp((13/(6√2) - 7/6)√(3m) + (2^{-1/4} - 1)(3m)^{1/4} - 71/48) (3·2^{-1/4})^ε`,
* `Var(|G|) = (1 + O(n^{-1/4})) 2^{(3m+2)/2}
  exp((11/12)√(3m) + (2^{-1/2} - 1)(3m)^{1/4} - 143/32) (9·2^{-1/2})^ε`.

Both follow from the weighted class analog of T1 (`ClassWeightedT1`): `E|G| = M̃_1/M̃_0` and
`Var(|G|) = M̃_2/M̃_0 - (M̃_1/M̃_0)²`, where `M̃_s = ∑_{[H]} |H|^s = (1 + O(2^{-cn})) B̃_s(n)`
(`classMoment_eq_finsum_classes`), and `log(B̃_s(n)/B̃_0(n))` is expanded in
`ClassMomentMainTerms`. In the variance, `(M̃_1/M̃_0)²` is `exp(-(13/4 - 13/(3√2))√(3m) +
O(m^{1/4}))` times the main term.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The weighted class analog of T1: for every `s`,
`∑_{H ≤ S_n} |N(H)| |H|^s / n! = (1 + O(2^{-cn})) B̃_s(n)`. -/
def ClassWeightedT1 : Prop :=
  ∀ s : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
    |classMoment s n / classBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ))

/-- The class moment is the sum of `|H|^s` over the conjugacy classes of subgroups. -/
theorem classMoment_eq_finsum_classes (s n : ℕ) :
    classMoment s n = ∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ) ^ s := by
  have h := classInvariantSum_eq_finsum_classes n
    (isGroupInvariant_orderInvariant fun M : ℕ ↦ (M : ℝ) ^ s)
  refine Eq.trans ?_ h
  unfold classMoment classInvariantSum
  refine finsum_congr fun H ↦ ?_
  unfold classTerm orderInvariant
  beta_reduce
  ring

theorem classMoment_one_eq (n : ℕ) :
    classMoment 1 n = ∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ) := by
  rw [classMoment_eq_finsum_classes]
  simp only [pow_one]

/-! ### The main terms -/

/-- `2 classMeanLogMain ε m - classVarianceLogMain ε m ≤ K + βw - (13/4 - 13/(3√2))√(3m)`, with
`w = (3m)^{1/4}`. -/
theorem two_classMeanLogMain_sub_classVarianceLogMain_le (ε m : ℕ) (hε : ε ≤ 1) :
    2 * classMeanLogMain ε m - classVarianceLogMain ε m ≤
      (2 * |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| + 2 +
          |2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) -
            Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))|) +
        (2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) - ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1)) *
          (3 * (m : ℝ)) ^ (1 / 4 : ℝ) -
        (11 / 12 - 2 * (13 / (6 * Real.sqrt 2) - 7 / 6)) * Real.sqrt (3 * (m : ℝ)) := by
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
  unfold classMeanLogMain classVarianceLogMain
  linarith [h1, hε', hlog2]

theorem classMeanMain_eq (n : ℕ) :
    ((∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) /
          (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2)))) ^ ((-1 : ℝ) ^ (n / 2)) *
        (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4) *
        Real.exp ((13 / (6 * Real.sqrt 2) - 7 / 6) * Real.sqrt (3 * ((n / 2 : ℕ) : ℝ)) +
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) * (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) - 71 / 48) *
        (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n % 2) =
      Real.exp (classMeanLogMain (n % 2) (n / 2)) := by
  have hr : 0 < binaryTheta (1 / 2) / binaryTheta 0 :=
    div_pos binaryTheta_half_pos binaryTheta_zero_pos
  have h3 : (0 : ℝ) < 3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  rw [theta_ratio_eq, Real.rpow_def_of_pos hr,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4),
    ← Real.exp_log h3, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold classMeanLogMain
  ring

theorem classVarianceMain_eq (n : ℕ) :
    (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2) *
        Real.exp (11 / 12 * Real.sqrt (3 * ((n / 2 : ℕ) : ℝ)) +
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) * (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) - 143 / 32) *
        (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n % 2) =
      Real.exp (classVarianceLogMain (n % 2) (n / 2)) := by
  have h9 : (0 : ℝ) < 9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2),
    ← Real.exp_log h9, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold classVarianceLogMain
  ring

/-! ### The moments relative to the benchmarks -/

/-- Eventually `M̃_s(n) = B̃_s(n)(1 + δ)` with `|δ| ≤ n^{-1/4}`. -/
theorem eventually_classMoment_eq (hT : ClassWeightedT1) (s : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ δ : ℝ, |δ| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      classMoment s n = classBenchmark s n * (1 + δ) := by
  obtain ⟨c, A, hc, hA, N₀, h⟩ := hT s
  obtain ⟨E, hE⟩ := eventually_pow_mul_exp_le hc 1
  refine ⟨N₀ + E + ⌈A⌉₊, ?_⟩
  intro n hn
  refine ⟨classMoment s n / classBenchmark s n - 1, ?_, ?_⟩
  · have hAn : A ≤ (n : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast (by omega : ⌈A⌉₊ ≤ n))
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by positivity
    calc _ ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) := h n (by omega)
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ)) := mul_le_mul_of_nonneg_right hAn h2
      _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by simpa using hE n (by omega)
  · have hB := classBenchmark_pos s n
    field_simp
    ring

/-- Eventually `B̃_s(n)/B̃_0(n) = exp(main)(1 + a)` with `|a| ≤ 2|K| n^{-1/4}`. -/
theorem eventually_classRatio_eq {s : ℕ} {L : ℕ → ℝ}
    (h : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.log (classBenchmark s n / classBenchmark 0 n) - L n| ≤
        K * (n : ℝ) ^ (-(1 / 4 : ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ a : ℝ, |a| ≤ K * (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      classBenchmark s n / classBenchmark 0 n = Real.exp (L n) * (1 + a) := by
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
  have hx : |Real.log (classBenchmark s n / classBenchmark 0 n) - L n| ≤ |K| * t :=
    (hK n (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) ht0)
  have hKt : |K| * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htK
    nlinarith [abs_nonneg K]
  refine ⟨Real.exp (Real.log (classBenchmark s n / classBenchmark 0 n) - L n) - 1, ?_, ?_⟩
  · calc _ ≤ 2 * |Real.log (classBenchmark s n / classBenchmark 0 n) - L n| :=
          Real.abs_exp_sub_one_le (hx.trans hKt)
      _ ≤ 2 * |K| * t := by linarith
  · have hB := div_pos (classBenchmark_pos s n) (classBenchmark_pos 0 n)
    rw [add_sub_cancel, ← Real.exp_add, add_sub_cancel, Real.exp_log hB]

/-! ### The mean -/

/-- The mean of `|G|` over the conjugacy classes of subgroups of `S_n`, from the weighted class
T1. -/
theorem classOrderMean_of_classWeightedT1 (hT : ClassWeightedT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ)) / subgroupClassCount n /
          (((∑' u : ℤ, (2 : ℝ) ^ (-(((u : ℝ) + 1 / 2) ^ 2))) /
              (∑' u : ℤ, (2 : ℝ) ^ (-((u : ℝ) ^ 2)))) ^ ((-1 : ℝ) ^ (n / 2)) *
            (2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 1) / 4) *
            Real.exp ((13 / (6 * Real.sqrt 2) - 7 / 6) * Real.sqrt (3 * ((n / 2 : ℕ) : ℝ)) +
              ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) * (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                71 / 48) *
            (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K, hK, NK, hR⟩ := eventually_classRatio_eq log_classBenchmark_ratio_one
  obtain ⟨N0, h0⟩ := eventually_classMoment_eq hT 0
  obtain ⟨N1, h1⟩ := eventually_classMoment_eq hT 1
  obtain ⟨Nt, hNt⟩ := eventually_rpow_neg_quarter_le (by positivity : (0 : ℝ) < 1 / (2 * (K + 1)))
  refine ⟨8 * (K + 1), by positivity, NK + N0 + N1 + Nt, ?_⟩
  intro n hn
  rw [classMeanMain_eq, ← classMoment_one_eq, ← classMoment_zero]
  set t := (n : ℝ) ^ (-(1 / 4 : ℝ)) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hηt : (K + 1) * t ≤ 1 / 2 := by
    have := hNt n (by omega)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨a, ha, hBa⟩ := hR n (by omega)
  obtain ⟨d, hd, hMd⟩ := h0 n (by omega)
  obtain ⟨b, hb, hMb⟩ := h1 n (by omega)
  have hB0 := classBenchmark_pos 0 n
  have hd' := abs_le.mp hd
  have htK : t ≤ (K + 1) * t := le_mul_of_one_le_left ht0 (by linarith)
  have hd1 : 0 < 1 + d := by linarith
  have hE := Real.exp_pos (classMeanLogMain (n % 2) (n / 2))
  have hB1 : classBenchmark 1 n =
      Real.exp (classMeanLogMain (n % 2) (n / 2)) * (1 + a) * classBenchmark 0 n := by
    rw [← hBa]
    field_simp
  have key : classMoment 1 n / classMoment 0 n / Real.exp (classMeanLogMain (n % 2) (n / 2)) =
      (1 + a) * (1 + b) / (1 + d) := by
    rw [hMb, hMd, hB1]
    field_simp
  rw [key]
  have hle : ∀ x : ℝ, |x| ≤ t → |x| ≤ (K + 1) * t := fun x hx ↦ hx.trans htK
  have ha' : |a| ≤ (K + 1) * t := ha.trans (mul_le_mul_of_nonneg_right (by linarith) ht0)
  calc _ ≤ 8 * ((K + 1) * t) := ratio_error hηt ha' (hle b hb) (hle d hd)
    _ = 8 * (K + 1) * t := by ring

/-! ### The variance -/

/-- Eventually `exp(2 classMeanLogMain - classVarianceLogMain) ≤ n^{-1/4}`. -/
theorem eventually_exp_two_classMeanLogMain_sub_le :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.exp (2 * classMeanLogMain (n % 2) (n / 2) - classVarianceLogMain (n % 2) (n / 2)) ≤
        (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set K := 2 * |Real.log (binaryTheta (1 / 2) / binaryTheta 0)| + 2 +
    |2 * Real.log (3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) - Real.log (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ)))|
    with hKdef
  set β := 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) - ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) with hβdef
  set a := 11 / 12 - 2 * (13 / (6 * Real.sqrt 2) - 7 / 6) with hadef
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ha : 0 < a := by
    have h13 : 13 / (6 * Real.sqrt 2) < 13 / 8 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    rw [hadef]
    linarith
  set α := a / 2 with hαdef
  have hα : 0 < α := by positivity
  set W := max 1 ((|K| + |β| + 1) / α) with hWdef
  have hW1 : 1 ≤ W := le_max_left _ _
  refine ⟨2 * ⌈W ^ 4⌉₊ + 2, ?_⟩
  intro n hn
  set m := n / 2 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmW : W ^ 4 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈W ^ 4⌉₊ ≤ m))
  set w := (3 * (m : ℝ)) ^ (1 / 4 : ℝ) with hwdef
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
  have hbound := two_classMeanLogMain_sub_classVarianceLogMain_le (n % 2) m (by omega)
  have hw2 := three_rpow_quarter_sq m
  rw [← hKdef, ← hβdef, ← hadef, ← hwdef] at hbound
  rw [← hwdef] at hw2
  have hsq : Real.sqrt (3 * (m : ℝ)) = w ^ 2 := hw2.symm
  rw [hsq] at hbound
  have hexp : Real.exp (2 * classMeanLogMain (n % 2) m - classVarianceLogMain (n % 2) m) ≤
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
    have : n ≤ 3 * m := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  calc _ ≤ Real.exp (K + β * w - 2 * α * w ^ 2) := hexp
    _ ≤ 1 / w := exp_quadratic_le hα (by linarith) h1 h2
    _ ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := one_div_le_one_div_of_le hn0 hwn
    _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_neg (by positivity), one_div]

/-- The variance of `|G|` over the conjugacy classes of subgroups of `S_n`, from the weighted
class T1. -/
theorem classOrderVariance_of_classWeightedT1 (hT : ClassWeightedT1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ q : SubgroupConjClasses (Fin n), ((Nat.card q.out : ℝ) -
            (∑ᶠ q' : SubgroupConjClasses (Fin n), (Nat.card q'.out : ℝ)) /
              subgroupClassCount n) ^ 2) / subgroupClassCount n /
          ((2 : ℝ) ^ ((3 * ((n / 2 : ℕ) : ℝ) + 2) / 2) *
            Real.exp (11 / 12 * Real.sqrt (3 * ((n / 2 : ℕ) : ℝ)) +
              ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) * (3 * ((n / 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) -
                143 / 32) *
            (9 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n % 2)) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K1, hK1, NK1, hR1⟩ := eventually_classRatio_eq log_classBenchmark_ratio_one
  obtain ⟨K2, hK2, NK2, hR2⟩ := eventually_classRatio_eq log_classBenchmark_ratio_two
  obtain ⟨N0, h0⟩ := eventually_classMoment_eq hT 0
  obtain ⟨N1, h1⟩ := eventually_classMoment_eq hT 1
  obtain ⟨N2, h2⟩ := eventually_classMoment_eq hT 2
  obtain ⟨NE, hNE⟩ := eventually_exp_two_classMeanLogMain_sub_le
  set κ := K1 + K2 + 1 with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨Nt, hNt⟩ := eventually_rpow_neg_quarter_le (by positivity : (0 : ℝ) < 1 / (2 * κ))
  refine ⟨8 * κ + 21, by positivity, NK1 + NK2 + N0 + N1 + N2 + NE + Nt, ?_⟩
  intro n hn
  haveI : Nonempty (SubgroupConjClasses (Fin n)) := ⟨subgroupConjClass ⊥⟩
  have hvar := finsum_variance_eq
    (fun q : SubgroupConjClasses (Fin n) ↦ (Nat.card q.out : ℝ)) 0
  have hcard : (Nat.card (SubgroupConjClasses (Fin n)) : ℝ) = subgroupClassCount n := rfl
  simp only [sub_zero, hcard] at hvar
  rw [hvar, classVarianceMain_eq, ← classMoment_one_eq, ← classMoment_zero]
  rw [show (∑ᶠ q : SubgroupConjClasses (Fin n), (Nat.card q.out : ℝ) ^ 2) = classMoment 2 n from
    (classMoment_eq_finsum_classes 2 n).symm]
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
  have hB0 := classBenchmark_pos 0 n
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
  set Em := Real.exp (classMeanLogMain (n % 2) (n / 2)) with hEmdef
  set Ev := Real.exp (classVarianceLogMain (n % 2) (n / 2)) with hEvdef
  have hEm : 0 < Em := Real.exp_pos _
  have hEv : 0 < Ev := Real.exp_pos _
  have hB1 : classBenchmark 1 n = Em * (1 + a1) * classBenchmark 0 n := by
    rw [← hBa1]
    field_simp
  have hB2 : classBenchmark 2 n = Ev * (1 + a2) * classBenchmark 0 n := by
    rw [← hBa2]
    field_simp
  set Q := Em ^ 2 / Ev with hQdef
  have hQt : Q ≤ t := by
    rw [hQdef, hEmdef, hEvdef, ← Real.exp_nat_mul, ← Real.exp_sub]
    push_cast
    exact hQ
  have hQ0 : 0 ≤ Q := by positivity
  have key : classMoment 2 n / classMoment 0 n - (classMoment 1 n / classMoment 0 n) ^ 2 =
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

end SymmetricSubgroupAsymptotics
