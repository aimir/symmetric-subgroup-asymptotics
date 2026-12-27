module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalNoncanonicalImages
public import SymmetricSubgroupAsymptotics.OrderMoments.NoncanonicalOrderSum

@[expose] public section

/-!
# Exceptional incidences with weights on the relations and on the image

The incidences of `ScaledExceptionalIncidence`, with the weight `Y^{dim B}` on each relation
subspace `B`, get the further factor `2^{s dim U}` on the image `U`. Since
`k(R - k) + sk = k(R + s - k)`, the weighted sum is the scaled kernel sum at rank `R + s`
(`scaledWeightedGaussianSum_le`). So it is `O(2^{(a+1)^2/3} G_R(s) 2^{-(R/2 - t)})` when
`72 Y ≤ 2^a` (`scaledWeightedIncidence_le`).

For a critical profile, the sum over all subspaces `V` of `2^{s dim V}` times the weighted
incidences of the transported image of `V` is `O(2^{(a+1)^2/3} G_R(s) 2^{-(c2/2 + v4 + e8)})`
(`sum_weightedCriticalSmallWeight_le`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance scaledWeightedIncidencePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module OrderMoments

/-- The incidence sum with weight `c^l` on the relations and `2^{sk}` on the image. -/
def scaledWeightedGaussianSum (c : ℝ) (s R t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R + 1), (binaryGaussianCoefficient R k : ℝ) * (2 : ℝ) ^ (s * k) *
    ∑ l ∈ Finset.Icc 1 t, (binaryGaussianCoefficient t l : ℝ) * c ^ l / (2 : ℝ) ^ (k * l)

private theorem scaledWeightedGaussian_term_le (c : ℝ) (hc : 0 ≤ c) (s R t k l : ℕ)
    (hk : k ≤ R) (hl : l ≤ t) :
    (binaryGaussianCoefficient R k : ℝ) * (2 : ℝ) ^ (s * k) *
        ((binaryGaussianCoefficient t l : ℝ) * c ^ l / (2 : ℝ) ^ (k * l)) ≤
      (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s) *
        (c ^ l * (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) -
          (gaussianPower (R + s) : ℝ) - (l : ℝ) * ((k : ℝ) - t + l))) := by
  have hR := binaryGaussianCoefficient_le_quadratic R k hk
  have ht := binaryGaussianCoefficient_le_quadratic t l hl
  have ht0 : (0 : ℝ) ≤ binaryGaussianCoefficient t l := by
    exact_mod_cast (binaryGaussianCoefficient_pos hl).le
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (s * k) * (c ^ l / (2 : ℝ) ^ (k * l)) :=
    mul_nonneg (by positivity) (div_nonneg (pow_nonneg hc l) (by positivity))
  calc
    _ = (binaryGaussianCoefficient R k : ℝ) * (binaryGaussianCoefficient t l : ℝ) *
        ((2 : ℝ) ^ (s * k) * (c ^ l / (2 : ℝ) ^ (k * l))) := by ring
    _ ≤ (eulerProduct⁻¹ * (2 : ℝ) ^ (k * (R - k))) *
        (eulerProduct⁻¹ * (2 : ℝ) ^ (l * (t - l))) *
        ((2 : ℝ) ^ (s * k) * (c ^ l / (2 : ℝ) ^ (k * l))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hR ht ht0
        (mul_nonneg (inv_nonneg.mpr euler_positive.le) (by positivity))) hp
    _ = _ := by
      have hpow : (2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (s * k) /
          (2 : ℝ) ^ (k * l) =
          (2 : ℝ) ^ gaussianPower (R + s) *
            (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) - (gaussianPower (R + s) : ℝ) -
              (l : ℝ) * ((k : ℝ) - t + l)) := by
        rw [show (2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (s * k) /
            (2 : ℝ) ^ (k * l) = (2 : ℝ) ^ (((k * (R - k) + l * (t - l) + s * k : ℕ) : ℝ) -
              ((k * l : ℕ) : ℝ)) by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast,
            pow_add, pow_add],
          ← Real.rpow_natCast 2 (gaussianPower (R + s)),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast [Nat.cast_sub hk, Nat.cast_sub hl]
        ring
      calc
        _ = (eulerProduct⁻¹) ^ 2 * c ^ l *
            ((2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (s * k) /
              (2 : ℝ) ^ (k * l)) := by ring
        _ = _ := by rw [hpow]; ring

/-- The weighted incidence sum is the scaled kernel sum at rank `R + s`. -/
theorem scaledWeightedGaussianSum_le (c a : ℝ) (hc : 0 ≤ c) (hca : c ≤ (2 : ℝ) ^ a)
    (s R t : ℕ) (hd : 0 ≤ (R : ℝ) / 2 - t) :
    scaledWeightedGaussianSum c s R t ≤
      (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s) *
        ((4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum) *
          (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t))) := by
  set A : ℝ := (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2) (by positivity)
  have hd' : 0 ≤ ((R + s : ℕ) : ℝ) / 2 - t := by
    push_cast
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  unfold scaledWeightedGaussianSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + 1),
        A * (c ^ l * (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) -
          (gaussianPower (R + s) : ℝ) - (l : ℝ) * ((k : ℝ) - t + l))) := by
      apply Finset.sum_le_sum
      intro l hl
      apply Finset.sum_le_sum
      intro k hk
      exact scaledWeightedGaussian_term_le c hc s R t k l
        (by simpa [Nat.lt_succ_iff] using hk) (Finset.mem_Icc.mp hl).2
    _ ≤ ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + s + 1),
        A * (c ^ l * (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) -
          (gaussianPower (R + s) : ℝ) - (l : ℝ) * ((k : ℝ) - t + l))) := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ _
        exact mul_nonneg hA (mul_nonneg (pow_nonneg hc l) (Real.rpow_nonneg (by norm_num) _))
    _ = A * ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + s + 1),
        c ^ l * (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) -
          (gaussianPower (R + s) : ℝ) - (l : ℝ) * ((k : ℝ) - t + l)) := by
      simp_rw [Finset.mul_sum]
    _ ≤ A * ((4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum) *
          (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t))) :=
      mul_le_mul_of_nonneg_left (scaledIncidence_kernel_sum_le (R + s) t c a hc hca hd') hA

/-- The constant of the weighted scaled incidences. -/
def scaledWeightedConstant (s : ℕ) (a : ℝ) : ℝ :=
  4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum *
    (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) / eulerProduct ^ 4

theorem scaledWeightedConstant_nonneg (s : ℕ) (a : ℝ) : 0 ≤ scaledWeightedConstant s a := by
  unfold scaledWeightedConstant
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
    halfLatticeGaussianSum_pos.le) (by positivity)) (pow_nonneg euler_positive.le 4)

/-- Relative to `G_R(s)`, the weighted incidence sum decays like `2^{-(R/2 - t)}`. -/
theorem scaledWeightedGaussianSum_relative_le (c a : ℝ) (hc : 0 ≤ c) (hca : c ≤ (2 : ℝ) ^ a)
    (s R t : ℕ) (hd : 0 ≤ (R : ℝ) / 2 - t) :
    eulerProduct⁻¹ * scaledWeightedGaussianSum c s R t ≤
      scaledWeightedConstant s a * weightedGaussianSum s R *
        (2 : ℝ) ^ (-((R : ℝ) / 2 - t)) := by
  have hφ := euler_positive
  have hH := halfLatticeGaussianSum_pos
  have h1 := scaledWeightedGaussianSum_le c a hc hca s R t hd
  have hlow := weightedGaussianSum_lower s R
  have hgp : (2 : ℝ) ^ gaussianPower (R + s) ≤ (2 : ℝ) ^ ((((R : ℝ) + s) ^ 2) / 4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [gaussianPower_quadratic]
    have h0 : (0 : ℝ) ≤ (((R + s) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : ((R + s : ℕ) : ℝ) = (R : ℝ) + s := by push_cast; ring
    rw [hc]
    linarith
  have hsplit : (2 : ℝ) ^ ((((R : ℝ) + s) ^ 2) / 4) =
      (2 : ℝ) ^ (((R : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * R / 2) *
        (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hdecay : (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t)) ≤ (2 : ℝ) ^ (-((R : ℝ) / 2 - t)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have hG : (0 : ℝ) ≤ (weightedGaussianSum s R : ℝ) := by
    exact_mod_cast (weightedGaussianSum_pos s R).le
  set E := (2 : ℝ) ^ (((R : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * R / 2)
  set K := (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4)
  set D := (2 : ℝ) ^ (-((R : ℝ) / 2 - t))
  set C := 4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum
  have hE : E ≤ (weightedGaussianSum s R : ℝ) / eulerProduct := by
    rw [le_div_iff₀ hφ, mul_comm]
    exact hlow
  have hK : 0 ≤ K := Real.rpow_nonneg (by norm_num) _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hH.le
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  have hgp' : (2 : ℝ) ^ gaussianPower (R + s) ≤ (weightedGaussianSum s R : ℝ) / eulerProduct * K :=
    (hgp.trans hsplit.le).trans (mul_le_mul_of_nonneg_right hE hK)
  calc
    _ ≤ eulerProduct⁻¹ * ((eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s) *
        (C * (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t)))) :=
      mul_le_mul_of_nonneg_left h1 hφi
    _ ≤ eulerProduct⁻¹ * ((eulerProduct⁻¹) ^ 2 * ((weightedGaussianSum s R : ℝ) /
        eulerProduct * K) * (C * D)) := by
      apply mul_le_mul_of_nonneg_left _ hφi
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgp' (pow_nonneg hφi 2))
        (mul_le_mul_of_nonneg_left hdecay hC)
        (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
        (mul_nonneg (pow_nonneg hφi 2) (mul_nonneg (div_nonneg hG hφ.le) hK))
    _ = _ := by
      have hconst : scaledWeightedConstant s a = C * K / eulerProduct ^ 4 := rfl
      rw [hconst]
      ring

section Incidence

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod 2) W]
  [FiniteDimensional (ZMod 2) W] [Finite W]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)]

/-- The incidences with weight `Y^{dim B}` on the relations and `2^{s dim U}` on the image. -/
def scaledWeightedIncidence (Y : ℝ) (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) : ℝ :=
  ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      if FullQuadraticSubspace e B.1 q U then
        Y ^ finrank (ZMod 2) B.1 *
          ((2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.1) *
            (2 : ℝ) ^ (s * finrank (ZMod 2) U)) else 0

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
private theorem scaledWeighted_rank_term {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y : ℝ) (s k : ℕ) :
    (∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // finrank (ZMod 2) U = k},
      if FullQuadraticSubspace e B q U.1 then
        Y ^ finrank (ZMod 2) B *
          ((2 : ℝ) ^ (finrank (ZMod 2) U.1 * finrank (ZMod 2) B) *
            (2 : ℝ) ^ (s * finrank (ZMod 2) U.1)) else 0) =
      (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
        finrank (ZMod 2) U = k ∧ FullQuadraticSubspace e B q U} : ℝ) *
        (Y ^ finrank (ZMod 2) B * ((2 : ℝ) ^ (k * finrank (ZMod 2) B) * (2 : ℝ) ^ (s * k))) := by
  calc
    _ = ∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // finrank (ZMod 2) U = k},
        if FullQuadraticSubspace e B q U.1 then
          Y ^ finrank (ZMod 2) B * ((2 : ℝ) ^ (k * finrank (ZMod 2) B) * (2 : ℝ) ^ (s * k))
        else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      rw [U.2]
    _ = _ := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 2
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun U : Submodule (ZMod 2) (Fin R → ZMod 2) => finrank (ZMod 2) U = k)
        (FullQuadraticSubspace e B q))

/-- The weighted incidences are bounded by the weighted Gaussian sum. -/
theorem scaledWeightedIncidence_le_gaussian (Y : ℝ) (hY : 0 ≤ Y) (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hq : ∀ i, (q i).polarBilin.SeparatingLeft)
    (hv : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (hM : ∀ i, Nat.card ((q i).IsometryEquiv (q i)) ≤ 72) :
    scaledWeightedIncidence Y s e q ≤
      eulerProduct⁻¹ * scaledWeightedGaussianSum (72 * Y) s R (Fintype.card ι) := by
  unfold scaledWeightedIncidence
  rw [binary_nonzero_subspace_sum_by_rank (fun B =>
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      if FullQuadraticSubspace e B q U then
        Y ^ finrank (ZMod 2) B *
          ((2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B) *
            (2 : ℝ) ^ (s * finrank (ZMod 2) U)) else 0)]
  simp only [Module.finrank_pi]
  have hterm : ∀ l ∈ Finset.Icc 1 (Fintype.card ι),
      ∀ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = l},
      (∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        if FullQuadraticSubspace e B.1 q U then
          Y ^ finrank (ZMod 2) B.1 *
            ((2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.1) *
              (2 : ℝ) ^ (s * finrank (ZMod 2) U)) else 0) ≤
      ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) *
        (2 : ℝ) ^ (s * k) * ((72 * Y) ^ l / (2 : ℝ) ^ (k * l)) := by
    intro l _ B
    rw [binary_subspace_sum_by_rank]
    simp only [Module.finrank_pi, Fintype.card_fin]
    apply Finset.sum_le_sum
    intro k hk
    rw [scaledWeighted_rank_term e q B.1 Y s k, B.2]
    have h := fullQuadraticSubspace_count_le (by simpa [Nat.lt_succ_iff] using hk) e B.1 q hq hv
      72 hM
    rw [B.2] at h
    calc
      _ ≤ (eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) * ((72 : ℕ) : ℝ) ^ l /
          (2 : ℝ) ^ (2 * k * l)) * (Y ^ l * ((2 : ℝ) ^ (k * l) * (2 : ℝ) ^ (s * k))) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        have hp : (2 : ℝ) ^ (2 * k * l) = (2 : ℝ) ^ (k * l) * (2 : ℝ) ^ (k * l) := by
          rw [← pow_add]
          congr 1
          ring
        rw [hp, mul_pow]
        have hn : (2 : ℝ) ^ (k * l) ≠ 0 := by positivity
        push_cast
        field_simp
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ _B : {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = l},
          ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) *
            (2 : ℝ) ^ (s * k) * ((72 * Y) ^ l / (2 : ℝ) ^ (k * l)) :=
      Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun B _ => hterm l hl B
    _ = ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * ((binaryGaussianCoefficient R k : ℝ) *
          (2 : ℝ) ^ (s * k) * ((binaryGaussianCoefficient (Fintype.card ι) l : ℝ) *
            (72 * Y) ^ l / (2 : ℝ) ^ (k * l))) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hc := binary_subspace_rank_card (V := ι → ZMod 2) l
        (by simpa only [Module.finrank_pi] using (Finset.mem_Icc.mp hl).2)
      simp only [Module.finrank_pi] at hc
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hc,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      unfold scaledWeightedGaussianSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.mul_sum]

/-- The weighted incidences, relative to `G_R(s)`. -/
theorem scaledWeightedIncidence_le (Y a : ℝ) (hY : 0 ≤ Y) (hYa : 72 * Y ≤ (2 : ℝ) ^ a)
    (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hq : ∀ i, (q i).polarBilin.SeparatingLeft)
    (hv : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (hM : ∀ i, Nat.card ((q i).IsometryEquiv (q i)) ≤ 72) :
    scaledWeightedIncidence Y s e q ≤
      scaledWeightedConstant s a * weightedGaussianSum s R *
        (2 : ℝ) ^ (-((R : ℝ) / 2 - Fintype.card ι)) :=
  (scaledWeightedIncidence_le_gaussian Y hY s e q hq hv hM).trans
    (scaledWeightedGaussianSum_relative_le (72 * Y) a (by positivity) hYa s R _
      (quadratic_profile_gap_nonneg e hv))

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
private theorem weighted_sum_nonzero_below_eq_indicator {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Finite E] (A : Submodule (ZMod 2) E)
    (f : Submodule (ZMod 2) E → ℝ) :
    (∑ B : {B : Submodule (ZMod 2) E // B ≤ A ∧ B ≠ ⊥}, f B.val) =
      ∑ B : {B : Submodule (ZMod 2) E // B ≠ ⊥}, if B.val ≤ A then f B.val else 0 := by
  let e := (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun B : Submodule (ZMod 2) E ↦ B ≠ ⊥) (fun B ↦ B ≤ A)).trans
    (Equiv.subtypeEquivRight fun _ ↦ and_comm)
  calc
    _ = ∑ B : {B : {B : Submodule (ZMod 2) E // B ≠ ⊥} // B.val ≤ A}, f B.val.val :=
      (Fintype.sum_equiv e (fun B ↦ f B.val.val) (fun B ↦ f B.val) (fun _ ↦ rfl)).symm
    _ = _ := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter
        (fun B : {B : Submodule (ZMod 2) E // B ≠ ⊥} ↦ B.val ≤ A)) (by simp)
        (fun B ↦ f B.val)).symm

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
/-- The weighted incidences, grouped by the image subspace. -/
theorem scaledWeightedIncidence_eq_byImage (Y : ℝ) (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
          (if FullBinaryQuotientImage e U then
            ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) //
              B ≤ quadraticCoordinateAnnihilator e q U ∧ B ≠ ⊥},
              Y ^ finrank (ZMod 2) B.val *
                (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.val) else 0) =
      scaledWeightedIncidence Y s e q := by
  calc
    _ = ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
          if FullBinaryQuotientImage e U then
            (if B.val ≤ quadraticCoordinateAnnihilator e q U then
              Y ^ finrank (ZMod 2) B.val *
                ((2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.val) *
                  (2 : ℝ) ^ (s * finrank (ZMod 2) U)) else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      split_ifs with hU
      · rw [Finset.mul_sum, weighted_sum_nonzero_below_eq_indicator
          (quadraticCoordinateAnnihilator e q U)
          (fun B ↦ (2 : ℝ) ^ (s * finrank (ZMod 2) U) * (Y ^ finrank (ZMod 2) B *
            (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)))]
        apply Finset.sum_congr rfl
        intro B _
        split_ifs <;> ring
      · simp [hU]
    _ = ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if FullBinaryQuotientImage e U then
            (if B.val ≤ quadraticCoordinateAnnihilator e q U then
              Y ^ finrank (ZMod 2) B.val *
                ((2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.val) *
                  (2 : ℝ) ^ (s * finrank (ZMod 2) U)) else 0)
          else 0 :=
      Finset.sum_comm
    _ = _ := by
      unfold scaledWeightedIncidence
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro U _
      by_cases h1 : FullBinaryQuotientImage e U
      · by_cases h2 : B.val ≤ quadraticCoordinateAnnihilator e q U
        · rw [if_pos h1, if_pos h2, if_pos ((fullQuadraticSubspace_iff e B.1 q U).mpr ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2,
            if_neg (fun h ↦ h2 ((fullQuadraticSubspace_iff e B.1 q U).mp h).2)]
      · rw [if_neg h1, if_neg (fun h ↦ h1 ((fullQuadraticSubspace_iff e B.1 q U).mp h).1)]

end Incidence

/-- For a critical profile, `∑_V 2^{s dim V}` times the weighted incidences of the transported
image of `V` is `O(2^{(a+1)^2/3} G_R(s) 2^{-(c2/2 + v4 + e8)})` when `72 X^{256} ≤ 2^a`. -/
theorem sum_weightedCriticalSmallWeight_le (p : CriticalProfile) (s : ℕ)
    [Fintype (Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients))]
    (X a : ℝ) (hX : 0 ≤ X) (hXa : 72 * X ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
        (2 : ℝ) ^ (s * finrank (ZMod 2) V) * criticalSmallWeight p X V ≤
      scaledWeightedConstant s a * (weightedGaussianSum s p.rank : ℝ) *
        (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
  have hreindex : ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
      (2 : ℝ) ^ (s * finrank (ZMod 2) V) * criticalSmallWeight p X V =
      ∑ U : Submodule (ZMod 2)
          (Fin (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p)) → ZMod 2),
        (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
        (if FullBinaryQuotientImage (criticalProfileChart p) U then
          ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
            B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p) U ∧
              B ≠ ⊥},
            (X ^ 256) ^ finrank (ZMod 2) B.val *
              (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.val) else 0) := by
    refine Fintype.sum_equiv (Submodule.orderIsoMapComap (criticalImageEquiv p)).toEquiv _ _ ?_
    intro V
    show (2 : ℝ) ^ (s * finrank (ZMod 2) V) * criticalSmallWeight p X V =
      (2 : ℝ) ^ (s * finrank (ZMod 2) (V.map (criticalImageEquiv p).toLinearMap)) *
      (if FullBinaryQuotientImage (criticalProfileChart p)
        (V.map (criticalImageEquiv p).toLinearMap) then
      ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
        B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p)
          (V.map (criticalImageEquiv p).toLinearMap) ∧ B ≠ ⊥},
        (X ^ 256) ^ finrank (ZMod 2) B.val *
          (2 : ℝ) ^ (finrank (ZMod 2) (V.map (criticalImageEquiv p).toLinearMap) *
            finrank (ZMod 2) B.val) else 0)
    rw [LinearEquiv.finrank_map_eq]
    rfl
  rw [hreindex, scaledWeightedIncidence_eq_byImage]
  have h := scaledWeightedIncidence_le (X ^ 256) a (by positivity) hXa s (criticalProfileChart p)
    (criticalProfileForms p) (fun i ↦ criticalFactorQuadratic_nonsingular _)
    (fun i ↦ criticalFactorSpace_finrank_ge_two _)
    (fun i ↦ criticalFactorQuadratic_isometry_card_le _)
  have hloss := criticalProfile_product_loss p
  rw [Fintype.card_eq_nat_card] at h hloss
  rw [hloss] at h
  refine h.trans (le_of_eq ?_)
  rw [criticalProfile_product_rank]

end SymmetricSubgroupAsymptotics
