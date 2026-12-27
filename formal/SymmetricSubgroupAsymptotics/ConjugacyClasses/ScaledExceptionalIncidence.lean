module

public import SymmetricSubgroupAsymptotics.Counting.PhysicalExceptionalBound
public import SymmetricSubgroupAsymptotics.Counting.RetainedQuadraticAnnihilator
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ExceptionalIncidence

@[expose] public section

/-!
# Exceptional incidences with a weight on the relation dimension

The incidence sum of `exceptionalQuadraticIncidence` with an extra factor `Y^{dim B}` on each
relation subspace `B` still decays like `2^{-(R/2 - t)}` relative to the Gaussian sum `G_R`. The
constant `2^{64}` becomes `2^{(a+1)^2/3}` when `72 Y ≤ 2^a` (`scaledQuadraticIncidence_le`),
because the maximum of `(a+1) l - 3 l^2/4` over `l` is `(a+1)^2/3` (`scaledRelation_kernel_le`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

/-- The relation weight `c^l` is absorbed by the kernel when `c ≤ 2^a`. -/
theorem scaledRelation_kernel_le (c a d : ℝ) (hc : 0 ≤ c) (hca : c ≤ (2 : ℝ) ^ a) (hd : 0 ≤ d)
    (l : ℕ) (hl : 1 ≤ l) :
    c ^ l * (2 : ℝ) ^ (-(l : ℝ) * d - 3 * (l : ℝ) ^ 2 / 4) ≤
      (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * (2 : ℝ) ^ (-d) * (1 / 2 : ℝ) ^ l := by
  have hp : c ^ l ≤ (2 : ℝ) ^ (a * l) := by
    calc
      _ ≤ ((2 : ℝ) ^ a) ^ l := pow_le_pow_left₀ hc hca l
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have he : a * l + (-(l : ℝ) * d - 3 * (l : ℝ) ^ 2 / 4) ≤ (a + 1) ^ 2 / 3 + -d + -(l : ℝ) := by
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hld : d ≤ (l : ℝ) * d := by nlinarith
    nlinarith [sq_nonneg (3 * (l : ℝ) - 2 * (a + 1))]
  have hhalf : (1 / 2 : ℝ) ^ l = (2 : ℝ) ^ (-(l : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  calc
    _ ≤ (2 : ℝ) ^ (a * l) * (2 : ℝ) ^ (-(l : ℝ) * d - 3 * (l : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (2 : ℝ) ^ (a * l + (-(l : ℝ) * d - 3 * (l : ℝ) ^ 2 / 4)) :=
      (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ ((a + 1) ^ 2 / 3 + -d + -(l : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = _ := by
      rw [hhalf, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

/-- The double sum of the incidence exponent with relation weight `c^l`. -/
theorem scaledIncidence_kernel_sum_le (R t : ℕ) (c a : ℝ) (hc : 0 ≤ c)
    (hca : c ≤ (2 : ℝ) ^ a) (hd : 0 ≤ (R : ℝ) / 2 - t) :
    ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + 1),
      c ^ l * (2 : ℝ) ^ ((k : ℝ) * ((R : ℝ) - k) -
        (gaussianPower R : ℝ) - (l : ℝ) * ((k : ℝ) - t + l)) ≤
      (4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum) *
        (2 : ℝ) ^ (-((R : ℝ) / 2 - t)) := by
  let d : ℝ := (R : ℝ) / 2 - t
  have hp : (2 : ℝ) ^ ((R % 2 : ℕ) / 4 : ℝ) ≤ 2 := by
    have hr : ((R % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show R % 2 ≤ 1 by omega)
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have hterm (l : ℕ) (hl : l ∈ Finset.Icc 1 t) (k : ℕ) :
      c ^ l * (2 : ℝ) ^ ((k : ℝ) * ((R : ℝ) - k) -
        (gaussianPower R : ℝ) - (l : ℝ) * ((k : ℝ) - t + l)) ≤
      (2 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * (2 : ℝ) ^ (-d) * (1 / 2 : ℝ) ^ l) *
        (2 : ℝ) ^ (-((k : ℝ) + (l : ℝ) / 2 - (R : ℝ) / 2) ^ 2) := by
    have hrel := scaledRelation_kernel_le c a d hc hca hd l (Finset.mem_Icc.mp hl).1
    rw [exceptionalIncidence_exponent]
    have he : (R % 2 : ℕ) / 4 -
        ((k : ℝ) + (l : ℝ) / 2 - (R : ℝ) / 2) ^ 2 -
        (l : ℝ) * ((R : ℝ) / 2 - t) - 3 * (l : ℝ) ^ 2 / 4 =
        ((R % 2 : ℕ) / 4 : ℝ) +
        (-(l : ℝ) * d - 3 * (l : ℝ) ^ 2 / 4) +
        (-((k : ℝ) + (l : ℝ) / 2 - (R : ℝ) / 2) ^ 2) := by dsimp [d]; ring
    rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc
      _ = (2 : ℝ) ^ ((R % 2 : ℕ) / 4 : ℝ) *
          (c ^ l * (2 : ℝ) ^ (-(l : ℝ) * d - 3 * (l : ℝ) ^ 2 / 4)) *
          (2 : ℝ) ^ (-((k : ℝ) + (l : ℝ) / 2 - (R : ℝ) / 2) ^ 2) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ ((a + 1) ^ 2 / 3) * (2 : ℝ) ^ (-d) * (1 / 2 : ℝ) ^ l) *
          (2 : ℝ) ^ (-((k : ℝ) + (l : ℝ) / 2 - (R : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hp hrel (by positivity) (by norm_num))
          (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 t,
        (2 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * (2 : ℝ) ^ (-d) * (1 / 2 : ℝ) ^ l) *
          halfLatticeGaussianSum := by
      apply Finset.sum_le_sum
      intro l hl
      calc
        _ ≤ ∑ k ∈ Finset.range (R + 1),
            (2 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * (2 : ℝ) ^ (-d) * (1 / 2 : ℝ) ^ l) *
            (2 : ℝ) ^ (-((k : ℝ) + (l : ℝ) / 2 - (R : ℝ) / 2) ^ 2) :=
          Finset.sum_le_sum (fun k _ ↦ hterm l hl k)
        _ = _ := by rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (shiftedGaussian_sum_le R l _)
          (by positivity)
    _ = (2 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum * (2 : ℝ) ^ (-d)) *
        ∑ l ∈ Finset.Icc 1 t, (1 / 2 : ℝ) ^ l := by
      rw [Finset.mul_sum]; congr 1; ext l; ring
    _ ≤ (2 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum * (2 : ℝ) ^ (-d)) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity [halfLatticeGaussianSum_pos])
      calc
        _ ≤ ∑' l : ℕ, (1 / 2 : ℝ) ^ l :=
          summable_geometric_two.sum_le_tsum _ (fun _ _ ↦ by positivity)
        _ = 2 := tsum_geometric_two
    _ = _ := by dsimp [d]; ring

/-- The complete incidence sum with relation weight `c^l`. -/
def scaledGaussianSum (c : ℝ) (R t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R + 1), (binaryGaussianCoefficient R k : ℝ) *
    ∑ l ∈ Finset.Icc 1 t, (binaryGaussianCoefficient t l : ℝ) * c ^ l / (2 : ℝ) ^ (k * l)

private theorem scaledGaussian_term_le (c : ℝ) (hc : 0 ≤ c) (R t k l : ℕ) (hk : k ≤ R)
    (hl : l ≤ t) :
    (binaryGaussianCoefficient R k : ℝ) *
        ((binaryGaussianCoefficient t l : ℝ) * c ^ l / (2 : ℝ) ^ (k * l)) ≤
      (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower R *
        (c ^ l * (2 : ℝ) ^ ((k : ℝ) * ((R : ℝ) - k) - (gaussianPower R : ℝ) -
          (l : ℝ) * ((k : ℝ) - t + l))) := by
  have hR := binaryGaussianCoefficient_le_quadratic R k hk
  have ht := binaryGaussianCoefficient_le_quadratic t l hl
  have ht0 : (0 : ℝ) ≤ binaryGaussianCoefficient t l := by
    exact_mod_cast (binaryGaussianCoefficient_pos hl).le
  have hp : (0 : ℝ) ≤ c ^ l / (2 : ℝ) ^ (k * l) := by positivity
  calc
    _ = (binaryGaussianCoefficient R k : ℝ) * (binaryGaussianCoefficient t l : ℝ) *
        (c ^ l / (2 : ℝ) ^ (k * l)) := by ring
    _ ≤ (eulerProduct⁻¹ * (2 : ℝ) ^ (k * (R - k))) *
        (eulerProduct⁻¹ * (2 : ℝ) ^ (l * (t - l))) *
        (c ^ l / (2 : ℝ) ^ (k * l)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hR ht ht0 (by positivity [euler_positive])) hp
    _ = _ := by
      have hpow : (2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) / (2 : ℝ) ^ (k * l) =
          (2 : ℝ) ^ gaussianPower R *
            (2 : ℝ) ^ ((k : ℝ) * ((R : ℝ) - k) - (gaussianPower R : ℝ) -
              (l : ℝ) * ((k : ℝ) - t + l)) := by
        simp only [← Real.rpow_natCast]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast [Nat.cast_sub hk, Nat.cast_sub hl]
        ring
      calc
        _ = (eulerProduct⁻¹) ^ 2 * c ^ l *
            ((2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) / (2 : ℝ) ^ (k * l)) := by ring
        _ = _ := by rw [hpow]; ring

/-- The weighted incidence sum decays like `2^{-(R/2 - t)}` relative to `G_R`. -/
theorem scaledGaussianSum_le (c a : ℝ) (hc : 0 ≤ c) (hca : c ≤ (2 : ℝ) ^ a) (R t : ℕ)
    (hd : 0 ≤ (R : ℝ) / 2 - t) :
    scaledGaussianSum c R t ≤
      (4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum / eulerProduct ^ 3) *
        (binaryGaussianSum R : ℝ) * (2 : ℝ) ^ (-((R : ℝ) / 2 - t)) := by
  let A : ℝ := (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower R
  let C : ℝ := 4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity [halfLatticeGaussianSum_pos]
  have hpow : (2 : ℝ) ^ gaussianPower R ≤ (binaryGaussianSum R : ℝ) / eulerProduct := by
    apply (le_div_iff₀ euler_positive).mpr
    simpa only [mul_comm] using quadratic_le_binaryGaussianSum R
  unfold scaledGaussianSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + 1), A *
        (c ^ l * (2 : ℝ) ^ ((k : ℝ) * ((R : ℝ) - k) - (gaussianPower R : ℝ) -
          (l : ℝ) * ((k : ℝ) - t + l))) := by
      apply Finset.sum_le_sum
      intro l hl
      apply Finset.sum_le_sum
      intro k hk
      exact scaledGaussian_term_le c hc R t k l (by simpa [Nat.lt_succ_iff] using hk)
        (Finset.mem_Icc.mp hl).2
    _ = A * (∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + 1),
        c ^ l * (2 : ℝ) ^ ((k : ℝ) * ((R : ℝ) - k) - (gaussianPower R : ℝ) -
          (l : ℝ) * ((k : ℝ) - t + l))) := by simp_rw [Finset.mul_sum]
    _ ≤ A * (C * (2 : ℝ) ^ (-((R : ℝ) / 2 - t))) :=
      mul_le_mul_of_nonneg_left (scaledIncidence_kernel_sum_le R t c a hc hca hd) hA
    _ = ((eulerProduct⁻¹) ^ 2 * C * (2 : ℝ) ^ (-((R : ℝ) / 2 - t))) *
        (2 : ℝ) ^ gaussianPower R := by dsimp [A]; ring
    _ ≤ ((eulerProduct⁻¹) ^ 2 * C * (2 : ℝ) ^ (-((R : ℝ) / 2 - t))) *
        ((binaryGaussianSum R : ℝ) / eulerProduct) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      dsimp [C]
      field_simp

section Incidence

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod 2) W]
  [FiniteDimensional (ZMod 2) W] [Finite W]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)]

/-- The incidences with relation weight `Y^{dim B}`. -/
def scaledQuadraticIncidence (Y : ℝ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) : ℝ :=
  ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      if FullQuadraticSubspace e B.1 q U then
        Y ^ Module.finrank (ZMod 2) B.1 *
          (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.1) else 0

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
private theorem scaled_rank_term {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y : ℝ) (k : ℕ) :
    (∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) U = k},
      if FullQuadraticSubspace e B q U.1 then
        Y ^ Module.finrank (ZMod 2) B *
          (2 : ℝ) ^ (Module.finrank (ZMod 2) U.1 * Module.finrank (ZMod 2) B) else 0) =
      (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
        Module.finrank (ZMod 2) U = k ∧ FullQuadraticSubspace e B q U} : ℝ) *
        (Y ^ Module.finrank (ZMod 2) B * (2 : ℝ) ^ (k * Module.finrank (ZMod 2) B)) := by
  calc
    _ = ∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) U = k},
        if FullQuadraticSubspace e B q U.1 then
          Y ^ Module.finrank (ZMod 2) B * (2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) else 0 := by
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
        (fun U : Submodule (ZMod 2) (Fin R → ZMod 2) => Module.finrank (ZMod 2) U = k)
        (FullQuadraticSubspace e B q))

/-- The weighted incidences are bounded by the weighted Gaussian sum. -/
theorem scaledQuadraticIncidence_le_gaussian (Y : ℝ) (hY : 0 ≤ Y) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hq : ∀ i, (q i).polarBilin.SeparatingLeft)
    (hv : ∀ i, 2 ≤ Module.finrank (ZMod 2) (V i))
    (hM : ∀ i, Nat.card ((q i).IsometryEquiv (q i)) ≤ 72) :
    scaledQuadraticIncidence Y e q ≤
      eulerProduct⁻¹ * scaledGaussianSum (72 * Y) R (Fintype.card ι) := by
  unfold scaledQuadraticIncidence
  rw [binary_nonzero_subspace_sum_by_rank (fun B =>
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      if FullQuadraticSubspace e B q U then
        Y ^ Module.finrank (ZMod 2) B *
          (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B) else 0)]
  simp only [Module.finrank_pi]
  have hterm : ∀ l ∈ Finset.Icc 1 (Fintype.card ι),
      ∀ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // Module.finrank (ZMod 2) B = l},
      (∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        if FullQuadraticSubspace e B.1 q U then
          Y ^ Module.finrank (ZMod 2) B.1 *
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.1) else 0) ≤
      ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) *
        ((72 * Y) ^ l / (2 : ℝ) ^ (k * l)) := by
    intro l _ B
    rw [binary_subspace_sum_by_rank]
    simp only [Module.finrank_pi, Fintype.card_fin]
    apply Finset.sum_le_sum
    intro k hk
    rw [scaled_rank_term e q B.1 Y k, B.2]
    have h := fullQuadraticSubspace_count_le (by simpa [Nat.lt_succ_iff] using hk) e B.1 q hq hv
      72 hM
    rw [B.2] at h
    calc
      _ ≤ (eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) * ((72 : ℕ) : ℝ) ^ l /
          (2 : ℝ) ^ (2 * k * l)) * (Y ^ l * (2 : ℝ) ^ (k * l)) :=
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
        ∑ _B : {B : Submodule (ZMod 2) (ι → ZMod 2) // Module.finrank (ZMod 2) B = l},
          ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) *
            ((72 * Y) ^ l / (2 : ℝ) ^ (k * l)) :=
      Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun B _ => hterm l hl B
    _ = ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * ((binaryGaussianCoefficient R k : ℝ) *
          ((binaryGaussianCoefficient (Fintype.card ι) l : ℝ) *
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
      unfold scaledGaussianSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.mul_sum]

/-- The weighted incidences, relative to `G_R`. -/
theorem scaledQuadraticIncidence_le (Y a : ℝ) (hY : 0 ≤ Y) (hYa : 72 * Y ≤ (2 : ℝ) ^ a) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hq : ∀ i, (q i).polarBilin.SeparatingLeft)
    (hv : ∀ i, 2 ≤ Module.finrank (ZMod 2) (V i))
    (hM : ∀ i, Nat.card ((q i).IsometryEquiv (q i)) ≤ 72) :
    scaledQuadraticIncidence Y e q ≤
      (4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum / eulerProduct ^ 4) *
        (binaryGaussianSum R : ℝ) * (2 : ℝ) ^ (-((R : ℝ) / 2 - Fintype.card ι)) := by
  have hφ := euler_positive
  calc
    _ ≤ eulerProduct⁻¹ * scaledGaussianSum (72 * Y) R (Fintype.card ι) :=
      scaledQuadraticIncidence_le_gaussian Y hY e q hq hv hM
    _ ≤ eulerProduct⁻¹ * ((4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum /
          eulerProduct ^ 3) * (binaryGaussianSum R : ℝ) *
            (2 : ℝ) ^ (-((R : ℝ) / 2 - Fintype.card ι))) :=
      mul_le_mul_of_nonneg_left (scaledGaussianSum_le (72 * Y) a (by positivity) hYa R _
        (quadratic_profile_gap_nonneg e hv)) (inv_nonneg.mpr hφ.le)
    _ = _ := by
      field_simp

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
private theorem sum_nonzero_below_eq_indicator {E : Type*} [AddCommGroup E]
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
theorem scaledQuadraticIncidence_eq_byImage (Y : ℝ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        (if FullBinaryQuotientImage e U then
          ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) //
            B ≤ quadraticCoordinateAnnihilator e q U ∧ B ≠ ⊥},
            Y ^ Module.finrank (ZMod 2) B.val *
              (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.val) else 0) =
      scaledQuadraticIncidence Y e q := by
  calc
    _ = ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
          if FullBinaryQuotientImage e U then
            (if B.val ≤ quadraticCoordinateAnnihilator e q U then
              Y ^ Module.finrank (ZMod 2) B.val *
                (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.val) else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      split_ifs with hU
      · exact sum_nonzero_below_eq_indicator (quadraticCoordinateAnnihilator e q U)
          (fun B ↦ Y ^ Module.finrank (ZMod 2) B *
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B))
      · simp
    _ = ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if FullBinaryQuotientImage e U then
            (if B.val ≤ quadraticCoordinateAnnihilator e q U then
              Y ^ Module.finrank (ZMod 2) B.val *
                (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.val) else 0)
          else 0 :=
      Finset.sum_comm
    _ = _ := by
      unfold scaledQuadraticIncidence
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

end SymmetricSubgroupAsymptotics
