module

public import SymmetricSubgroupAsymptotics.Counting.CriticalProducts
public import SymmetricSubgroupAsymptotics.OrderMoments.CanonicalLiftOrderSum

@[expose] public section

/-!
# Noncanonical subgroups of a central binary extension, weighted by their order

A subgroup `H` that does not contain the kernel of `π` has order at most
`|ker π| 2^{dim U}`, where `U` is its image. So the weighted count of the noncanonical
subgroups is at most `|ker π|^s` times the incidence sum of the unweighted count with the
extra factor `2^{s dim U}` (`fullNoncanonical_orderSum_le`). Since
`k(R-k) + sk = k(R+s-k)`, that sum is the unweighted kernel sum at rank `R + s`, and it is
`O(G_R(s) 2^{-(R/2 - t)})` (`weightedQuadraticIncidence_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

attribute [local instance] Fintype.ofFinite

/-- A subgroup has order at most `|ker π|` times the order of its image. -/
theorem card_le_ker_mul_map {G Q : Type*} [Group G] [Group Q] [Finite G]
    {π : G →* Q} (hπ : Function.Surjective π) (H : Subgroup G) :
    Nat.card H ≤ Nat.card π.ker * Nat.card (H.map π) := by
  rw [← card_comap_of_surjective hπ]
  exact Subgroup.card_le_of_le (Subgroup.le_comap_map π H)

/-- The weighted incidence sum: the unweighted one with the factor `2^{s dim U}`. -/
def weightedExceptionalGaussianSum (s R t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R + 1), (binaryGaussianCoefficient R k : ℝ) * (2 : ℝ) ^ (s * k) *
    ∑ l ∈ Finset.Icc 1 t, (binaryGaussianCoefficient t l : ℝ) * (72 : ℝ) ^ l /
      (2 : ℝ) ^ (k * l)

private theorem weightedExceptionalGaussian_term_le (s R t k l : ℕ) (hk : k ≤ R)
    (hl : l ≤ t) :
    (binaryGaussianCoefficient R k : ℝ) * (2 : ℝ) ^ (s * k) *
        ((binaryGaussianCoefficient t l : ℝ) * (72 : ℝ) ^ l / (2 : ℝ) ^ (k * l)) ≤
      (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s) *
        ((72 : ℝ) ^ l * (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) -
          (gaussianPower (R + s) : ℝ) - (l : ℝ) * ((k : ℝ) - t + l))) := by
  have hR := binaryGaussianCoefficient_le_quadratic R k hk
  have ht := binaryGaussianCoefficient_le_quadratic t l hl
  have ht0 : (0 : ℝ) ≤ binaryGaussianCoefficient t l := by
    exact_mod_cast (binaryGaussianCoefficient_pos hl).le
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (s * k) * ((72 : ℝ) ^ l / (2 : ℝ) ^ (k * l)) := by positivity
  calc
    _ = (binaryGaussianCoefficient R k : ℝ) * (binaryGaussianCoefficient t l : ℝ) *
        ((2 : ℝ) ^ (s * k) * ((72 : ℝ) ^ l / (2 : ℝ) ^ (k * l))) := by ring
    _ ≤ (eulerProduct⁻¹ * (2 : ℝ) ^ (k * (R - k))) *
        (eulerProduct⁻¹ * (2 : ℝ) ^ (l * (t - l))) *
        ((2 : ℝ) ^ (s * k) * ((72 : ℝ) ^ l / (2 : ℝ) ^ (k * l))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hR ht ht0 (by positivity [euler_positive])) hp
    _ = _ := by
      have hpow : (2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (s * k) /
          (2 : ℝ) ^ (k * l) =
          (2 : ℝ) ^ gaussianPower (R + s) *
            (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) - (gaussianPower (R + s) : ℝ) -
              (l : ℝ) * ((k : ℝ) - t + l)) := by
        simp only [← Real.rpow_natCast]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast [Nat.cast_sub hk, Nat.cast_sub hl]
        ring
      calc
        _ = (eulerProduct⁻¹) ^ 2 * (72 : ℝ) ^ l *
            ((2 : ℝ) ^ (k * (R - k)) * (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (s * k) /
              (2 : ℝ) ^ (k * l)) := by ring
        _ = _ := by rw [hpow]; ring

/-- The weighted incidence sum is the kernel sum at rank `R + s`. -/
theorem weightedExceptionalGaussianSum_le (s R t : ℕ) (hd : 0 ≤ (R : ℝ) / 2 - t) :
    weightedExceptionalGaussianSum s R t ≤
      (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s) *
        (((2 : ℝ) ^ (66 : ℕ) * halfLatticeGaussianSum) *
          (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t))) := by
  set A : ℝ := (eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s)
  have hA : 0 ≤ A := by positivity
  have hd' : 0 ≤ ((R + s : ℕ) : ℝ) / 2 - t := by
    push_cast
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  let F : ℕ → ℕ → ℝ := fun l k => (72 : ℝ) ^ l * (2 : ℝ) ^ ((k : ℝ) * (((R + s : ℕ) : ℝ) - k) -
    (gaussianPower (R + s) : ℝ) - (l : ℝ) * ((k : ℝ) - t + l))
  unfold weightedExceptionalGaussianSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + 1), A * F l k := by
      apply Finset.sum_le_sum
      intro l hl
      apply Finset.sum_le_sum
      intro k hk
      exact weightedExceptionalGaussian_term_le s R t k l (by simpa [Nat.lt_succ_iff] using hk)
        (Finset.mem_Icc.mp hl).2
    _ ≤ ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + s + 1), A * F l k := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ _
        exact mul_nonneg hA (by positivity)
    _ = A * ∑ l ∈ Finset.Icc 1 t, ∑ k ∈ Finset.range (R + s + 1), F l k := by
      simp_rw [Finset.mul_sum]
    _ ≤ A * (((2 : ℝ) ^ (66 : ℕ) * halfLatticeGaussianSum) *
          (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t))) :=
      mul_le_mul_of_nonneg_left (exceptionalIncidence_kernel_sum_le (R + s) t hd') hA

/-- The constant of the noncanonical relative bound. -/
def noncanonicalOrderConstant (s : ℕ) : ℝ :=
  (2 : ℝ) ^ (66 : ℕ) * halfLatticeGaussianSum * (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4) /
    eulerProduct ^ 4

theorem noncanonicalOrderConstant_pos (s : ℕ) : 0 < noncanonicalOrderConstant s := by
  unfold noncanonicalOrderConstant
  have := euler_positive
  have := halfLatticeGaussianSum_pos
  positivity

/-- Relative to `G_R(s)`, the weighted incidence sum decays like `2^{-(R/2 - t)}`. -/
theorem weightedExceptionalGaussianSum_relative_le (s R t : ℕ) (hd : 0 ≤ (R : ℝ) / 2 - t) :
    eulerProduct⁻¹ * weightedExceptionalGaussianSum s R t ≤
      noncanonicalOrderConstant s * weightedGaussianSum s R *
        (2 : ℝ) ^ (-((R : ℝ) / 2 - t)) := by
  have hφ := euler_positive
  have hH := halfLatticeGaussianSum_pos
  have h1 := weightedExceptionalGaussianSum_le s R t hd
  have hlow := weightedGaussianSum_lower s R
  have hgp : (2 : ℝ) ^ gaussianPower (R + s) ≤ (2 : ℝ) ^ ((((R : ℝ) + s) ^ 2) / 4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [gaussianPower_quadratic]
    push_cast
    have : (0 : ℝ) ≤ ((R + s) % 2 : ℕ) := Nat.cast_nonneg _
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
  set E := (2 : ℝ) ^ (((R : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * R / 2)
  set K := (2 : ℝ) ^ ((1 : ℝ) / 4 + (s : ℝ) ^ 2 / 4)
  set D := (2 : ℝ) ^ (-((R : ℝ) / 2 - t))
  set C := (2 : ℝ) ^ (66 : ℕ) * halfLatticeGaussianSum
  have hE : E ≤ (weightedGaussianSum s R : ℝ) / eulerProduct := by
    rw [le_div_iff₀ hφ]
    linarith
  have hK : 0 ≤ K := by positivity
  have hD : 0 ≤ D := by positivity
  have hC : 0 ≤ C := by positivity
  calc
    _ ≤ eulerProduct⁻¹ * ((eulerProduct⁻¹) ^ 2 * (2 : ℝ) ^ gaussianPower (R + s) *
        (C * (2 : ℝ) ^ (-(((R + s : ℕ) : ℝ) / 2 - t)))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ eulerProduct⁻¹ * ((eulerProduct⁻¹) ^ 2 * (E * K) * (C * D)) := by
      gcongr
      exact hsplit ▸ hgp
    _ ≤ eulerProduct⁻¹ * ((eulerProduct⁻¹) ^ 2 * ((weightedGaussianSum s R : ℝ) /
        eulerProduct * K) * (C * D)) := by gcongr
    _ = _ := by
      have hconst : noncanonicalOrderConstant s = C * K / eulerProduct ^ 4 := rfl
      rw [hconst]
      field_simp

section Incidence

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod 2) W]
  [FiniteDimensional (ZMod 2) W] [Finite W]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)]

/-- The weighted incidences over actual subspaces. -/
def weightedQuadraticIncidence (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) : ℝ :=
  ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      if FullQuadraticSubspace e B.1 q U then
        (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.1) *
          (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) else 0

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
private theorem weighted_rank_term {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (s k : ℕ) :
    (∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) U = k},
      if FullQuadraticSubspace e B q U.1 then
        (2 : ℝ) ^ (Module.finrank (ZMod 2) U.1 * Module.finrank (ZMod 2) B) *
          (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) else 0) =
      (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
        Module.finrank (ZMod 2) U = k ∧ FullQuadraticSubspace e B q U} : ℝ) *
        ((2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) * (2 : ℝ) ^ (s * k)) := by
  calc
    _ = ∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) U = k},
        if FullQuadraticSubspace e B q U.1 then
          (2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) * (2 : ℝ) ^ (s * k) else 0 := by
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
theorem weightedQuadraticIncidence_le_gaussian (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hq : ∀ i, (q i).polarBilin.SeparatingLeft)
    (hv : ∀ i, 2 ≤ Module.finrank (ZMod 2) (V i))
    (hM : ∀ i, Nat.card ((q i).IsometryEquiv (q i)) ≤ 72) :
    weightedQuadraticIncidence s e q ≤
      eulerProduct⁻¹ * weightedExceptionalGaussianSum s R (Fintype.card ι) := by
  unfold weightedQuadraticIncidence
  rw [binary_nonzero_subspace_sum_by_rank (fun B =>
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      if FullQuadraticSubspace e B q U then
        (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B) *
          (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) else 0)]
  simp only [Module.finrank_pi]
  have hterm : ∀ l ∈ Finset.Icc 1 (Fintype.card ι),
      ∀ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // Module.finrank (ZMod 2) B = l},
      (∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        if FullQuadraticSubspace e B.1 q U then
          (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.1) *
            (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) else 0) ≤
      ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) *
        (2 : ℝ) ^ (s * k) * ((72 : ℝ) ^ l / (2 : ℝ) ^ (k * l)) := by
    intro l _ B
    rw [binary_subspace_sum_by_rank]
    simp only [Module.finrank_pi, Fintype.card_fin]
    apply Finset.sum_le_sum
    intro k hk
    rw [weighted_rank_term e q B.1 s k, B.2]
    have h := fullQuadraticSubspace_count_le (by simpa [Nat.lt_succ_iff] using hk) e B.1 q hq hv
      72 hM
    rw [B.2] at h
    calc
      _ ≤ (eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) * ((72 : ℕ) : ℝ) ^ l /
          (2 : ℝ) ^ (2 * k * l)) * ((2 : ℝ) ^ (k * l) * (2 : ℝ) ^ (s * k)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        have hp : (2 : ℝ) ^ (2 * k * l) = (2 : ℝ) ^ (k * l) * (2 : ℝ) ^ (k * l) := by
          rw [← pow_add]
          congr 1
          ring
        rw [hp]
        have hn : (2 : ℝ) ^ (k * l) ≠ 0 := by positivity
        push_cast
        field_simp
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ _B : {B : Submodule (ZMod 2) (ι → ZMod 2) // Module.finrank (ZMod 2) B = l},
          ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * (binaryGaussianCoefficient R k : ℝ) *
            (2 : ℝ) ^ (s * k) * ((72 : ℝ) ^ l / (2 : ℝ) ^ (k * l)) :=
      Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun B _ => hterm l hl B
    _ = ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ k ∈ Finset.range (R + 1), eulerProduct⁻¹ * ((binaryGaussianCoefficient R k : ℝ) *
          (2 : ℝ) ^ (s * k) * ((binaryGaussianCoefficient (Fintype.card ι) l : ℝ) *
            (72 : ℝ) ^ l / (2 : ℝ) ^ (k * l))) := by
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
      unfold weightedExceptionalGaussianSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.mul_sum]

/-- The weighted incidences, relative to `G_R(s)`. -/
theorem weightedQuadraticIncidence_le (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hq : ∀ i, (q i).polarBilin.SeparatingLeft)
    (hv : ∀ i, 2 ≤ Module.finrank (ZMod 2) (V i))
    (hM : ∀ i, Nat.card ((q i).IsometryEquiv (q i)) ≤ 72) :
    weightedQuadraticIncidence s e q ≤
      noncanonicalOrderConstant s * weightedGaussianSum s R *
        (2 : ℝ) ^ (-((R : ℝ) / 2 - Fintype.card ι)) :=
  (weightedQuadraticIncidence_le_gaussian s e q hq hv hM).trans
    (weightedExceptionalGaussianSum_relative_le s R _ (quadratic_profile_gap_nonneg e hv))

private theorem sum_subtype_eq_indicator {A : Type*} [Fintype A]
    (p : A → Prop) (f : A → ℝ) :
    (∑ a : {a // p a}, f a.val) = ∑ a, if p a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm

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
    _ = _ := sum_subtype_eq_indicator
      (fun B : {B : Submodule (ZMod 2) E // B ≠ ⊥} ↦ B.val ≤ A) (fun B ↦ f B.val)

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
/-- The weighted incidences, grouped by the image subspace. -/
theorem weightedQuadraticIncidence_eq_byImage (s : ℕ) {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) :
    ∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // FullBinaryQuotientImage e U},
        (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) *
          ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) //
            B ≤ quadraticCoordinateAnnihilator e q U.1 ∧ B ≠ ⊥},
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U.1 * Module.finrank (ZMod 2) B.val) =
      weightedQuadraticIncidence s e q := by
  calc
    _ = ∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // FullBinaryQuotientImage e U},
        ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
          if B.val ≤ quadraticCoordinateAnnihilator e q U.val then
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U.val * Module.finrank (ZMod 2) B.val) *
              (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.mul_sum]
      rw [sum_nonzero_below_eq_indicator (quadraticCoordinateAnnihilator e q U.val)
        (fun B : Submodule (ZMod 2) (ι → ZMod 2) ↦
          (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) *
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U.val * Module.finrank (ZMod 2) B))]
      apply Finset.sum_congr rfl
      intro B _
      split_ifs <;> ring
    _ = ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
        ∑ U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // FullBinaryQuotientImage e U},
          if B.val ≤ quadraticCoordinateAnnihilator e q U.val then
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U.val * Module.finrank (ZMod 2) B.val) *
              (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) else 0 :=
      Finset.sum_comm
    _ = ∑ B : {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥},
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if FullBinaryQuotientImage e U then
            if B.val ≤ quadraticCoordinateAnnihilator e q U then
              (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.val) *
                (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      exact sum_subtype_eq_indicator (FullBinaryQuotientImage e)
        (fun U : Submodule (ZMod 2) (Fin R → ZMod 2) ↦
          if B.val ≤ quadraticCoordinateAnnihilator e q U then
            (2 : ℝ) ^ (Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) B.val) *
              (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) else 0)
    _ = _ := by
      unfold weightedQuadraticIncidence
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro U _
      simp only [fullQuadraticSubspace_iff, FullBinaryQuotientImage]
      split_ifs <;> simp_all

/-- The noncanonical subgroups weighted by `|H|^s`: at most `|ker π|^s` times the weighted
incidences. -/
theorem fullNoncanonical_orderSum_le {G : Type*} [Group G] [Finite G] {R : ℕ}
    (π : G →* Multiplicative (Fin R → ZMod 2)) (hπ : Function.Surjective π)
    (κ : Multiplicative (ι → ZMod 2) ≃* π.ker) (hcentral : π.ker ≤ Subgroup.center G)
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G, binarySquareCoordinate π κ g = fun i ↦ q i ((e (π g).toAdd).2 i))
    (s : ℕ) :
    ∑ᶠ H : FullNoncanonicalBinarySubgroup π e, (Nat.card H.1 : ℝ) ^ s ≤
      (Nat.card π.ker : ℝ) ^ s * weightedQuadraticIncidence s e q := by
  let Fam := fun U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // FullBinaryQuotientImage e U} =>
    {H : Subgroup G // H.map π = U.val.toAddSubgroup.toSubgroup ∧ ¬ π.ker ≤ H}
  rw [← finsum_comp_equiv (fullNoncanonicalBinarySubgroupEquiv π e)
      (f := fun H : FullNoncanonicalBinarySubgroup π e => (Nat.card H.1 : ℝ) ^ s),
    finsum_sigma_eq (B := Fam)
      (fun p => (Nat.card ((fullNoncanonicalBinarySubgroupEquiv π e) p).1 : ℝ) ^ s),
    ← weightedQuadraticIncidence_eq_byImage, Finset.mul_sum, ← finsum_eq_sum_of_fintype]
  apply finsum_le_finsum_of_le
  intro U
  calc
    _ ≤ ∑ᶠ _H : Fam U, ((Nat.card π.ker : ℝ) * (2 : ℝ) ^ Module.finrank (ZMod 2) U.1) ^ s := by
      apply finsum_le_finsum_of_le
      intro H
      change (Nat.card H.1 : ℝ) ^ s ≤ _
      have h := card_le_ker_mul_map hπ H.1
      rw [H.2.1, card_binarySubgroup] at h
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) s
    _ = (Nat.card (Fam U) : ℝ) * ((Nat.card π.ker : ℝ) ^ s *
        (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1)) := by
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, mul_pow, ← pow_mul, mul_comm (Module.finrank (ZMod 2) U.1) s]
    _ = _ := by
      rw [binary_image_noncanonical_lifts_count_quadratic π hπ κ hcentral e q hsq U.1]
      ring

end Incidence

variable {ι : Type*} [Fintype ι]

/-- The critical products: the noncanonical subgroups that are full on every nonabelian
factor, weighted by `|H|^s`. -/
theorem criticalProduct_noncanonical_full_orderSum_le (a : ℕ) (d : ι → Bool) (s : ℕ) :
    ∑ᶠ H : CriticalProductNoncanonicalFull a d, (Nat.card H.1 : ℝ) ^ s ≤
      (Nat.card (criticalProductQuotient a d).ker : ℝ) ^ s *
        (noncanonicalOrderConstant s * weightedGaussianSum s (criticalProductRank a d) *
          (2 : ℝ) ^ (-((criticalProductRank a d : ℝ) / 2 - Fintype.card ι))) := by
  have hinj : Function.Injective (fun H : CriticalProductNoncanonicalFull a d ↦
      (⟨H.1, H.2.1, criticalProduct_full_quotient_image a d H.1 H.2.2⟩ :
        FullNoncanonicalBinarySubgroup (criticalProductQuotient a d)
          (criticalProductChart a d))) := by
    intro H K h
    exact Subtype.ext (congrArg (fun L : FullNoncanonicalBinarySubgroup
      (criticalProductQuotient a d) (criticalProductChart a d) ↦ L.val) h)
  calc
    _ ≤ ∑ᶠ H : FullNoncanonicalBinarySubgroup (criticalProductQuotient a d)
        (criticalProductChart a d), (Nat.card H.1 : ℝ) ^ s :=
      finsum_le_of_injective hinj (fun _ => by positivity) (fun _ => le_rfl)
    _ ≤ (Nat.card (criticalProductQuotient a d).ker : ℝ) ^ s *
        weightedQuadraticIncidence s (criticalProductChart a d)
          (fun i ↦ criticalFactorQuadratic (d i)) :=
      fullNoncanonical_orderSum_le
        (criticalProductQuotient a d) (criticalProductQuotient_surjective a d)
        (criticalProductKernelChart a d) (criticalProductQuotient_ker_central a d)
        (criticalProductChart a d) (fun i ↦ criticalFactorQuadratic (d i))
        (criticalProduct_square_coordinate a d) s
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weightedQuadraticIncidence_le s _ _
        (fun i ↦ criticalFactorQuadratic_nonsingular (d i))
        (fun i ↦ criticalFactorSpace_finrank_ge_two (d i))
        (fun i ↦ criticalFactorQuadratic_isometry_card_le (d i))) (by positivity)

end SymmetricSubgroupAsymptotics.OrderMoments

end
