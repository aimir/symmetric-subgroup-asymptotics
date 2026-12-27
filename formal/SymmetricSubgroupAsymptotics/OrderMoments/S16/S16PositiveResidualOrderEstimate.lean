module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16OrderComparison
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16FinalFibreClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.CarrierBinOrderNumerics
public import SymmetricSubgroupAsymptotics.Binary.BinaryMixturePolynomialDecay

@[expose] public section

/-!
# The order-weighted positive S16 residual

The positive S16 residual subgroups of old support `C` are encoded jointly by a packed block
table and a physical target in a retained bin. A subgroup has order at most `(16!)^C` times
the order of its target, so

`∑ |H|^s ≤ (2N+2)^(20C) (16!)^(sC) ∑_b ∑_{K ∈ b} |K|^s`.

A retained bin of support `S` has `C ≤ 4S`, so the decoration is at most
`2^(D S log(N+2))`. The three weighted bin regimes absorb this factor, and there are only
polynomially many supports and bins.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16PositiveResidualOrderEstimate

open SymmetricSubgroupAsymptotics
open BinaryCarrierActualDecoratedTransport
open BinaryCarrierDecorationCode
open BinaryCarrierParameterProfiles
open BinaryCarrierParameterUnion
open BinaryDegreeEightSixteenPhysicalDecoration
open BinaryDegreeEightSixteenPhysicalEncoding
open CarrierBinOrderNumerics
open S16DirectFixedSupportClosure

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

local instance physicalFamilyFinite (R a T N : ℕ) :
    Finite (PhysicalFamily R a T (Fin (2 * N))) := by
  unfold PhysicalFamily AssembledOrbitProfilesOn
  infer_instance

local instance targetFinite (N Cold : ℕ) : Finite (Target N Cold) := by
  unfold Target
  infer_instance

/-! ## Finite sums -/

theorem finsum_prod_snd {A B : Type*} [Finite A] [Finite B] (w : B → ℝ) :
    ∑ᶠ z : A × B, w z.2 = (Nat.card A : ℝ) * ∑ᶠ b, w b := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem finsum_const_mul {B : Type*} [Finite B] (c : ℝ) (w : B → ℝ) :
    ∑ᶠ b, c * w b = c * ∑ᶠ b, w b := by
  letI := Fintype.ofFinite B
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]

/-- A weighted sum over a family with an injective key `(key, tgt)` is bounded by the number of
keys times the sum over targets, when each weight is controlled by its target. -/
theorem finsum_le_card_mul_finsum {A D T : Type*} [Finite D] [Finite T]
    (key : A → D) (tgt : A → T) (hinj : Function.Injective fun a ↦ (key a, tgt a))
    (v : A → ℝ) (u : T → ℝ) (c : ℝ) (hc : 0 ≤ c) (hu : ∀ t, 0 ≤ u t)
    (hvu : ∀ a, v a ≤ c * u (tgt a)) :
    ∑ᶠ a, v a ≤ (Nat.card D : ℝ) * (c * ∑ᶠ t, u t) :=
  calc
    ∑ᶠ a, v a ≤ ∑ᶠ z : D × T, c * u z.2 :=
      finsum_le_of_injective hinj (fun z ↦ mul_nonneg hc (hu z.2)) hvu
    _ = (Nat.card D : ℝ) * ∑ᶠ t, c * u t := finsum_prod_snd (fun t ↦ c * u t)
    _ = _ := by rw [finsum_const_mul]

/-! ## One support index -/

/-- The order sum of the physical family of one retained bin. -/
def binOrderSum (s N Cold : ℕ) (b : RetainedBin N Cold) : ℝ :=
  ∑ᶠ K : PhysicalFamily (N - binSupport b.1) b.1.1.1 b.1.1.2 (Fin (2 * N)),
    (Nat.card K.1 : ℝ) ^ s

theorem binOrderSum_nonneg (s N Cold : ℕ) (b : RetainedBin N Cold) :
    0 ≤ binOrderSum s N Cold b :=
  finsum_nonneg fun _ ↦ by positivity

theorem target_orderSum (s N Cold : ℕ) :
    ∑ᶠ t : Target N Cold, (Nat.card t.2.1 : ℝ) ^ s =
      ∑ b : RetainedBin N Cold, binOrderSum s N Cold b := by
  rw [finsum_sigma_eq (fun t : Target N Cold ↦ (Nat.card t.2.1 : ℝ) ^ s),
    finsum_eq_sum_of_fintype (α := RetainedBin N Cold)]
  rfl

theorem card_subgroup_pow_le (s : ℕ) {N : ℕ} (C : SupportIndex N)
    (H : S16DirectPhysicalTarget.Actual C) :
    (Nat.card (S16DirectPhysicalTarget.subgroup C H) : ℝ) ^ s ≤
      (Nat.factorial 16 : ℝ) ^ (s * C.1.1) *
        (Nat.card (S16DirectPhysicalTarget.target C H).2.1 : ℝ) ^ s := by
  have h : (Nat.card (S16DirectPhysicalTarget.subgroup C H) : ℝ) ≤
      (Nat.factorial 16 : ℝ) ^ C.1.1 *
        (Nat.card (S16DirectPhysicalTarget.target C H).2.1 : ℝ) := by
    exact_mod_cast S16OrderComparison.card_subgroup_le C H
  calc
    _ ≤ ((Nat.factorial 16 : ℝ) ^ C.1.1 *
          (Nat.card (S16DirectPhysicalTarget.target C H).2.1 : ℝ)) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h s
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm C.1.1 s]

/-- The order sum over one support index is bounded by the decorated order sums of the
retained bins. -/
theorem fixedSupport_orderSum_le (s : ℕ) {N : ℕ} (hN : 4 ≤ N) (C : SupportIndex N) :
    ∑ᶠ H : S16DirectPhysicalTarget.Actual C,
        (Nat.card (S16DirectPhysicalTarget.subgroup C H) : ℝ) ^ s ≤
      (((2 * N + 2) ^ (10 * (2 * C.1.1)) : ℕ) : ℝ) * (Nat.factorial 16 : ℝ) ^ (s * C.1.1) *
        ∑ b : RetainedBin N C.1.1, binOrderSum s N C.1.1 b := by
  have hf : Function.Injective fun H : S16DirectPhysicalTarget.Actual C ↦
      ((packMixedTable hN (S16DirectPhysicalEncoding.blocks C H).1,
        S16DirectPhysicalTarget.target C H) : DecorationCode N C.1.1 10 × Target N C.1.1) := by
    intro H K h
    have hparts := Prod.mk.inj h
    have hb : S16DirectPhysicalEncoding.blocks C H = S16DirectPhysicalEncoding.blocks C K :=
      canonicalMixedPack_injective hN hparts.1
    apply S16DirectPhysicalEncoding.physicalKey_injective_of_targetSubgroup_reflection C
      (S16FinalFibreClosure.reflectsTargetSubgroup C)
    unfold S16DirectPhysicalEncoding.physicalKey
    rw [hb, hparts.2]
  calc
    _ ≤ (Nat.card (DecorationCode N C.1.1 10) : ℝ) * ((Nat.factorial 16 : ℝ) ^ (s * C.1.1) *
        ∑ᶠ t : Target N C.1.1, (Nat.card t.2.1 : ℝ) ^ s) :=
      finsum_le_card_mul_finsum
        (fun H ↦ packMixedTable hN (S16DirectPhysicalEncoding.blocks C H).1)
        (S16DirectPhysicalTarget.target C) hf
        (fun H ↦ (Nat.card (S16DirectPhysicalTarget.subgroup C H) : ℝ) ^ s)
        (fun t ↦ (Nat.card t.2.1 : ℝ) ^ s) ((Nat.factorial 16 : ℝ) ^ (s * C.1.1))
        (by positivity) (fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
        (fun H ↦ card_subgroup_pow_le s C H)
    _ = _ := by
      rw [target_orderSum, decorationCode_card]
      ring

/-! ## All support indices -/

theorem fixedSupportFamily_finite {N : ℕ} (C : SupportIndex N) :
    Finite (FixedSupportFamily N C) :=
  Finite.of_injective (fun H : FixedSupportFamily N C ↦ S16DirectPhysicalTarget.subgroup C H)
    (fun _ _ h ↦ S16DirectPhysicalEncoding.actual_ext C h)

theorem positiveResidual_orderSum_le (s : ℕ) {N : ℕ} (hN : 4 ≤ N) :
    ∑ᶠ H : S16DirectResidualPartition.DirectPositiveResidualFamily N,
        (Nat.card H.1.1 : ℝ) ^ s ≤
      ∑ C : SupportIndex N,
        (((2 * N + 2) ^ (10 * (2 * C.1.1)) : ℕ) : ℝ) * (Nat.factorial 16 : ℝ) ^ (s * C.1.1) *
          ∑ b : RetainedBin N C.1.1, binOrderSum s N C.1.1 b := by
  haveI : ∀ C : SupportIndex N, Finite (FixedSupportFamily N C) := fixedSupportFamily_finite
  have h1 : ∑ᶠ H : S16DirectResidualPartition.DirectPositiveResidualFamily N,
        (Nat.card H.1.1 : ℝ) ^ s =
      ∑ᶠ z : (Σ C : SupportIndex N, FixedSupportFamily N C), (Nat.card z.2.1.1.1 : ℝ) ^ s :=
    finsum_comp_equiv (positiveResidualSigmaEquiv N)
      (f := fun z : (Σ C : SupportIndex N, FixedSupportFamily N C) ↦
        (Nat.card z.2.1.1.1 : ℝ) ^ s)
  rw [h1, finsum_sigma_eq (fun z : (Σ C : SupportIndex N, FixedSupportFamily N C) ↦
      (Nat.card z.2.1.1.1 : ℝ) ^ s), finsum_eq_sum_of_fintype (α := SupportIndex N)]
  exact Finset.sum_le_sum fun C _ ↦ fixedSupport_orderSum_le s hN C

/-! ## The decoration -/

/-- The exponent constant absorbing the decoration `(2N+2)^(20C) (16!)^(sC)`. -/
def decorationConstant (s : ℕ) : ℝ := 160 / Real.log 2 + 180 * s

theorem decorationConstant_nonneg (s : ℕ) : 0 ≤ decorationConstant s := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold decorationConstant
  positivity

theorem log_table_base_le (n : ℕ) :
    Real.log ((2 * n + 2 : ℕ) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
  have hnpos : (0 : ℝ) < n + 1 := by positivity
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hlogn := Real.log_le_log hnpos (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
  have heq : (((2 * n + 2 : ℕ) : ℝ)) = 2 * ((n : ℝ) + 1) := by push_cast; ring
  rw [heq, Real.log_mul (by norm_num) hnpos.ne']
  linarith

theorem table_le_rpow (n Cold S : ℕ) (hret : Cold ≤ 4 * S) :
    (((2 * n + 2) ^ (10 * (2 * Cold)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((160 / Real.log 2) * (S : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hbase : (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := log_table_base_le n
  have hCold : (Cold : ℝ) ≤ 4 * S := by exact_mod_cast hret
  rw [Nat.cast_pow, BinaryMixtureNumerics.natpow_eq_two_rpow_log _ hbase]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hlog0 : 0 ≤ Real.log (((2 * n + 2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n + 2 by omega))
  have h₁ := mul_le_mul_of_nonneg_right hCold
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hlog0)
  have h₂ := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 80 * S by positivity)
  calc
    (((10 * (2 * Cold) : ℕ) : ℝ) * Real.log (((2 * n + 2 : ℕ) : ℝ))) / Real.log 2
        = (20 * (Cold : ℝ) * Real.log (((2 * n + 2 : ℕ) : ℝ))) / Real.log 2 := by
          push_cast
          ring
    _ ≤ (80 * (S : ℝ) * Real.log (((2 * n + 2 : ℕ) : ℝ))) / Real.log 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [h₁]) hlog2.le
    _ ≤ (160 * (S : ℝ) * Real.log ((n : ℝ) + 2)) / Real.log 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [h₂]) hlog2.le
    _ = _ := by ring

theorem factorial_exponent_le (s Cold S L : ℝ) (hs : 0 ≤ s) (hS : 0 ≤ S)
    (hC : Cold ≤ 4 * S) (hL : 1 ≤ L) :
    45 * (s * Cold) ≤ 180 * s * S * L :=
  calc
    45 * (s * Cold) = 45 * s * Cold := by ring
    _ ≤ 45 * s * (4 * S) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 180 * s * S * 1 := by ring
    _ ≤ 180 * s * S * L := mul_le_mul_of_nonneg_left hL (by positivity)

theorem factorial_le_rpow (s n Cold S : ℕ) (hn : 1 ≤ n) (hret : Cold ≤ 4 * S) :
    (Nat.factorial 16 : ℝ) ^ (s * Cold) ≤
      (2 : ℝ) ^ (180 * (s : ℝ) * (S : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hf : (Nat.factorial 16 : ℝ) ≤ (2 : ℝ) ^ (45 : ℕ) := by
    have : Nat.factorial 16 ≤ 2 ^ 45 := by decide
    exact_mod_cast this
  calc
    (Nat.factorial 16 : ℝ) ^ (s * Cold) ≤ ((2 : ℝ) ^ (45 : ℕ)) ^ (s * Cold) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hf _
    _ = (2 : ℝ) ^ (((45 * (s * Cold) : ℕ) : ℝ)) := by rw [← pow_mul, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      exact factorial_exponent_le _ _ _ _ (Nat.cast_nonneg s) (Nat.cast_nonneg S)
        (by exact_mod_cast hret) (one_le_log n hn)

theorem decoration_le (s n Cold S : ℕ) (hn : 1 ≤ n) (hret : Cold ≤ 4 * S) :
    (((2 * n + 2) ^ (10 * (2 * Cold)) : ℕ) : ℝ) * (Nat.factorial 16 : ℝ) ^ (s * Cold) ≤
      (2 : ℝ) ^ (decorationConstant s * (S : ℝ) * Real.log ((n : ℝ) + 2)) := by
  calc
    _ ≤ (2 : ℝ) ^ ((160 / Real.log 2) * (S : ℝ) * Real.log ((n : ℝ) + 2)) *
        (2 : ℝ) ^ (180 * (s : ℝ) * (S : ℝ) * Real.log ((n : ℝ) + 2)) :=
      mul_le_mul (table_le_rpow n Cold S hret) (factorial_le_rpow s n Cold S hn hret)
        (by positivity) (by positivity)
    _ = _ := by
      rw [rpow_two_mul]
      congr 1
      unfold decorationConstant
      ring

/-! ## The three regimes -/

def rate : ℝ := 29 / 2980864

theorem rate_pos : 0 < rate := by norm_num [rate]

/-- One retained bin with its full decoration, normalized by the weighted benchmark. -/
def decoratedTerm (s N Cold : ℕ) (b : RetainedBin N Cold) : ℝ :=
  (((2 * N + 2) ^ (10 * (2 * Cold)) : ℕ) : ℝ) * (Nat.factorial 16 : ℝ) ^ (s * Cold) *
    (binOrderSum s N Cold b / weightedBenchmark s (2 * N))

def packedRatio (s N : ℕ) : ℝ :=
  ∑ C : SupportIndex N, ∑ b : RetainedBin N C.1.1, decoratedTerm s N C.1.1 b

theorem supportIndex_card_le (N : ℕ) : Nat.card (SupportIndex N) ≤ N + 1 := by
  calc
    Nat.card (SupportIndex N) ≤ Nat.card (Fin (N + 1)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = N + 1 := Nat.card_fin (N + 1)

theorem retainedBin_card_le (N Cold : ℕ) :
    Nat.card (RetainedBin N Cold) ≤ (N + 1) ^ 2 := by
  calc
    Nat.card (RetainedBin N Cold) ≤ Nat.card (bins N (fun _ _ ↦ True)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ (N + 1) ^ 2 := bins_card_le N (fun _ _ ↦ True)

theorem weak_small_rate (N : ℕ) :
    (2 : ℝ) ^ (-(N : ℝ) / 8) ≤ (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem weak_hall_rate (N : ℕ) :
    (2 : ℝ) ^ (-(N : ℝ) / 50) ≤ (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- Every retained bin pays its complete decoration before the three regimes are coarsened to
a common rate. -/
theorem eventually_decoratedTerm_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ C : SupportIndex N, ∀ b : RetainedBin N C.1.1,
      decoratedTerm s N C.1.1 b ≤ (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
  filter_upwards [CarrierBinOrderNumerics.eventually_hall s _ (decorationConstant_nonneg s),
    CarrierBinOrderNumerics.eventually_reserve s _ (decorationConstant_nonneg s),
    CarrierBinOrderNumerics.eventually_small s _ (decorationConstant_nonneg s),
    eventually_ge_atTop 1] with N hhall hreserve hsmall hN1
  intro C b
  let a : ℕ := b.1.1.1
  let T : ℕ := b.1.1.2
  let S : ℕ := binSupport b.1
  let R : ℕ := N - S
  have hSpos : 0 < S := binSupport_pos b.1
  have hSle : S ≤ N := binSupport_le b.1
  have hS : S = 2 * a + 4 * T := rfl
  have hdegree : N = R + 2 * a + 4 * T := by omega
  have hret : C.1.1 ≤ 4 * S := retained_quarter b
  have hX : 0 ≤ binOrderSum s N C.1.1 b / weightedBenchmark s (2 * N) :=
    div_nonneg (binOrderSum_nonneg s N C.1.1 b) (weightedBenchmark_pos _ _).le
  have hterm : ∀ bound : ℝ,
      (2 : ℝ) ^ (decorationConstant s * ((2 * a + 4 * T : ℕ) : ℝ) *
          Real.log ((N : ℝ) + 2)) *
        (binOrderSum s N C.1.1 b / weightedBenchmark s (2 * N)) ≤ bound →
      decoratedTerm s N C.1.1 b ≤ bound := fun bound hb ↦
    (mul_le_mul_of_nonneg_right (decoration_le s N C.1.1 S hN1 hret) hX).trans hb
  by_cases hcut : ((2 * a + 4 * T : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 4
  · have h := hsmall R a T hdegree (by omega) hcut
    rw [← hdegree] at h
    exact (hterm _ h).trans (weak_small_rate N)
  · by_cases hHall : 140 * T ≤ a
    · have ha : 1 ≤ a := by omega
      have h := hhall R a T hdegree ha hHall
      rw [← hdegree] at h
      exact (hterm _ h).trans (weak_hall_rate N)
    · have h := hreserve R a T hdegree (Nat.lt_of_not_ge hHall) (lt_of_not_ge hcut)
      rw [← hdegree] at h
      exact hterm _ h

theorem packedRatio_le_polynomial (s N : ℕ)
    (hterm : ∀ C : SupportIndex N, ∀ b : RetainedBin N C.1.1,
      decoratedTerm s N C.1.1 b ≤ (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ))) :
    packedRatio s N ≤ ((N : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by positivity
  calc
    packedRatio s N ≤ ∑ C : SupportIndex N, ∑ _b : RetainedBin N C.1.1,
        (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
      unfold packedRatio
      exact Finset.sum_le_sum fun C _ ↦ Finset.sum_le_sum fun b _ ↦ hterm C b
    _ = ∑ C : SupportIndex N, (Nat.card (RetainedBin N C.1.1) : ℝ) *
        (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
      apply Finset.sum_congr rfl
      intro C _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ _C : SupportIndex N, ((N : ℝ) + 1) ^ 2 *
        (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro C _
      apply mul_le_mul_of_nonneg_right _ hpow
      exact_mod_cast retainedBin_card_le N C.1.1
    _ = (Nat.card (SupportIndex N) : ℝ) * (((N : ℝ) + 1) ^ 2 *
        (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(29 / 1490432) * (N : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast supportIndex_card_le N
    _ = _ := by ring

theorem eventually_packedRatio_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, packedRatio s N ≤ (2 : ℝ) ^ (-rate * (N : ℝ)) := by
  filter_upwards [eventually_decoratedTerm_le s,
    BinaryMixtureNumerics.eventually_polynomial_bins_le 3 (29 / 1490432)
      (by norm_num : (0 : ℝ) < 29 / 1490432)] with N hterm hpoly
  exact (packedRatio_le_polynomial s N hterm).trans (by
    convert hpoly using 1 <;> norm_num [rate])

/-- The order-weighted positive S16 residual is exponentially small against the weighted
benchmark. -/
theorem eventually_positiveResidual_orderSum_div_benchmark_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ᶠ H : S16DirectResidualPartition.DirectPositiveResidualFamily N,
          (Nat.card H.1.1 : ℝ) ^ s) / weightedBenchmark s (2 * N) ≤
        (2 : ℝ) ^ (-rate * (N : ℝ)) := by
  filter_upwards [eventually_packedRatio_le s, eventually_ge_atTop 4] with N hpacked hN
  calc
    _ ≤ (∑ C : SupportIndex N,
          (((2 * N + 2) ^ (10 * (2 * C.1.1)) : ℕ) : ℝ) * (Nat.factorial 16 : ℝ) ^ (s * C.1.1) *
            ∑ b : RetainedBin N C.1.1, binOrderSum s N C.1.1 b) / weightedBenchmark s (2 * N) :=
      div_le_div_of_nonneg_right (positiveResidual_orderSum_le s hN)
        (weightedBenchmark_pos _ _).le
    _ = packedRatio s N := by
      unfold packedRatio decoratedTerm
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro C _
      rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := hpacked

end SymmetricSubgroupAsymptotics.OrderMoments.S16PositiveResidualOrderEstimate
