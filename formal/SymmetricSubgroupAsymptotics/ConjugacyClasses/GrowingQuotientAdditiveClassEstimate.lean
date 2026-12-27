import SymmetricSubgroupAsymptotics.ConjugacyClasses.GrowingQuotientClassEstimate
import SymmetricSubgroupAsymptotics.ConjugacyClasses.FusionClassKernels
import SymmetricSubgroupAsymptotics.OrderMoments.AdditiveExceptionalOrderEngine
import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine

/-!
# Growing quotients with additive tails and summed exceptional terms, against the class benchmark

The class form of `AdditiveExceptionalOrderEngine` and of the summed kernel bound of
`SummedExceptionalOrderEngine`. A source-summed envelope holds for every source weight. With the
class term as the weight (`classSourceWeight`, bounded by `(b!)^s`) it bounds the class sum of a
growing-quotient cell by the class hot and cold kernels, a class tail row, and the exceptional
term `|U|^s (b!)^s E` over the class benchmark
(`fusionPhysical_growingQuotient_additiveTail_summedExceptional_classKernel_bound`).

The inverse class benchmark is at most `n!` over the exact benchmark, so the class exceptional term
is at most a constant times the pointed raw term charged with `(b!)^{s+1}` (`classExceptional_le`).
A raw term whose pointed form decays with every factorial power therefore has a decaying class
exceptional term (`ExponentialScalarBound.classOfRaw`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments

attribute [local instance] subgroupFinite

/-! ### The class source weight -/

/-- The class term as a source weight. It is at most `|J|^s ≤ (b!)^s`. -/
def classSourceWeight (s b : ℕ) : SourceWeight b where
  weight J := classTerm s J
  bound := (b.factorial : ℝ) ^ s
  weight_nonneg J := classTerm_nonneg s J
  weight_le J := (ClassMenu.classTerm_le_card_pow s J).trans (pow_card_subgroup_perm_le s b J)

/-! ### The local kernel bound -/

/-- The class form of
`fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound`. -/
theorem fusionPhysical_growingQuotient_additiveTail_summedExceptional_classKernel_bound
    {R : Type*} [Group R] [Finite R] {w v b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (D T η θ δ c E : ℝ) (hD : 0 ≤ D)
    (hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)),
        classTerm s J * fusionCompleteSourceSum U P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J *
        ((D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J +
          T * (2 : ℝ) ^ (θ * b))) + (b.factorial : ℝ) ^ s * E) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + w) ≤
      (classGrowingHotKernel s b w v ((Nat.card U : ℝ) ^ s * D) η δ c +
        classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * D) (η + c) * classMomentRatio s b +
        classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * T) θ * classMomentRatio s b) +
      (Nat.card U : ℝ) ^ s * ((b.factorial : ℝ) ^ s * E) / classBenchmark s (b + w) := by
  have hq : 1 ≤ growingQuotientMoment δ (v : ℝ) (b : ℝ) :=
    growingQuotientMoment_pos δ (v : ℝ) (b : ℝ)
  have hE : 0 ≤ D * (2 : ℝ) ^ (η * b) := mul_nonneg hD (by positivity)
  have ht := growingQuotientThreshold_pos c b
  have h1 := fusionOrbitFamily_classSum_le U P hP s
  have hF : ∀ J : Subgroup (Equiv.Perm (Fin b)),
      ∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J =
        fusionCompleteSourceSum U P J := by
    intro J
    rw [fusionCompleteSourceSum]
    exact finsum_eq_sum_of_fintype _
  have h2 : (∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * fusionClassSurvivingCount U P hP N J) ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * fusionCompleteSourceSum U P J := by
    calc
      _ ≤ ∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
          classTerm s J * fusionSurvivingEpiCount U P N J :=
        finsum_le_finsum_of_le fun N => finsum_le_finsum_of_le fun J =>
          mul_le_mul_of_nonneg_left (fusionClassSurvivingCount_le_epiCount U P hP N J)
            (classTerm_nonneg s J)
      _ = ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J *
          ∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J := by
        rw [finsum_comm_of_finite]
        exact finsum_congr fun J => (mul_finsum _ _).symm
      _ = ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * fusionCompleteSourceSum U P J :=
        finsum_congr fun J => by rw [hF J]
      _ = _ := finsum_eq_sum_of_fintype _
  have hmoment : ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * completeQuotientWeight (R := R) J ^ growingQuotientMoment δ (v : ℝ) (b : ℝ) ≤
      orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) := by
    calc
      _ ≤ ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          completeQuotientWeight (R := R) J ^ growingQuotientMoment δ (v : ℝ) (b : ℝ) :=
        finsum_le_finsum_of_le fun J => mul_le_mul_of_nonneg_right
          (ClassMenu.classTerm_le_card_pow s J) (pow_nonneg (completeQuotientWeight_nonneg J) _)
      _ = ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          completeQuotientWeight (R := R) J ^ growingQuotientMoment δ (v : ℝ) (b : ℝ) :=
        finsum_eq_sum_of_fintype _
      _ ≤ _ := completeQuotientWeight_orderMoment_le ρR hρR s b _
  have hmain := finsum_hot_cold_le (fun J : Subgroup (Equiv.Perm (Fin b)) => classTerm s J)
    (fun J => (D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J)
    (completeQuotientWeight (R := R)) (classTerm_nonneg s) hE ht
    (completeQuotientWeight_nonneg (R := R)) (fun _ => le_rfl) hq hmoment
  have hcm : (∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J) = classMoment s b := rfl
  rw [hcm, finsum_eq_sum_of_fintype] at hmain
  have hsplit : (∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J *
      ((D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J + T * (2 : ℝ) ^ (θ * b))) =
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
        classTerm s J * ((D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J)) +
        classMoment s b * (T * (2 : ℝ) ^ (θ * b)) := by
    simp only [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, classMoment, finsum_eq_sum_of_fintype]
  have hsum' : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * fusionCompleteSourceSum U P J) ≤
      ((D * (2 : ℝ) ^ (η * b) /
            growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
          orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) +
        classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) +
        classMoment s b * (T * (2 : ℝ) ^ (θ * b))) + (b.factorial : ℝ) ^ s * E := by
    refine hsum.trans (add_le_add ?_ le_rfl)
    rw [hsplit]
    exact add_le_add hmain le_rfl
  have hfam : familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) ≤
      (Nat.card U : ℝ) ^ s *
        (((D * (2 : ℝ) ^ (η * b) /
              growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
            orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) +
          classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) +
          classMoment s b * (T * (2 : ℝ) ^ (θ * b))) + (b.factorial : ℝ) ^ s * E) :=
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans hsum') (by positivity))
  have hn := classBenchmark_pos s (b + w)
  have hb := classBenchmark_pos s b
  have hhot : (Nat.card U : ℝ) ^ s *
      (D * (2 : ℝ) ^ (η * b) /
          growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
        orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v)) /
      classBenchmark s (b + w) =
      classGrowingHotKernel s b w v ((Nat.card U : ℝ) ^ s * D) η δ c := by
    unfold classGrowingHotKernel growingQuotientGraphDegree
    rw [growingQuotientThreshold_pow c b _ hq, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    field_simp
  have hcold : (Nat.card U : ℝ) ^ s *
      (classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) /
      classBenchmark s (b + w) =
      classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * D) (η + c) * classMomentRatio s b := by
    unfold growingQuotientThreshold classWidthColdKernel classWidthPointingRatio classMomentRatio
    have hp : (2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b) = (2 : ℝ) ^ ((η + c) * b) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [← hp]
    field_simp
  have htail : (Nat.card U : ℝ) ^ s * (classMoment s b * (T * (2 : ℝ) ^ (θ * b))) /
      classBenchmark s (b + w) =
      classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * T) θ * classMomentRatio s b := by
    unfold classWidthColdKernel classWidthPointingRatio classMomentRatio
    field_simp
  calc
    _ ≤ (Nat.card U : ℝ) ^ s *
        (((D * (2 : ℝ) ^ (η * b) /
              growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
            orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v) +
          classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) +
          classMoment s b * (T * (2 : ℝ) ^ (θ * b))) + (b.factorial : ℝ) ^ s * E) /
        classBenchmark s (b + w) := div_le_div_of_nonneg_right hfam hn.le
    _ = ((Nat.card U : ℝ) ^ s *
          (D * (2 : ℝ) ^ (η * b) /
              growingQuotientThreshold c b ^ (growingQuotientMoment δ (v : ℝ) (b : ℝ) - 1) *
            orderMoment s (b + growingQuotientMoment δ (v : ℝ) (b : ℝ) * v)) /
          classBenchmark s (b + w) +
        (Nat.card U : ℝ) ^ s *
          (classMoment s b * (D * (2 : ℝ) ^ (η * b)) * growingQuotientThreshold c b) /
          classBenchmark s (b + w) +
        (Nat.card U : ℝ) ^ s * (classMoment s b * (T * (2 : ℝ) ^ (θ * b))) /
          classBenchmark s (b + w)) +
        (Nat.card U : ℝ) ^ s * ((b.factorial : ℝ) ^ s * E) / classBenchmark s (b + w) := by
      ring
    _ = _ := by rw [hhot, hcold, htail]

/-! ### Class exceptional terms -/

/-- The class exceptional term is at most `|U|^s A` times the pointed raw term charged with
`(b!)^{s+1}`. -/
theorem classExceptional_le (s b w : ℕ) {U A E : ℝ} (hU : 0 ≤ U) (hA : 0 < A) (hE : 0 ≤ E) :
    U * ((b.factorial : ℝ) ^ s * E) / classBenchmark s (b + w) ≤
      (U * A) * (growingQuotientNormalizedPointing b w A * ((b.factorial : ℝ) ^ (s + 1) * E)) := by
  have hinv := inv_classBenchmark_le s (b + w)
  have hX : 0 ≤ U * ((b.factorial : ℝ) ^ s * E) := by positivity
  have hb : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have he := exactBenchmark_pos (b + w)
  calc
    U * ((b.factorial : ℝ) ^ s * E) / classBenchmark s (b + w) =
        U * ((b.factorial : ℝ) ^ s * E) * (1 / classBenchmark s (b + w)) := by ring
    _ ≤ U * ((b.factorial : ℝ) ^ s * E) * (((b + w).factorial : ℝ) / exactBenchmark (b + w)) :=
      mul_le_mul_of_nonneg_left hinv hX
    _ = _ := by
      unfold growingQuotientNormalizedPointing
      field_simp
      try ring

/-- A raw exceptional term whose pointed form decays with every factorial power has a decaying
class exceptional term. -/
def ExponentialScalarBound.classOfRaw {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (E : ℕ → ℝ) (hE : ∀ b, 0 ≤ E b)
    (hraw : ∀ t : ℕ, ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
        ((b.factorial : ℝ) ^ t * E b)))
    (s : ℕ) :
    ExponentialScalarBound (fun b =>
      (Nat.card U : ℝ) ^ s * ((b.factorial : ℝ) ^ s * E b) / classBenchmark s (b + w)) := by
  have hA : (0 : ℝ) < Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.card_pos (α := Subgroup.normalizer (U : Set (Equiv.Perm (Fin w))))
  have hU : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos (α := U)
  exact ExponentialScalarBound.ofLe (hraw (s + 1))
    ((Nat.card U : ℝ) ^ s * Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))))
    (mul_pos (pow_pos hU s) hA)
    (fun b _ => classExceptional_le s b w (pow_nonneg hU.le s) hA (hE b))

/-- A decaying scalar is a class forward estimate with no row. -/
def ExponentialScalarBound.toClassForwardEstimate (s : ℕ) {S : ℕ → ℝ}
    (E : ExponentialScalarBound S) : ClassForwardEstimate s S where
  scalar := S
  kernel := fun _ _ => 0
  threshold := E.threshold
  rate := E.rate
  scalarConst := E.constant
  rowConst := 0
  rate_pos := E.rate_pos
  scalarConst_pos := E.constant_pos
  rowConst_nonneg := le_rfl
  kernel_nonneg := by simp
  recurrence := by simp
  scalar_decay := E.bound
  row_decay := by simp

section Menu

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-! ### Local and global physical bounds -/

/-- The class form of `GrowingQuotientOrderAdditiveLocalPhysicalBound`. No normalizer divides the
kernels. -/
def ClassGrowingAdditiveLocalPhysicalBound (s w₀ : ℕ)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b, Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D T X : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ) : Prop :=
  ∀ n (j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n),
    familyClassSum s (GrowingQuotientCanonicalFamily w₀ n U P j) / classBenchmark s n ≤
      (classGrowingHotKernel s (n - j.1.1) j.1.1 (v j.1.1 j.2) (D j.1.1 j.2 (n - j.1.1))
          (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
        classWidthColdKernel s (n - j.1.1) j.1.1 (D j.1.1 j.2 (n - j.1.1)) (α j.1.1 j.2) *
          classMomentRatio s (n - j.1.1) +
        classWidthColdKernel s (n - j.1.1) j.1.1 (T j.1.1 j.2 (n - j.1.1)) (θ j.1.1 j.2) *
          classMomentRatio s (n - j.1.1)) +
        X j.1.1 j.2 (n - j.1.1)

/-- The class tail rows and the exceptional scalar, kept together. -/
def classSecondaryError (s w₀ : ℕ) (T X : ∀ w, ι w → ℕ → ℝ) (θ : ∀ w, ι w → ℝ) (n : ℕ) : ℝ :=
  (∑ b ∈ Finset.range n, classGrowingColdRow s w₀ T θ n b * classMomentRatio s b) +
    growingQuotientExceptionalTotal w₀ X n

/-- The class form of `GrowingQuotientOrderAdditivePhysicalBound`. -/
def ClassGrowingAdditivePhysicalBound (s : ℕ) (error : ℕ → ℝ) (w₀ : ℕ)
    (D T X : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    error n ≤
      (classGrowingHotTotal s w₀ n D v η δ c +
        ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * classMomentRatio s b) +
      classSecondaryError s w₀ T X θ n

/-- The class form of `growingQuotientOrderAdditivePhysicalBound_of_local`. -/
theorem classGrowingAdditivePhysicalBound_of_local (s : ℕ)
    (error : ℕ → ℝ) (w₀ : ℕ) (hw₀ : 1 ≤ w₀)
    (F : ∀ n, Set (Subgroup (Equiv.Perm (Fin n))))
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (P : ∀ w (i : ι w) b, Subgroup (U w i × Equiv.Perm (Fin b)) → Prop)
    (D T X : ∀ w, ι w → ℕ → ℝ) (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ)
    (herror : ∀ᶠ n : ℕ in atTop, error n ≤ familyClassSum s (F n) / classBenchmark s n)
    (hcover : ∀ n H, H ∈ F n →
      ∃ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        H ∈ GrowingQuotientCanonicalFamily w₀ n U P j)
    (hlocal : ClassGrowingAdditiveLocalPhysicalBound s w₀ U P D T X v η δ c α θ) :
    ClassGrowingAdditivePhysicalBound s error w₀ D T X v η δ c α θ := by
  filter_upwards [herror] with n herrorn
  have hsum := familyClassSum_union_le s (F n)
    (fun j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n =>
      GrowingQuotientCanonicalFamily w₀ n U P j) (hcover n)
  apply herrorn.trans
  calc
    familyClassSum s (F n) / classBenchmark s n ≤
        (∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
          familyClassSum s (GrowingQuotientCanonicalFamily w₀ n U P j)) /
            classBenchmark s n :=
      div_le_div_of_nonneg_right hsum (classBenchmark_pos s n).le
    _ = ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        familyClassSum s (GrowingQuotientCanonicalFamily w₀ n U P j) /
          classBenchmark s n := Finset.sum_div _ _ _
    _ ≤ ∑ j : GrowingQuotientPhysicalIndex (ι := ι) w₀ n,
        ((classGrowingHotKernel s (n - j.1.1) j.1.1 (v j.1.1 j.2) (D j.1.1 j.2 (n - j.1.1))
            (η j.1.1 j.2) (δ j.1.1 j.2) (c j.1.1 j.2) +
          classWidthColdKernel s (n - j.1.1) j.1.1 (D j.1.1 j.2 (n - j.1.1)) (α j.1.1 j.2) *
            classMomentRatio s (n - j.1.1) +
          classWidthColdKernel s (n - j.1.1) j.1.1 (T j.1.1 j.2 (n - j.1.1)) (θ j.1.1 j.2) *
            classMomentRatio s (n - j.1.1)) +
          X j.1.1 j.2 (n - j.1.1)) :=
      Finset.sum_le_sum (fun j _ => hlocal n j)
    _ = (classGrowingHotTotal s w₀ n D v η δ c +
        ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * classMomentRatio s b) +
        classSecondaryError s w₀ T X θ n := by
      unfold classSecondaryError
      simp only [Finset.sum_add_distrib]
      rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
      rw [classGrowingColdRow_weighted_sum s w₀ hw₀ D α (classMomentRatio s) n,
        classGrowingColdRow_weighted_sum s w₀ hw₀ T θ (classMomentRatio s) n]
      let hot : ℕ → ℝ := fun w => ∑ i,
        classGrowingHotKernel s (n - w) w (v w i) (D w i (n - w)) (η w i) (δ w i) (c w i)
      let cold : ℕ → ℝ := fun w =>
        (∑ i, classWidthColdKernel s (n - w) w (D w i (n - w)) (α w i)) *
          classMomentRatio s (n - w)
      let tail : ℕ → ℝ := fun w =>
        (∑ i, classWidthColdKernel s (n - w) w (T w i (n - w)) (θ w i)) *
          classMomentRatio s (n - w)
      let exceptional : ℕ → ℝ := fun w => ∑ i, X w i (n - w)
      have hhot := sum_Ico_subtype' (w₀ := w₀) (n := n) hot
      have hcold := sum_Ico_subtype' (w₀ := w₀) (n := n) cold
      have htail := sum_Ico_subtype' (w₀ := w₀) (n := n) tail
      have hexceptional := sum_Ico_subtype' (w₀ := w₀) (n := n) exceptional
      simp only [hot, cold, tail, exceptional, Finset.sum_mul] at hhot hcold htail hexceptional
      rw [hhot, hcold, htail, hexceptional]
      unfold classGrowingHotTotal growingQuotientExceptionalTotal classGrowingColdWidthSum
      simp only [Finset.sum_mul]
      ring

/-- The secondary error splits along a split of its tail and exceptional rows. -/
theorem classSecondaryError_split (s w₀ : ℕ) (T X T₁ X₁ T₂ X₂ : ∀ w, ι w → ℕ → ℝ)
    (θ θ₁ θ₂ : ∀ w, ι w → ℝ)
    (hT : ∀ w i b, classWidthColdKernel s b w (T w i b) (θ w i) =
      classWidthColdKernel s b w (T₁ w i b) (θ₁ w i) +
        classWidthColdKernel s b w (T₂ w i b) (θ₂ w i))
    (hX : ∀ w i b, X w i b = X₁ w i b + X₂ w i b) (n : ℕ) :
    classSecondaryError s w₀ T X θ n =
      classSecondaryError s w₀ T₁ X₁ θ₁ n + classSecondaryError s w₀ T₂ X₂ θ₂ n := by
  have hrow : ∀ b, classGrowingColdRow s w₀ T θ n b =
      classGrowingColdRow s w₀ T₁ θ₁ n b + classGrowingColdRow s w₀ T₂ θ₂ n b := by
    intro b
    unfold classGrowingColdRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · unfold classGrowingColdWidthSum
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hT w i b
    · ring
  have hexc : growingQuotientExceptionalTotal w₀ X n =
      growingQuotientExceptionalTotal w₀ X₁ n + growingQuotientExceptionalTotal w₀ X₂ n := by
    unfold growingQuotientExceptionalTotal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hX w i (n - w)
  unfold classSecondaryError
  simp only [hrow, add_mul, Finset.sum_add_distrib, hexc]
  ring

/-! ### Forward estimates -/

/-- The class form of `weightedColdOnly_orderForwardEstimate`: a cold row alone, with a gap and a
mass bound for its coefficients. -/
noncomputable def classColdOnly_classForwardEstimate (s : ℕ)
    (error : ℕ → ℝ) {ρ : ℝ} (w₀ : ℕ)
    (T : ∀ w, ι w → ℕ → ℝ) (θ : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hT : ∀ w i b, 0 ≤ T w i b)
    (hgap : ∀ w i, θ w i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hmass : GrowingMenuMassBound w₀ T (fun _ _ => (1 : ℝ)))
    (hphysical : ∀ᶠ n : ℕ in atTop,
      error n ≤ ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ T θ n b * classMomentRatio s b) :
    ClassForwardEstimate s error := by
  have h1 : ∀ w (i : ι w), (0 : ℝ) < (fun _ _ => (1 : ℝ)) w i := fun _ _ => one_pos
  have hTK : ∀ w i b, 0 ≤ (fun w i b => weightedPointingConstant s * T w i b) w i b :=
    fun w i b => mul_nonneg (weightedPointingConstant_nonneg s) (hT w i b)
  have hmassK : GrowingMenuMassBound w₀ (fun w i b => weightedPointingConstant s * T w i b)
      (fun _ _ => (1 : ℝ)) :=
    growingMenuMassBound_of_le w₀ (by omega) T _ (fun _ _ => (1 : ℝ))
      (weightedPointingConstant s) 0 (weightedPointingConstant_nonneg s) hT h1
      (fun w i b => by simp) hmass
  have hcold := growingMenuMass_cold_overhead w₀
    (fun w i b => weightedPointingConstant s * T w i b) (fun _ _ => (1 : ℝ)) hρ hw₀ hTK h1
    hmassK
  have hratio := eventually_growing_ratio_half hρ
  let N : ℕ := Classical.choose (eventually_atTop.mp hphysical)
  have hN := Classical.choose_spec (eventually_atTop.mp hphysical)
  have hw₀pos : (0 : ℝ) < w₀ := by exact_mod_cast (show 0 < w₀ by omega)
  refine ClassForwardEstimate.ofRow (classGrowingColdRow s w₀ T θ) N
    (fun n b => classGrowingColdRow_nonneg s w₀ T θ hT n b) hN
    ⟨2, ρ * w₀ / 8, by norm_num, by positivity, ?_⟩
  filter_upwards [hcold, hratio] with n hcoldn hration
  have hrow := classGrowingColdRow_sum_le s w₀ n T θ hρ hρ8 hw₀ hT hgap
    (fun w hw => by simpa only [div_one] using hcoldn w hw) hration
  refine hrow.trans_eq ?_
  congr 2
  ring

/-- The class form of `weightedSecondary_orderForwardEstimate`. -/
noncomputable def classSecondary_classForwardEstimate (s : ℕ) {ρ : ℝ} (w₀ : ℕ)
    (T X : ∀ w, ι w → ℕ → ℝ) (θ : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hT : ∀ w i b, 0 ≤ T w i b)
    (hgap : ∀ w i, θ w i ≤ (halfDegree w : ℝ) / 4 - ρ * w / 4)
    (hmass : GrowingMenuMassBound w₀ T (fun _ _ => (1 : ℝ)))
    (hexceptional : ExponentialScalarBound (growingQuotientExceptionalTotal w₀ X)) :
    ClassForwardEstimate s (classSecondaryError s w₀ T X θ) :=
  ClassForwardEstimate.add
    (classColdOnly_classForwardEstimate s
      (fun n => ∑ b ∈ Finset.range n,
        classGrowingColdRow s w₀ T θ n b * classMomentRatio s b) w₀ T θ
      hρ hρ8 hw₀ hT hgap hmass (Filter.Eventually.of_forall (fun _ => le_rfl)))
    (ExponentialScalarBound.toClassForwardEstimate s hexceptional)

/-- The class form of `growingQuotientAdditive_orderForwardEstimate_of_secondary`. -/
noncomputable def growingQuotientAdditive_classForwardEstimate_of_secondary (s : ℕ)
    (error : ℕ → ℝ) {ρ : ℝ} (w₀ : ℕ)
    (D T X : ∀ w, ι w → ℕ → ℝ)
    (v : ∀ w, ι w → ℕ) (η δ c α θ : ∀ w, ι w → ℝ)
    (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hw₀ : 3 ≤ w₀)
    (hD : ∀ w i b, 0 ≤ D w i b)
    (hp : GrowingQuotientParameterBound ρ v η δ c α)
    (hmass : GrowingMenuMassBound w₀ D (fun _ _ => (1 : ℝ)))
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)))
    (hsecondary : ClassForwardEstimate s (classSecondaryError s w₀ T X θ))
    (hphysical : ClassGrowingAdditivePhysicalBound s error w₀ D T X v η δ c α θ) :
    ClassForwardEstimate s error := by
  let mainError : ℕ → ℝ := fun n =>
    classGrowingHotTotal s w₀ n D v η δ c +
      ∑ b ∈ Finset.range n, classGrowingColdRow s w₀ D α n b * classMomentRatio s b
  have hmainPhysical : ClassGrowingPhysicalBound s mainError w₀ D v η δ c α :=
    Filter.Eventually.of_forall (fun _ => le_rfl)
  let Emain := growingQuotient_classForwardEstimate s mainError w₀ D v η δ c α hρ hρ8 hw₀
    hD hp hmass hcoarse hmainPhysical
  let E := ClassForwardEstimate.add Emain hsecondary
  let N : ℕ := Classical.choose (eventually_atTop.mp hphysical)
  have hN := Classical.choose_spec (eventually_atTop.mp hphysical)
  exact ClassForwardEstimate.of_le E N (fun n hn => hN n hn)

end Menu

end SymmetricSubgroupAsymptotics

end
