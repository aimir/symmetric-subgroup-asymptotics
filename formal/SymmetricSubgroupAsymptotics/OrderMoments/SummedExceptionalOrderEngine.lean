module

public import SymmetricSubgroupAsymptotics.OrderMoments.AdditiveExceptionalOrderEngine

@[expose] public section

/-!
# Source-summed envelopes with a correlated exceptional term, weighted by order

The weighted form of `fusionPhysical_growingQuotient_additiveTail_summedExceptional_kernel_bound`.
A source-summed envelope bounds the weighted complete-source sum
`∑_J |J|^s Z_J` by the weighted comparator and tail rows plus one exceptional term `E`, which is
valid only after the sum over the sources `J`. Physical pointing then charges `E` once
(`fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound`).

The source-summed envelopes split the sources `J` into cold and hot ones. A cold source has its
own bound, which is multiplied by the weight `|J|^s`. The hot sources are counted together, and
there the weight is bounded by `|S_b|^s = (b!)^s` (`sum_pow_card_mul_le_of_hot_cold`). The hot
terms of the envelopes have a quadratic deficit in the exponent, so the factor `(b!)^s` is
harmless.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure

/-! ### Hot and cold sources -/

theorem card_subgroup_perm_le (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))) :
    (Nat.card J : ℝ) ≤ (b.factorial : ℝ) := by
  have hperm : Nat.card (Equiv.Perm (Fin b)) = b.factorial := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hJ : Nat.card J ≤ Nat.card (Equiv.Perm (Fin b)) := Subgroup.card_le_card_group J
  rw [hperm] at hJ
  exact_mod_cast hJ

theorem pow_card_subgroup_perm_le (s b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))) :
    (Nat.card J : ℝ) ^ s ≤ (b.factorial : ℝ) ^ s :=
  pow_le_pow_left₀ (by positivity) (card_subgroup_perm_le b J) s

/-- The weighted sum over sources split into cold sources, each with its own bound, and hot
sources, counted together. -/
theorem sum_pow_card_mul_le_of_hot_cold {s b : ℕ}
    (f cold : Subgroup (Equiv.Perm (Fin b)) → ℝ) (hot : Subgroup (Equiv.Perm (Fin b)) → Prop)
    (E : ℝ) (hf : ∀ J, 0 ≤ f J) (hcold_nonneg : ∀ J, 0 ≤ cold J)
    (hcold : ∀ J, ¬hot J → f J ≤ cold J)
    (hhot : ∑ J ∈ Finset.univ.filter hot, f J ≤ E) :
    ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * f J ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * cold J +
        (b.factorial : ℝ) ^ s * E := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ hot]
  rw [add_comm]
  apply add_le_add
  · calc
      _ ≤ ∑ J ∈ Finset.univ.filter (fun J => ¬hot J), (Nat.card J : ℝ) ^ s * cold J :=
        Finset.sum_le_sum fun J hJ =>
          mul_le_mul_of_nonneg_left (hcold J (Finset.mem_filter.mp hJ).2) (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun J _ _ => mul_nonneg (by positivity) (hcold_nonneg J)
  · calc
      _ ≤ ∑ J ∈ Finset.univ.filter hot, (b.factorial : ℝ) ^ s * f J :=
        Finset.sum_le_sum fun J _ =>
          mul_le_mul_of_nonneg_right (pow_card_subgroup_perm_le s b J) (hf J)
      _ = (b.factorial : ℝ) ^ s * ∑ J ∈ Finset.univ.filter hot, f J := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hhot (by positivity)

/-! ### Source weights

A source-summed envelope holds for every weight on the sources between `0` and a bound, with the
exceptional term charged with the bound. The order weight is `|J|^s` with bound `(b!)^s`. The
class weight `|N(J)| |J|^s / b!` has the same bound, so one envelope serves both. -/

/-- A weight on the subgroups `J` of `S_b`, between `0` and `bound`. -/
structure SourceWeight (b : ℕ) where
  weight : Subgroup (Equiv.Perm (Fin b)) → ℝ
  bound : ℝ
  weight_nonneg : ∀ J, 0 ≤ weight J
  weight_le : ∀ J, weight J ≤ bound

/-- The order weight `|J|^s`, at most `(b!)^s`. -/
def orderSourceWeight (s b : ℕ) : SourceWeight b where
  weight J := (Nat.card J : ℝ) ^ s
  bound := (b.factorial : ℝ) ^ s
  weight_nonneg _ := by positivity
  weight_le J := pow_card_subgroup_perm_le s b J

theorem SourceWeight.bound_nonneg {b : ℕ} (W : SourceWeight b) : 0 ≤ W.bound :=
  (W.weight_nonneg ⊥).trans (W.weight_le ⊥)

/-- The form of `sum_pow_card_mul_le_of_hot_cold` for any source weight. -/
theorem SourceWeight.sum_mul_le_of_hot_cold {b : ℕ} (W : SourceWeight b)
    (f cold : Subgroup (Equiv.Perm (Fin b)) → ℝ) (hot : Subgroup (Equiv.Perm (Fin b)) → Prop)
    (E : ℝ) (hf : ∀ J, 0 ≤ f J) (hcold_nonneg : ∀ J, 0 ≤ cold J)
    (hcold : ∀ J, ¬hot J → f J ≤ cold J)
    (hhot : ∑ J ∈ Finset.univ.filter hot, f J ≤ E) :
    ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * f J ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * cold J + W.bound * E := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ hot]
  rw [add_comm]
  apply add_le_add
  · calc
      _ ≤ ∑ J ∈ Finset.univ.filter (fun J => ¬hot J), W.weight J * cold J :=
        Finset.sum_le_sum fun J hJ =>
          mul_le_mul_of_nonneg_left (hcold J (Finset.mem_filter.mp hJ).2) (W.weight_nonneg J)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun J _ _ => mul_nonneg (W.weight_nonneg J) (hcold_nonneg J)
  · calc
      _ ≤ ∑ J ∈ Finset.univ.filter hot, W.bound * f J :=
        Finset.sum_le_sum fun J _ =>
          mul_le_mul_of_nonneg_right (W.weight_le J) (hf J)
      _ = W.bound * ∑ J ∈ Finset.univ.filter hot, f J := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hhot W.bound_nonneg

/-- A pointwise bound on the sources gives the summed bound for any source weight. -/
theorem SourceWeight.sum_mul_le_of_le {b : ℕ} (W : SourceWeight b)
    (f g : Subgroup (Equiv.Perm (Fin b)) → ℝ) (h : ∀ J, f J ≤ g J) :
    ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * f J ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * g J :=
  Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (h J) (W.weight_nonneg J)

/-! ### The local kernel bound -/

/-- The weighted form of
`fusionPhysical_growingQuotient_additiveTail_summedExceptional_kernel_bound`. -/
theorem fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound
    {R : Type*} [Group R] [Finite R] {w v b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (D T η θ δ c E : ℝ) (hD : 0 ≤ D)
    (hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
        ((D * (2 : ℝ) ^ (η * b)) * completeQuotientWeight (R := R) J +
          T * (2 : ℝ) ^ (θ * b))) + E) :
    (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card U : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) b w v D
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) η δ c +
          weightedWidthColdKernel s b w D
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) (η + c) *
            orderMomentRatio s b +
          weightedWidthColdKernel s b w T
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) θ *
            orderMomentRatio s b) +
      (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) * E := by
  let q := growingQuotientMoment δ (v : ℝ) (b : ℝ)
  let A : ℝ := Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w))))
  let t := growingQuotientThreshold c b
  let D' : ℝ := D * (2 : ℝ) ^ (η * b)
  let T' : ℝ := T * (2 : ℝ) ^ (θ * b)
  have hA : 0 < A := by
    dsimp [A]
    exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))))
  have hq : 1 ≤ q := growingQuotientMoment_pos δ (v : ℝ) (b : ℝ)
  have hD' : 0 ≤ D' := mul_nonneg hD (by positivity)
  have ht : 0 < t := growingQuotientThreshold_pos c b
  have hmain := weighted_hot_cold_sum_le
    (fun J : Subgroup (Equiv.Perm (Fin b)) => (Nat.card J : ℝ) ^ s)
    (fun J => D' * completeQuotientWeight (R := R) J) (completeQuotientWeight (R := R))
    (fun _ => by positivity) hD' ht (completeQuotientWeight_nonneg (R := R)) (fun _ => le_rfl) hq
    (completeQuotientWeight_orderMoment_le ρR hρR s b q)
  rw [← orderMoment_eq_fintype_sum] at hmain
  have hsplit : (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
      (D' * completeQuotientWeight (R := R) J + T')) =
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * (D' * completeQuotientWeight (R := R) J)) +
        orderMoment s b * T' := by
    simp only [mul_add]
    rw [Finset.sum_add_distrib, orderMoment_eq_fintype_sum, Finset.sum_mul]
  have hsum' : (∑ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum U P J) ≤
      (D' / t ^ (q - 1) * orderMoment s (b + q * v) + orderMoment s b * D' * t) +
        orderMoment s b * T' + E := by
    refine hsum.trans (add_le_add ?_ le_rfl)
    change (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
      (D' * completeQuotientWeight (R := R) J + T')) ≤ _
    rw [hsplit]
    exact add_le_add_left hmain _
  have hbound := fusionPhysical_summedSource_orderSum U P hP s _ hsum'
  have hm : 0 ≤ orderMoment s (b + q * v) := by
    rw [orderMoment_eq_fintype_sum]
    positivity
  have hhot : weightedQuotientNormalizedPointing s b w A *
      (D' / t ^ (q - 1) * orderMoment s (b + q * v)) ≤
      growingQuotientHotKernel (orderMoment s) b w v D A η δ c := by
    rw [← growingQuotient_hot_identity]
    apply mul_le_mul_of_nonneg_right (weightedQuotientNormalizedPointing_le s b w hA)
    positivity
  have hcold : weightedQuotientNormalizedPointing s b w A *
      (orderMoment s b * D' * t) =
      weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b := by
    unfold weightedQuotientNormalizedPointing weightedWidthColdKernel weightedWidthPointingRatio
      orderMomentRatio
    have hp : (2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b) = (2 : ℝ) ^ ((η + c) * b) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hb := ne_of_gt (weightedBenchmark_pos s b)
    rw [show orderMoment s b * D' * t =
      orderMoment s b * D * ((2 : ℝ) ^ (η * b) * (2 : ℝ) ^ (c * b)) by
        dsimp [D', t, growingQuotientThreshold]; ring, hp]
    field_simp
  have htail : weightedQuotientNormalizedPointing s b w A * (orderMoment s b * T') =
      weightedWidthColdKernel s b w T A θ * orderMomentRatio s b := by
    have hb := ne_of_gt (weightedBenchmark_pos s b)
    unfold weightedQuotientNormalizedPointing weightedWidthColdKernel weightedWidthPointingRatio
      orderMomentRatio
    dsimp [T']
    field_simp
  have hwp := weightedQuotientNormalizedPointing_nonneg s b w hA
  change _ ≤ (Nat.card U : ℝ) ^ s * (growingQuotientHotKernel (orderMoment s) b w v D A η δ c +
    weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b +
    weightedWidthColdKernel s b w T A θ * orderMomentRatio s b) +
    (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w A * E
  refine hbound.trans ?_
  have hrows : weightedQuotientNormalizedPointing s b w A *
      ((D' / t ^ (q - 1) * orderMoment s (b + q * v) + orderMoment s b * D' * t) +
        orderMoment s b * T') ≤
      growingQuotientHotKernel (orderMoment s) b w v D A η δ c +
        weightedWidthColdKernel s b w D A (η + c) * orderMomentRatio s b +
        weightedWidthColdKernel s b w T A θ * orderMomentRatio s b := by
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add ?_ hcold.le) htail.le
    simpa only [q, growingQuotientGraphDegree] using hhot
  calc
    _ = (Nat.card U : ℝ) ^ s * (weightedQuotientNormalizedPointing s b w A *
          ((D' / t ^ (q - 1) * orderMoment s (b + q * v) + orderMoment s b * D' * t) +
            orderMoment s b * T')) +
        (Nat.card U : ℝ) ^ s * weightedQuotientNormalizedPointing s b w A * E := by
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hrows (by positivity)) _

/-! ### Exceptional scalars -/

/-- A scalar dominated by a constant multiple of a decaying scalar decays. -/
def ExponentialScalarBound.ofLe {S S' : ℕ → ℝ} (E : ExponentialScalarBound S) (K : ℝ)
    (hK : 0 < K) (h : ∀ n, E.threshold ≤ n → S' n ≤ K * S n) : ExponentialScalarBound S' where
  threshold := E.threshold
  rate := E.rate
  constant := K * E.constant
  rate_pos := E.rate_pos
  constant_pos := mul_pos hK E.constant_pos
  bound := fun n hn => (h n hn).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (E.bound n hn) hK.le)

/-- The weighted exceptional scalar of a raw exceptional term `E` charged with `(b!)^s` decays
for every `s` once the pointed term charged with every factorial power decays. -/
def ExponentialScalarBound.orderOfRaw {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (E : ℕ → ℝ) (hE : ∀ b, 0 ≤ E b)
    (hraw : ∀ t : ℕ, ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
        ((b.factorial : ℝ) ^ t * E b)))
    (s : ℕ) :
    ExponentialScalarBound (fun b => (Nat.card U : ℝ) ^ s *
      weightedQuotientNormalizedPointing s b w
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ) *
      ((b.factorial : ℝ) ^ s * E b)) := by
  have hA : (0 : ℝ) < Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) := by
    exact_mod_cast Nat.card_pos (α := Subgroup.normalizer (U : Set (Equiv.Perm (Fin w))))
  refine ExponentialScalarBound.ofLe (hraw s) ((Nat.card U : ℝ) ^ s)
    (pow_pos (by exact_mod_cast Nat.card_pos) s) ?_
  intro b _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (weightedQuotientNormalizedPointing_le s b w hA)
    (mul_nonneg (by positivity) (hE b))


end SymmetricSubgroupAsymptotics.OrderMoments

end
