module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailNumericalRows

@[expose] public section

/-!
# Weighted raw summed sources for the exceptional binary pair actions

The weighted forms of `PreE7DegreeTwoPairQuotientSummedEnvelope` and
`PreE7DegreeTwoPairSummedSource`. Each keeps the fields of the count and adds `weightedSummed`,
the same source-summed envelope for every source weight, such as `|J|^s` (`orderSummed`). Its
exceptional term is the exceptional term of the count times the bound of the weight, `(b!)^s` for
`|J|^s`, since the weight of a hot source is at most the bound.

The numerical margins add the weighted envelope with their own coefficients, and the decay of
the raw exceptional term charged with every factorial power (`rawExceptional`). They install a weighted terminal row (`toResidualChoice` and
`toResidualChoiceAdditive`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding
  PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairSummedSource
  PreE7NumericalRankTailResidualChoice

/-- The weighted pre-padding form of a correlated pair estimate. -/
structure PreE7DegreeTwoPairQuotientSummedEnvelope
    (Q : Type) [Group Q] [Finite Q] : Type 1 where
  R : Type
  [groupR : Group R]
  [finiteR : Finite R]
  mainCoefficient : ℝ
  coldCoefficient : ℕ → ℝ
  eta : ℝ
  theta : ℝ
  mainCoefficient_nonneg : 0 ≤ mainCoefficient
  coldCoefficient_nonneg : ∀ b, 0 ≤ coldCoefficient b
  exceptionalRaw : ℕ → ℝ
  exceptionalRaw_nonneg : ∀ b, 0 ≤ exceptionalRaw b
  summed : ∀ b : ℕ,
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        completeQuotientWeight (R := Q) J) ≤
      ((∑ J : Subgroup (Equiv.Perm (Fin b)),
          ((mainCoefficient * (2 : ℝ) ^ (eta * b)) *
                completeQuotientWeight (R := R) J +
              coldCoefficient b * (2 : ℝ) ^ (theta * b))) +
          exceptionalRaw b)
  weightedSummed : ∀ (b : ℕ) (W : SourceWeight b),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := Q) J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
          ((mainCoefficient * (2 : ℝ) ^ (eta * b)) *
                completeQuotientWeight (R := R) J +
              coldCoefficient b * (2 : ℝ) ^ (theta * b))) +
        W.bound * exceptionalRaw b

attribute [instance]
  PreE7DegreeTwoPairQuotientSummedEnvelope.groupR
  PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR

/-- The envelope weighted by order. -/
theorem PreE7DegreeTwoPairQuotientSummedEnvelope.orderSummed {Q : Type} [Group Q] [Finite Q]
    (S : PreE7DegreeTwoPairQuotientSummedEnvelope Q) (s b : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * completeQuotientWeight (R := Q) J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          ((S.mainCoefficient * (2 : ℝ) ^ (S.eta * b)) *
                completeQuotientWeight (R := S.R) J +
              S.coldCoefficient b * (2 : ℝ) ^ (S.theta * b))) +
        (b.factorial : ℝ) ^ s * S.exceptionalRaw b :=
  S.weightedSummed b (orderSourceWeight s b)

/-- The weighted complete-source estimate before physical pointing. -/
structure PreE7DegreeTwoPairSummedSource
    (w : ℕ) (U : PreE7NonPairActionClass w) : Type 1 where
  R : Type
  [groupR : Group R]
  [finiteR : Finite R]
  v : ℕ
  action : R →* Equiv.Perm (Fin v)
  action_injective : Function.Injective action
  mainCoefficient : ℝ
  coldCoefficient : ℕ → ℝ
  eta : ℝ
  theta : ℝ
  mainCoefficient_nonneg : 0 ≤ mainCoefficient
  coldCoefficient_nonneg : ∀ b, 0 ≤ coldCoefficient b
  exceptionalRaw : ℕ → ℝ
  exceptionalRaw_nonneg : ∀ b, 0 ≤ exceptionalRaw b
  summed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      ((∑ J : Subgroup (Equiv.Perm (Fin b)),
          ((mainCoefficient * (2 : ℝ) ^ (eta * b)) *
                completeQuotientWeight (R := R) J +
              coldCoefficient b * (2 : ℝ) ^ (theta * b))) +
          exceptionalRaw b)
  weightedSummed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
          ((mainCoefficient * (2 : ℝ) ^ (eta * b)) *
                completeQuotientWeight (R := R) J +
              coldCoefficient b * (2 : ℝ) ^ (theta * b))) +
        W.bound * exceptionalRaw b

attribute [instance]
  PreE7DegreeTwoPairSummedSource.groupR
  PreE7DegreeTwoPairSummedSource.finiteR

namespace PreE7DegreeTwoPairSummedSource

variable {w : ℕ} {U : PreE7NonPairActionClass w}
  (S : PreE7DegreeTwoPairSummedSource w U)

/-- The source weighted by order. -/
theorem orderSummed (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          ((S.mainCoefficient * (2 : ℝ) ^ (S.eta * b)) *
                completeQuotientWeight (R := S.R) J +
              S.coldCoefficient b * (2 : ℝ) ^ (S.theta * b))) +
        (b.factorial : ℝ) ^ s * S.exceptionalRaw b :=
  S.weightedSummed b P (orderSourceWeight s b)

/-- The normalized exceptional scalar attached to the raw source. -/
def exceptionalScalar (b : ℕ) : ℝ :=
  growingQuotientNormalizedPointing b w
      (Nat.card (Subgroup.normalizer
        (preE7NonPairAction w U : Set (Equiv.Perm (Fin w)))) : ℝ) *
    S.exceptionalRaw b

/-- The weighted normalized exceptional scalar attached to the raw source. -/
def orderExceptionalScalar (s b : ℕ) : ℝ :=
  (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
      weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w U) *
    ((b.factorial : ℝ) ^ s * S.exceptionalRaw b)

/-- The weighted pointing is at most the pointing of the count. -/
theorem orderExceptionalScalar_le (s b : ℕ) :
    S.orderExceptionalScalar s b ≤
      (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
        (growingQuotientNormalizedPointing b w (preE7ActionNormalizer w U) *
          ((b.factorial : ℝ) ^ s * S.exceptionalRaw b)) := by
  unfold orderExceptionalScalar
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right
    (weightedQuotientNormalizedPointing_le s b w (preE7ActionNormalizer_pos w U))
  exact mul_nonneg (by positivity) (S.exceptionalRaw_nonneg b)

/-- Numerical data which turns a weighted raw pair source into the terminal row. -/
structure NumericalMargin : Type where
  D : ℕ → ℝ
  combinedEta : ℝ
  delta : ℝ
  cutoff : ℝ
  alpha : ℝ
  alpha_eq : alpha = combinedEta + cutoff
  D_nonneg : ∀ b, 0 ≤ D b
  width_upper : w ≤ 12288
  parameters : PreE7CharacterEntryParameters preE7CharacterRho w S.v combinedEta
    delta cutoff alpha 0
  total_growth : ∀ b,
    D b ≤ (2 : ℝ) ^
      (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)
  combined_summed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      ((∑ J : Subgroup (Equiv.Perm (Fin b)),
          ((D b * (2 : ℝ) ^ (combinedEta * b)) *
              completeQuotientWeight (R := S.R) J +
            0 * (2 : ℝ) ^ ((0 : ℝ) * b))) + S.exceptionalRaw b)
  exceptional : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) →
    ExponentialScalarBound S.exceptionalScalar
  combined_weightedSummed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
          ((D b * (2 : ℝ) ^ (combinedEta * b)) *
              completeQuotientWeight (R := S.R) J +
            0 * (2 : ℝ) ^ ((0 : ℝ) * b))) +
        W.bound * S.exceptionalRaw b
  rawExceptional : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) → ∀ t : ℕ,
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w U) * ((b.factorial : ℝ) ^ t * S.exceptionalRaw b))

/-- The combined envelope weighted by order. -/
theorem NumericalMargin.combined_orderSummed (M : S.NumericalMargin) (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          ((M.D b * (2 : ℝ) ^ (M.combinedEta * b)) *
              completeQuotientWeight (R := S.R) J +
            0 * (2 : ℝ) ^ ((0 : ℝ) * b))) +
        (b.factorial : ℝ) ^ s * S.exceptionalRaw b :=
  M.combined_weightedSummed b P (orderSourceWeight s b)

/-- The weighted exceptional scalar decays for every weight exponent. -/
def NumericalMargin.orderExceptional (M : S.NumericalMargin) (s : ℕ)
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (S.orderExceptionalScalar s) :=
  ExponentialScalarBound.orderOfRaw (preE7NonPairAction w U) S.exceptionalRaw
    S.exceptionalRaw_nonneg (M.rawExceptional hc) s

/-- Numerical data retaining the source-independent cold term as the additive continuation
row. -/
structure AdditiveNumericalMargin : Type where
  D : ℕ → ℝ
  T : ℕ → ℝ
  eta : ℝ
  theta : ℝ
  delta : ℝ
  cutoff : ℝ
  alpha : ℝ
  alpha_eq : alpha = eta + cutoff
  D_nonneg : ∀ b, 0 ≤ D b
  T_nonneg : ∀ b, 0 ≤ T b
  T_le_D : ∀ b, T b ≤ D b
  width_upper : w ≤ 12288
  parameters : PreE7CharacterEntryParameters preE7CharacterRho w S.v eta
    delta cutoff alpha theta
  total_growth : ∀ b,
    D b ≤ (2 : ℝ) ^
      (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)
  summed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      ((∑ J : Subgroup (Equiv.Perm (Fin b)),
          ((D b * (2 : ℝ) ^ (eta * b)) *
              completeQuotientWeight (R := S.R) J +
            T b * (2 : ℝ) ^ (theta * b))) + S.exceptionalRaw b)
  exceptional : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) →
    ExponentialScalarBound S.exceptionalScalar
  weightedSummed : ∀ (b : ℕ)
      (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b),
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
          ((D b * (2 : ℝ) ^ (eta * b)) *
              completeQuotientWeight (R := S.R) J +
            T b * (2 : ℝ) ^ (theta * b))) +
        W.bound * S.exceptionalRaw b
  rawExceptional : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) → ∀ t : ℕ,
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w U) * ((b.factorial : ℝ) ^ t * S.exceptionalRaw b))

/-- The additive envelope weighted by order. -/
theorem AdditiveNumericalMargin.orderSummed (M : S.AdditiveNumericalMargin) (s b : ℕ)
    (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * fusionCompleteSourceSum (preE7NonPairAction w U) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          ((M.D b * (2 : ℝ) ^ (M.eta * b)) *
              completeQuotientWeight (R := S.R) J +
            M.T b * (2 : ℝ) ^ (M.theta * b))) +
        (b.factorial : ℝ) ^ s * S.exceptionalRaw b :=
  M.weightedSummed b P (orderSourceWeight s b)

/-- The weighted exceptional scalar decays for every weight exponent. -/
def AdditiveNumericalMargin.orderExceptional (M : S.AdditiveNumericalMargin) (s : ℕ)
    (hc : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (S.orderExceptionalScalar s) :=
  ExponentialScalarBound.orderOfRaw (preE7NonPairAction w U) S.exceptionalRaw
    S.exceptionalRaw_nonneg (M.rawExceptional hc) s

/-- Install an additive weighted raw source without merging its two slopes. -/
noncomputable def toResidualChoiceAdditive
    (M : S.AdditiveNumericalMargin) :
    PreE7NumericalRankTailResidualChoice w U where
  D := M.D
  T := M.T
  v := S.v
  eta := M.eta
  delta := M.delta
  cutoff := M.cutoff
  alpha := M.alpha
  theta := M.theta
  X := S.orderExceptionalScalar
  alpha_eq := M.alpha_eq
  D_nonneg := M.D_nonneg
  T_nonneg := M.T_nonneg
  T_le_D := M.T_le_D
  parameters := M.parameters
  main_total_growth := .inl M.total_growth
  exceptional := M.orderExceptional
  exceptional_support := Or.inr M.width_upper
  order_bound := by
    intro s b P hP _
    have h :=
      fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound
        (preE7NonPairAction w U) P hP s S.action S.action_injective (M.D b) (M.T b)
        M.eta M.theta M.delta M.cutoff ((b.factorial : ℝ) ^ s * S.exceptionalRaw b)
        (M.D_nonneg b) (M.weightedSummed b P (orderSourceWeight s b))
    rw [← M.alpha_eq] at h
    exact h
  R := S.R
  action := S.action
  action_injective := S.action_injective
  raw := S.exceptionalRaw
  raw_nonneg := S.exceptionalRaw_nonneg
  envelope := fun b P W => M.weightedSummed b P W
  rawExceptional := M.rawExceptional
  raw_support := Or.inr M.width_upper

/-- Install the weighted raw summed source as a concrete pre-`E7` terminal row. -/
noncomputable def toResidualChoice
    (M : S.NumericalMargin) :
    PreE7NumericalRankTailResidualChoice w U where
  D := M.D
  T := fun _ => 0
  v := S.v
  eta := M.combinedEta
  delta := M.delta
  cutoff := M.cutoff
  alpha := M.alpha
  theta := 0
  X := S.orderExceptionalScalar
  alpha_eq := M.alpha_eq
  D_nonneg := M.D_nonneg
  T_nonneg := fun _ => le_rfl
  T_le_D := fun b => M.D_nonneg b
  parameters := M.parameters
  main_total_growth := .inl M.total_growth
  exceptional := M.orderExceptional
  exceptional_support := Or.inr M.width_upper
  order_bound := by
    intro s b P hP _
    have h :=
      fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound
        (preE7NonPairAction w U) P hP s S.action S.action_injective (M.D b) 0
        M.combinedEta 0 M.delta M.cutoff ((b.factorial : ℝ) ^ s * S.exceptionalRaw b)
        (M.D_nonneg b) (M.combined_weightedSummed b P (orderSourceWeight s b))
    rw [← M.alpha_eq] at h
    exact h
  R := S.R
  action := S.action
  action_injective := S.action_injective
  raw := S.exceptionalRaw
  raw_nonneg := S.exceptionalRaw_nonneg
  envelope := fun b P W => M.combined_weightedSummed b P W
  rawExceptional := M.rawExceptional
  raw_support := Or.inr M.width_upper

end PreE7DegreeTwoPairSummedSource

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

end
