module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7RankTailNumericalRows
public import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage
public import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine

@[expose] public section

/-!
# Weighted terminal rows

The weighted form of `PreE7NumericalRankTailResidualChoice`. A terminal row of the large
residual sector bounds the weighted sum `∑ |H|^s` over the subgroups charged to one action, for
every natural predicate inside the broad pre-`E7` action predicate. Its comparator, cold, and
tail rows have the coefficients `D` and `T` of the count, which do not depend on `s`. The weight
of the action itself is the factor `|U|^s`. The exceptional scalar `X s` depends on `s`, and
decays exponentially for every `s`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding
  PreE7NumericalRankTailResidualChoice

/-- The weighted local bound of a terminal row. -/
def PreE7RankTailOrderBound (w : ℕ) (U : PreE7NonPairActionClass w) (D T : ℕ → ℝ) (v : ℕ)
    (eta delta cutoff alpha theta : ℝ) (X : ℕ → ℕ → ℝ) : Prop :=
  ∀ (s b : ℕ) (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop),
    FusionOrbitNatural (preE7NonPairAction w U) P →
    (∀ H, P H → preE7NoPairNoC3BroadActionPredicate w U b H) →
    (∑ᶠ K : FusionOrbitFamily (preE7NonPairAction w U)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w U) P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) b w v (D b) (preE7ActionNormalizer w U)
            eta delta cutoff +
          weightedWidthColdKernel s b w (D b) (preE7ActionNormalizer w U) alpha *
            orderMomentRatio s b +
          weightedWidthColdKernel s b w (T b) (preE7ActionNormalizer w U) theta *
            orderMomentRatio s b) + X s b

/-- A weighted terminal row. The fields other than `X`, `exceptional`, `exceptional_support`,
and `order_bound` are those of the count. The row also keeps its source-summed envelope for every
source weight (`envelope`), with the raw exceptional term `raw` and its decay. -/
structure PreE7NumericalRankTailResidualChoice (w : ℕ) (U : PreE7NonPairActionClass w) where
  D : ℕ → ℝ
  T : ℕ → ℝ
  v : ℕ
  eta : ℝ
  delta : ℝ
  cutoff : ℝ
  alpha : ℝ
  theta : ℝ
  X : ℕ → ℕ → ℝ
  alpha_eq : alpha = eta + cutoff
  D_nonneg : ∀ b, 0 ≤ D b
  T_nonneg : ∀ b, 0 ≤ T b
  T_le_D : ∀ b, T b ≤ D b
  parameters : PreE7CharacterEntryParameters preE7CharacterRho w v eta
    delta cutoff alpha theta
  main_total_growth :
    (∀ b, D b ≤ (2 : ℝ) ^
      (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)) ∨
    (∀ b, D b ≤ (2 : ℝ) ^
      (PrimitiveAffineImprimitiveBlockTransfer.affineComponentWidthCost w +
        8 * (w : ℝ) * Real.logb 2 (b + 1)))
  exceptional : ∀ s, FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) →
    ExponentialScalarBound (X s)
  exceptional_support : (∀ s, X s = 0) ∨ w ≤ 12288
  order_bound : PreE7RankTailOrderBound w U D T v eta delta cutoff alpha theta X
  R : Type
  [groupR : Group R]
  [finiteR : Finite R]
  action : R →* Equiv.Perm (Fin v)
  action_injective : Function.Injective action
  raw : ℕ → ℝ
  raw_nonneg : ∀ b, 0 ≤ raw b
  envelope : ∀ (b : ℕ) (P : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) → Prop),
    ∀ W : SourceWeight b,
    ∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w U) P J ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        ((D b * (2 : ℝ) ^ (eta * b)) * completeQuotientWeight (R := R) J +
          T b * (2 : ℝ) ^ (theta * b)) + W.bound * raw b
  rawExceptional : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) → ∀ t : ℕ,
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w U) * ((b.factorial : ℝ) ^ t * raw b))
  raw_support : (∀ b, raw b = 0) ∨ w ≤ 12288

attribute [instance] PreE7NumericalRankTailResidualChoice.groupR
  PreE7NumericalRankTailResidualChoice.finiteR

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

end
