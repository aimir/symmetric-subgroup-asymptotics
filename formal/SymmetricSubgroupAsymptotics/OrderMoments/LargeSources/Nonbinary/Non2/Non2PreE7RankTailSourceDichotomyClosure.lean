module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailNumericalRows

@[expose] public section

/-!
# Weighted rank-tail sources

The weighted forms of `PreE7RankTailOwnerSourceData` and `PreE7RankTailSourceOrYonedaTopData`.
An owner source is ordinary, one of the three special owners, or an `F20` source. A terminal
source is a weighted terminal row. The count also allows a selected Yoneda-top family, which no
classification source constructs, so the weighted form has no such summand.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding
  PreE7OrdinaryNumericalSourceData PreE7RankTailOwnerSourceData
  PreE7RankTailSourceOrYonedaTopData PreE7NumericalRankTailResidualChoice

/-- Concrete source of an owner. -/
inductive PreE7RankTailOwnerSourceData
    (w : ℕ) (U : PreE7NonPairActionClass w) : Type 1 where
  | ordinary (family : PreE7NoPairNoC3EarlierOwnerFamily)
      (source : PreE7OrdinaryNumericalSourceData family w U)
  | b6 (source : PreE7B6SourceData w U)
  | y1 (source : PreE7Y1SourceData w U)
  | sns2 (source : PreE7Sns2SourceData w U)
  | f20 (source : PreE7F20Source w U)

/-- An owner source or a weighted terminal row. The middle summand is empty: it keeps the shape
of the count, whose sources are built as `.inl` or `.inr (.inr _)`. -/
abbrev PreE7RankTailSourceOrYonedaTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) :=
  PreE7RankTailOwnerSourceData w U ⊕
    (PEmpty.{2} ⊕ PreE7NumericalRankTailResidualChoice w U)

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

end
