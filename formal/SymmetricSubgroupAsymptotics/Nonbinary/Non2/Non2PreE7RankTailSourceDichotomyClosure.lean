module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7RankTailOwnerOrJointTopClosure
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.Markers.MarkedC4CaseIComplete
public import SymmetricSubgroupAsymptotics.Markers.MarkedC4CaseIIPeel
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7F20MarkedC4Numerics
public import SymmetricSubgroupAsymptotics.Markers.MarkedC4PublishedEncodingReduction
public import SymmetricSubgroupAsymptotics.Markers.MarkedC4HallSpliceCount

@[expose] public section

/-!
# Source-level rank-tail dichotomy for T1

The owner proposition used by the numerical recurrence is existential.  This
module exposes its actual constructors: one of the four ordinary template
sources, one of the three correlated rank-tail sources, or the retained
joint top/Yoneda data.  Thus subsequent action-exhaustion proofs construct
mathematical certificates rather than historical labels.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

/-- Concrete source of an owner already integrated into the rank-tail
catalogue. -/
inductive PreE7RankTailOwnerSourceData
    (w : ℕ) (U : PreE7NonPairActionClass w) : Type 1 where
  | ordinary (family : PreE7NoPairNoC3EarlierOwnerFamily)
      (source : PreE7OrdinaryNumericalSourceData family w U)
  | b6 (source : PreE7B6SourceData w U)
  | y1 (source : PreE7Y1SourceData w U)
  | sns2 (source : PreE7Sns2SourceData w U)
  | f20 (source : PreE7F20Source w U)

/-- Exact source-facing remaining theorem on one retained action. -/
abbrev PreE7RankTailSourceOrJointTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) :=
  PreE7RankTailOwnerSourceData w U ⊕
    PreE7NumericalResidualJointTopCellSourceData w U

/-- Construction-facing version with explicit selected Yoneda-top
families.  The final summand is reserved for correlated physical rows whose
valid estimate is already source-summed and therefore cannot be represented
by a pointwise Yoneda envelope. -/
abbrev PreE7RankTailSourceOrYonedaTopData
    (w : ℕ) (U : PreE7NonPairActionClass w) :=
  PreE7RankTailOwnerSourceData w U ⊕
    (PreE7NumericalResidualYonedaTopFamilySourceData w U ⊕
      PreE7NumericalRankTailResidualChoice w U)

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
