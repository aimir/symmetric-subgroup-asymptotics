module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7CompleteSourceComparator

@[expose] public section

/-!
# Weighted sources: `Non2PreE7CompleteSourceComparator`

The weighted large residual sector adds methods to some types of `Non2PreE7CompleteSourceComparator`. This file
names those types inside the weighted namespace (`abbrev`), so that a method call on a
value of such a type finds the weighted method. Every other declaration is used from
`Non2PreE7CompleteSourceComparator`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData
attribute [instance]
  PreE7CompleteSourceComparatorCertificate.groupR
  PreE7CompleteSourceComparatorCertificate.finiteR
namespace PreE7CompleteSourceComparatorCertificate
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7CompleteSourceComparatorCertificate
variable {family : PreE7NoPairNoC3EarlierOwnerFamily}
  {w : ℕ} {i : PreE7NonPairActionClass w}
end PreE7CompleteSourceComparatorCertificate
/-- The old type `PreE7CompleteSourceNumericalData`. Its weighted methods live in this namespace. -/
abbrev PreE7CompleteSourceNumericalData := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7CompleteSourceNumericalData

/-- The old type `PreE7SemisimpleCompleteSourceData`. Its weighted methods live in this namespace. -/
abbrev PreE7SemisimpleCompleteSourceData := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleCompleteSourceData

namespace PreE7SemisimpleCompleteSourceData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleCompleteSourceData
variable {family : PreE7NoPairNoC3EarlierOwnerFamily}
  {w : ℕ} {i : PreE7NonPairActionClass w}
  (D : PreE7SemisimpleCompleteSourceData family w i)
end PreE7SemisimpleCompleteSourceData
/-- The old type `PreE7SemisimpleDirectCompleteSourceData`. Its weighted methods live in this namespace. -/
abbrev PreE7SemisimpleDirectCompleteSourceData := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleDirectCompleteSourceData

namespace PreE7SemisimpleDirectCompleteSourceData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SemisimpleDirectCompleteSourceData
variable {family : PreE7NoPairNoC3EarlierOwnerFamily}
  {w : ℕ} {i : PreE7NonPairActionClass w}
  (D : PreE7SemisimpleDirectCompleteSourceData family w i)
end PreE7SemisimpleDirectCompleteSourceData
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
