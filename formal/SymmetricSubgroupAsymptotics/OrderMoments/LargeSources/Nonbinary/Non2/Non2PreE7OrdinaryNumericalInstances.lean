module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7CompleteSourceComparator

@[expose] public section

/-!
# Weighted ordinary sources

The weighted form of `PreE7OrdinaryNumericalSourceData`. The six template sources are those of
the count: their certificates bound each complete source separately, so they give weighted rows
directly. A generic package carries its weighted bound (`PreE7EarlierOrderPackage`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding
  PreE7OrdinaryNumericalSourceData

/-- One of the ordinary template sources on a literal family/action pair, or a weighted
package. -/
inductive PreE7OrdinaryNumericalSourceData
    (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (w : ℕ) (i : PreE7NonPairActionClass w) : Type 1 where
  | refined (hfamily : IsPreE7RefinedCapacityFamily family)
      (source : RefinedCapacityCertificateSourceData family w i)
  | comparator (hfamily : IsPreE7ComparatorAbelianTowerFamily family)
      (source : ComparatorAbelianTowerCertificateSourceData family w i)
  | character (hfamily : IsPreE7CharacterFamily family)
      (source : PreE7CharacterMenuSourceData family hfamily w i)
  | semisimple (hfamily : IsPreE7OrdinarySemisimpleFamily family)
      (source : SemisimpleCertificateSourceData family w i)
  | completeSource (source : PreE7CompleteSourceNumericalData family w i)
  | small (source : PreE7SmallAdditiveNumericalData family w i)
  | package (source : PreE7EarlierOrderPackage family w i)

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

end
