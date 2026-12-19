module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCompositionExtension
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawChart

@[expose] public section

/-! Actual-series composition bound from the full original nonaffine
socle and its actual outer-wreath embedding. No numerical simple-group
bound is assumed, and no quotient series is substituted for the input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGNonaffineCoarseComposition
open PrimitiveSocleRawStructure
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

theorem quotient_card_le_outer_wreath :
    Nat.card (G ⧸ finiteGroupSocle G) ≤
      Nat.card (Outer D.Simple) ^ D.factorCount * D.factorCount.factorial := by
  have h := Nat.card_le_card_of_injective D.quotientEmbedding D.quotientEmbedding_injective
  simpa only [OuterWreathPermutationCompression.Wreath, PermutationalWreathProduct.natCard_eq,
    Nat.card_fin, Nat.card_perm] using! h

end SymmetricSubgroupAsymptotics.CFSGNonaffineCoarseComposition
