import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.ConwayTwoIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicSectionFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoNumericalData2300
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoOriginalNativeEquivalenceOfSimple
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactCoOneIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1CheckedRowSeedUnitsEquivalence
import CFSG.Sporadic.Schreier.Co1Lift
import CFSG.Sporadic.Schreier.Co1OuterImage

/-! The class bounds for the first two Conway groups. The second one is a subgroup of the first. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataConway
open PrimitiveSocleRawStructure PrimitiveNonaffineBudget StrongClassBoundPrimitiveReduction SimpleIndexFloor
open CFSG.Sporadic.Co2Cert CFSG.Sporadic.Co1Schreier
attribute [local irreducible] co2PermEquiv co1GAEquiv stabSubEquiv
  CoTwoOriginalNativeEquivalenceOfSimple.equiv Co1CheckedRowSeedUnitsEquivalence.nativeToOld

theorem budget2 : Budget 160 ((42305421312000 / 160 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem budget1 : Budget 160 ((4157776806543360000 / 160 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

abbrev Two := CFSG.Blueprint.NativeSporadic.Co2
abbrev One := CFSG.Blueprint.NativeSporadic.Co1

section
variable {G H A B : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] [Group A] [Group B]

private theorem floor_of_equiv (e : H ≃* co2P) (f : H ≃* G) : Floor G 160 :=
  ConwayTwoIndexFloor.floor (f.toMonoidHom.comp e.symm.toMonoidHom) (f.injective.comp e.symm.injective)

private theorem floor_of_subgroup (e : H ≃* co2P) (K : Subgroup A) (s : K ≃* H) (a : B ≃* A) (f : B ≃* G) :
    Floor G 160 :=
  ConwayTwoIndexFloor.floor
    (f.toMonoidHom.comp (a.symm.toMonoidHom.comp (K.subtype.comp (s.symm.toMonoidHom.comp e.symm.toMonoidHom))))
    (f.injective.comp (a.symm.injective.comp (K.subtype_injective.comp (s.symm.injective.comp e.symm.injective))))

private theorem data_of (hn : ¬IsMulCommutative G) (f : H ≃* G) (o : ℕ) (hcard : Nat.card H = o)
    (hout : Nat.card (Outer G) ≤ 2) (hf : Floor G 160) (hb : Budget 160 ((o / 160 + 1) * 2)) (hs : 160 ^ 2 < o) :
    BoundedData G :=
  SporadicSectionFloor.boundedData hn o 2 160 ((Nat.card_congr f.symm.toEquiv).trans hcard) hout hf (by decide) hb hs
end

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem two (hn : ¬IsMulCommutative G) (e : Two ≃* G) : BoundedData G :=
  @data_of G Two inferInstance inferInstance inferInstance inferInstance hn e 42305421312000 natCard_Co2
    (@ActualSporadicNumericalTransport.outer_card_le_two G Two inferInstance inferInstance e.symm
      CoTwoNumericalData2300.outer_card_le_two)
    (@floor_of_equiv G Two inferInstance inferInstance inferInstance inferInstance co2PermEquiv e) budget2 (by decide)

theorem one (hn : ¬IsMulCommutative G) (e : One ≃* G) : BoundedData G :=
  @data_of G One inferInstance inferInstance inferInstance inferInstance hn e 4157776806543360000
    CFSG.Sporadic.Co1.card_Co1
    (@ActualSporadicNumericalTransport.outer_card_le_two G One inferInstance inferInstance e.symm
      SporadicHypotheses.co1_native_outer_le_two)
    (@floor_of_subgroup G Two GA One inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      co2PermEquiv stabSub stabSubEquiv co1GAEquiv e) budget1 (by decide)

end SymmetricSubgroupAsymptotics.BoundedDataConway
