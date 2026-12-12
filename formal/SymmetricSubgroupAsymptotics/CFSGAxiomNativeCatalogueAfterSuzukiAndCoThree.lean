import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki
import SymmetricSubgroupAsymptotics.CoThreeActualTauCetiOldModelEquivalence

/-! Literal actual Co3 carrier installer. The comparison uses the genuine
native-to-TauCeti map and the same decoded matrix seeds. The callback for
every other unfinished constructor is preserved. This module does not
import the upstream classification theorem or claim the callback inhabited. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.Remaining i ∧
    i ≠ .sporadic .Co3

/-- The equivalence has no presentation-recognition or cardinality premise. -/
def coThreeWitness : ModelWitness TauCeti.SporadicName.Co3.Group := by
  let j : CFSG.Index := .sporadic .co3
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.Co3.Group ≃* CFSG.Models.MatrixGroups.Co3.Model
  exact CoThreeActualTauCetiOldModelEquivalence.equiv

theorem remaining_not_coThree (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Co3 := h.2

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .Co3
  · subst i
    exact ⟨coThreeWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree
