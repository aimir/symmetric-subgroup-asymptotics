import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueCarrierData
import SymmetricSubgroupAsymptotics.CFSGCatalogueWithNativeGTwoFFour
import SymmetricSubgroupAsymptotics.TauCetiTwistedAOldModel

/-! Internal discharge of EVERY valid graph-twisted-A carrier obligation.
The predecessor's native G2/F4 targets and all completed old bridges are
retained. The only callback is for constructors still genuinely unfinished.
This does not alter the public CFSG axiom or assert that callback inhabited. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedA
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def IsTwistedA (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid),
    i = .lie ⟨.twistedA r q,hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGCatalogueWithNativeGTwoFFour.Remaining i ∧ ¬IsTwistedA i

/-- Actual carrier map, indexed by the SAME valid classifier datum. -/
def twistedAWitness (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.twistedA r q) : ModelWitness d.Group := by
  have hv : (LieTypeIndex.twistedA r q).Valid := hd ▸ d.property
  let pp := TauCetiUntwistedAOldModel.oldPrimePower q
  have hrange : 2 ≤ r ∧ (r = 2 → 3 ≤ pp.order) := by
    simpa only [LieTypeIndex.InStandardRange,pp,TauCetiUntwistedAOldModel.oldPrimePower,CFSG.PrimePower.order,
      TauCeti.PrimePower.card_def] using hv.1
  let j : CFSG.Index := .twistedA r pp hrange.1 (by
    intro heq
    have hh := hrange.2 heq
    omega)
  have hj : j ≠ .sporadic .monster := by dsimp only [j]; intro he; cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change ValidLieTypeIndex.Group d ≃* CFSG.Models.TwistedA r pp
  exact TauCetiTwistedAOldModel.classifiedEquivOfEq d r q hd

theorem remaining_not_twistedA (i : TauCeti.CFSGIndex) (h : Remaining i)
    (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid) :
    i ≠ .lie ⟨.twistedA r q,hv⟩ := fun he => h.2 ⟨r,q,hv,he⟩

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGCatalogueWithNativeGTwoFFour.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGCatalogueWithNativeGTwoFFour.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

/-- Installs the proved twisted-A maps and leaves every other previous
obligation exactly where it was. Native G2/F4 remain handled by predecessor. -/
theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueCarrierData.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases ht : IsTwistedA i
  · obtain ⟨r,q,hv,rfl⟩ := ht
    exact ⟨twistedAWitness ⟨.twistedA r q,hv⟩ r q rfl⟩
  · exact bridges i hn ⟨hr,ht⟩


end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedA
