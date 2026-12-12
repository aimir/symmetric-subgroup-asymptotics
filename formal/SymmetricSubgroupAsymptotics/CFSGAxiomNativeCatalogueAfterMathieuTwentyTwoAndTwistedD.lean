import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo
import SymmetricSubgroupAsymptotics.TauCetiTwistedDOldModel

/-! SOURCE ONLY, UNCHECKED. Install only actual valid twisted-D carriers after
M22. Every other previous remaining callback is retained. The exact independent
natural fixed/derived/full-centre comparison must pass before selection; this
module neither supplies the remaining callback nor proves global CFSG or T1. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def IsTwistedD (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid),
    i = .lie ⟨.twistedD r q,hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.Remaining i ∧ ¬IsTwistedD i

/-- Same actual valid datum and literal old twisted-D target, uniformly in
rank and field characteristic. No recognition or simplicity premise. -/
def twistedDWitness (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.twistedD r q) : ModelWitness d.Group := by
  have hv : (LieTypeIndex.twistedD r q).Valid := hd ▸ d.property
  have hrange : 4 ≤ r := by
    simpa only [LieTypeIndex.InStandardRange] using hv.1
  let pp := TauCetiUntwistedAOldModel.oldPrimePower q
  let j : CFSG.Index := .twistedD r pp hrange
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change ValidLieTypeIndex.Group d ≃* CFSG.Models.TwistedD r pp
  exact TauCetiTwistedDOldModel.classifiedEquivOfEq d r q hd

theorem remaining_not_twistedD (i : TauCeti.CFSGIndex) (h : Remaining i)
    (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid) :
    i ≠ .lie ⟨.twistedD r q,hv⟩ := fun he => h.2 ⟨r,q,hv,he⟩

theorem remaining_not_mathieuTwentyTwo (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M22 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_mathieuTwentyTwo i h.1

theorem remaining_not_coThree (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Co3 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_coThree i h.1

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

/-- Restore the predecessor callback by handling only the actual twisted-D
constructor; every other branch receives precisely the predecessor obligation. -/
theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases ht : IsTwistedD i
  · obtain ⟨r,q,hv,rfl⟩ := ht
    exact ⟨twistedDWitness ⟨.twistedD r q,hv⟩ r q rfl⟩
  · exact bridges i hn ⟨hr,ht⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD
