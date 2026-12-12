import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedA
import SymmetricSubgroupAsymptotics.TauCetiSuzukiOldMatrixModel

/-! Narrow literal-carrier refinement. Every actual valid Suzuki carrier
is sent to its original old matrix model by the proved parameter-shear
comparison. All predecessor targets and remaining callbacks are retained.
No upstream classification theorem or public CFSG axiom is imported. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def IsSuzuki (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid),
    i = .lie ⟨.suzuki m,hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterTwistedA.Remaining i ∧ ¬IsSuzuki i

/-- The SAME actual valid Suzuki classifier carrier, mapped by the proved
old-matrix comparison rather than by constructor-name identification. -/
def suzukiWitness (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    ModelWitness (ValidLieTypeIndex.Group (⟨.suzuki m,hv⟩ : ValidLieTypeIndex)) := by
  have hm : 1 ≤ m := by
    simpa only [LieTypeIndex.InStandardRange] using hv.1
  let j : CFSG.Index := .suzuki m hm
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change ValidLieTypeIndex.Group (⟨.suzuki m,hv⟩ : ValidLieTypeIndex) ≃*
    CFSG.Models.Suzuki m
  exact TauCetiSuzukiOldMatrixModel.actualEquivOld m hv

theorem remaining_not_suzuki (i : TauCeti.CFSGIndex) (h : Remaining i)
    (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    i ≠ .lie ⟨.suzuki m,hv⟩ := fun he => h.2 ⟨m,hv,he⟩

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedA.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedA.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

/-- Installs every valid Suzuki carrier and recovers the exact previous
callback. All other obligations are passed through unchanged. -/
theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterTwistedA.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases hs : IsSuzuki i
  · obtain ⟨m,hv,rfl⟩ := hs
    exact ⟨suzukiWitness m hv⟩
  · exact bridges i hn ⟨hr,hs⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki
