import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional
import SymmetricSubgroupAsymptotics.NativeFiniteSporadicCarrierEquivalences

/-! Carrier-only successor installing the constructed finite-native menu.
No historical J2/Ru/Th equivalence and no global classification/T1 assertion.
The predecessor is the checked joint E6/E7/E8/twisted-E6/triality-D4 installer.
Its existing predicates and source proofs are reused from the current pinned checkout. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh
open TauCeti CFSGNativeFiniteSporadicData
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def finiteWitness (j : Index) : ModelWitness (actualName j).Group :=
  ⟨.inr (.finite j), (NativeFiniteSporadicCarrierEquivalences.equiv j).symm⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.Remaining i ∧
    ∀ j : Index, i ≠ .sporadic (actualName j)

theorem remaining_not_j2 (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .J2 := h.2 .j2

theorem remaining_not_ru (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Ru := h.2 .ru

theorem remaining_not_th (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Th := h.2 .th

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : ∃ j : Index, i = .sporadic (actualName j)
  · obtain ⟨j,rfl⟩ := he
    exact ⟨finiteWitness j⟩
  · exact bridges i hn ⟨hr,fun j hj => he ⟨j,hj⟩⟩
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh
