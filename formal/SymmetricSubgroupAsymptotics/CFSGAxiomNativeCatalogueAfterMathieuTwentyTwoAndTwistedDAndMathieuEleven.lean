import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD
import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndMathieuEleven
import SymmetricSubgroupAsymptotics.M11ActualNativeOldEquivalence

/-! SOURCE ONLY, UNCHECKED. Remove only actual M11 from the checked after-M22
carrier frontier. All other carrier obligations retain their existing meaning.
This is not a global CFSG or T1 closure. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.Remaining i ∧ i ≠ .sporadic .M11

def mathieuElevenWitness : ModelWitness TauCeti.SporadicName.M11.Group :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndMathieuEleven.mathieuElevenWitness

theorem remaining_not_mathieuEleven (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M11 := h.2

theorem remaining_not_mathieuTwentyTwo (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M22 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.remaining_not_mathieuTwentyTwo i h.1

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .M11
  · subst i
    exact ⟨mathieuElevenWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven
