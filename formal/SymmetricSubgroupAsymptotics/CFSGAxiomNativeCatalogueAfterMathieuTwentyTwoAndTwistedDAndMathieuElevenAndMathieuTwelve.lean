import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven
import SymmetricSubgroupAsymptotics.M12ActualNativeOldEquivalence

/-! SOURCE ONLY, UNCHECKED. Remove ONLY actualM12 from the checked joint
M11/TwistedD internal carrier frontier. All other callbacks retain their exact
meaning. No global classifier or publicT1 assertion is made here. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven.Remaining i ∧ i ≠ .sporadic .M12

def mathieuTwelveWitness : ModelWitness TauCeti.SporadicName.M12.Group := by
  let j : CFSG.Index := .sporadic .m12
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.M12.Group ≃* CFSG.Models.Presentations.M12.Model
  exact M12ActualNativeOldEquivalence.actualEquivOld

theorem remaining_not_mathieuTwelve (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M12 := h.2

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .M12
  · subst i
    exact ⟨mathieuTwelveWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve
