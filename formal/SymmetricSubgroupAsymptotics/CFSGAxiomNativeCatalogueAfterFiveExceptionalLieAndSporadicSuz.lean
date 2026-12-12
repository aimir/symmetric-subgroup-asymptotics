import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional
import SymmetricSubgroupAsymptotics.SuzActualClassifiedOldEquivalence

/-! SOURCE ONLY, UNCHECKED. Installs only the sporadic Suz classified carrier
into the checked five-exceptional-Lie predecessor. Other carrier predicates,
literal/native G2/F4 witnesses, and quantitative payload callbacks are retained.
This source does not assert global CFSG or T1 closure. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.Remaining i ∧
    i ≠ .sporadic .Suz

def sporadicSuzWitness : ModelWitness TauCeti.SporadicName.Suz.Group := by
  let j : CFSG.Index := .sporadic .suz
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.Suz.Group ≃* CFSG.Models.MatrixGroups.Suz.Model
  exact SuzActualClassifiedOldEquivalence.actualEquivOld

theorem remaining_not_sporadicSuz (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Suz := h.2

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .Suz
  · subst i
    exact ⟨sporadicSuzWitness⟩
  · exact bridges i hn ⟨hr,he⟩
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz
