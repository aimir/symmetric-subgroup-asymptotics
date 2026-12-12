import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz
import SymmetricSubgroupAsymptotics.Co1ActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.ONanActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.HNActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.LyActualClassifiedOldEquivalence

/-! SOURCE ONLY, UNCHECKED. Exact four-family dispatcher following sporadic
Suz. Other predecessor carrier predicates, native G2/F4 witnesses and payload
callbacks are reused unchanged. No global classifier or T1 closure claimed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)
inductive Kind where
  | co1 | onan | hn | ly

def actualName : Kind → TauCeti.SporadicName
  | .co1 => .Co1
  | .onan => .ONan
  | .hn => .HN
  | .ly => .Ly

def co1Witness : ModelWitness TauCeti.SporadicName.Co1.Group := by
  let j : CFSG.Index := .sporadic .co1
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.Co1.Group ≃* CFSG.Models.MatrixGroups.Co1.Model
  exact Co1ActualClassifiedOldEquivalence.actualEquivOld

def onanWitness : ModelWitness TauCeti.SporadicName.ONan.Group := by
  let j : CFSG.Index := .sporadic .onan
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.ONan.Group ≃* CFSG.Models.MatrixGroups.ON.Model
  exact ONanActualClassifiedOldEquivalence.actualEquivOld

def hnWitness : ModelWitness TauCeti.SporadicName.HN.Group := by
  let j : CFSG.Index := .sporadic .hn
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.HN.Group ≃* CFSG.Models.MatrixGroups.HN.Model
  exact HNActualClassifiedOldEquivalence.actualEquivOld

def lyWitness : ModelWitness TauCeti.SporadicName.Ly.Group := by
  let j : CFSG.Index := .sporadic .ly
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.Ly.Group ≃* CFSG.Models.MatrixGroups.Ly.Model
  exact LyActualClassifiedOldEquivalence.actualEquivOld

def witness : (k : Kind) → ModelWitness (actualName k).Group
  | .co1 => co1Witness
  | .onan => onanWitness
  | .hn => hnWitness
  | .ly => lyWitness

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz.Remaining i ∧
    ∀ k : Kind, i ≠ .sporadic (actualName k)

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : ∃ k : Kind, i = .sporadic (actualName k)
  · obtain ⟨k,rfl⟩ := he
    exact ⟨witness k⟩
  · exact bridges i hn ⟨hr,fun k hk => he ⟨k,hk⟩⟩
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics
