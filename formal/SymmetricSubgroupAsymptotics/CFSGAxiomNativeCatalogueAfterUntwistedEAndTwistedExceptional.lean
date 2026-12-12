import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedE
import SymmetricSubgroupAsymptotics.TauCetiTwistedE6OldModel
import SymmetricSubgroupAsymptotics.TauCetiTrialityD4OldModel

/-! Internal carrier-only successor. Exactly the twisted-E6 and triality-D4 kinds
are removed from the previous untwisted-E frontier, using actual all-characteristic
classified-carrier equivalences. No global classification/T1 assertion. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

inductive Kind where
  | twistedE6 | trialityD4

def lieType : Kind → TauCeti.PrimePower → LieTypeIndex
  | .twistedE6, q => .twistedE6 q
  | .trialityD4, q => .trialityD4 q

abbrev oldPrimePower := TauCetiTwistedE6OldModel.oldPrimePower

def oldIndex : Kind → TauCeti.PrimePower → CFSG.Index
  | .twistedE6, q => .twistedE6 (oldPrimePower q)
  | .trialityD4, q => .trialityD4 (oldPrimePower q)

theorem oldIndex_not_monster (k : Kind) (q : TauCeti.PrimePower) :
    oldIndex k q ≠ .sporadic .monster := by
  cases k <;> intro h <;> cases h

/-- The same valid index and actual field are retained in every branch. -/
def exceptionalEquiv (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : d.Group ≃* (oldIndex k q).Model := by
  cases k with
  | twistedE6 => exact TauCetiTwistedE6OldModel.equivOfEq d q hd
  | trialityD4 => exact TauCetiTrialityD4OldModel.equivOfEq d q hd

def exceptionalWitness (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ModelWitness d.Group :=
  ⟨.inl (.inl ⟨oldIndex k q, oldIndex_not_monster k q⟩), exceptionalEquiv k d q hd⟩

def IsTwistedExceptional (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (d : ValidLieTypeIndex) (k : Kind) (q : TauCeti.PrimePower),
    i = .lie d ∧ d.val = lieType k q

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterUntwistedE.Remaining i ∧
    ¬IsTwistedExceptional i

theorem remaining_not_twistedExceptional (i : TauCeti.CFSGIndex) (h : Remaining i) :
    ¬IsTwistedExceptional i := h.2

theorem remaining_not_kind (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ¬Remaining (.lie d) := by
  intro h
  exact h.2 ⟨d,k,q,rfl,hd⟩

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterUntwistedE.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : IsTwistedExceptional i
  · obtain ⟨d,k,q,rfl,hd⟩ := he
    exact ⟨exceptionalWitness k d q hd⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional
