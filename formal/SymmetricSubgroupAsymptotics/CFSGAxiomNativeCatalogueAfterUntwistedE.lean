import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve
import SymmetricSubgroupAsymptotics.TauCetiUntwistedE6OldModel
import SymmetricSubgroupAsymptotics.TauCetiUntwistedESevenEightOldModels

/-! Internal carrier-only successor. Exactly the three untwisted E kinds
are removed from the previous M12 frontier, using actual all-characteristic
classified-carrier equivalences. No global classification/T1 assertion. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedE
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

inductive Kind where
  | e6 | e7 | e8

def lieType : Kind → TauCeti.PrimePower → LieTypeIndex
  | .e6, q => .E6 q
  | .e7, q => .E7 q
  | .e8, q => .E8 q

abbrev oldPrimePower := TauCetiUntwistedE6OldModel.oldPrimePower

def oldIndex : Kind → TauCeti.PrimePower → CFSG.Index
  | .e6, q => .E6 (oldPrimePower q)
  | .e7, q => .E7 (oldPrimePower q)
  | .e8, q => .E8 (oldPrimePower q)

theorem oldIndex_not_monster (k : Kind) (q : TauCeti.PrimePower) :
    oldIndex k q ≠ .sporadic .monster := by
  cases k <;> intro h <;> cases h

/-- The same valid index and actual field are retained in every branch. -/
def exceptionalEquiv (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : d.Group ≃* (oldIndex k q).Model := by
  cases k with
  | e6 => exact TauCetiUntwistedE6OldModel.equivOfEq d q hd
  | e7 => exact TauCetiUntwistedESevenEightOldModels.E7OfEq d q hd
  | e8 => exact TauCetiUntwistedESevenEightOldModels.E8OfEq d q hd

def exceptionalWitness (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ModelWitness d.Group :=
  ⟨.inl (.inl ⟨oldIndex k q, oldIndex_not_monster k q⟩), exceptionalEquiv k d q hd⟩

def IsUntwistedE (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (d : ValidLieTypeIndex) (k : Kind) (q : TauCeti.PrimePower),
    i = .lie d ∧ d.val = lieType k q

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve.Remaining i ∧
    ¬IsUntwistedE i

theorem remaining_not_untwistedE (i : TauCeti.CFSGIndex) (h : Remaining i) :
    ¬IsUntwistedE i := h.2

theorem remaining_not_kind (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ¬Remaining (.lie d) := by
  intro h
  exact h.2 ⟨d,k,q,rfl,hd⟩

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : IsUntwistedE i
  · obtain ⟨d,k,q,rfl,hd⟩ := he
    exact ⟨exceptionalWitness k d q hd⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedE
