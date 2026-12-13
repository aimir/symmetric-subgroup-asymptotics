import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFourData
import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomTauCetiMonsterCarrierData
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiLiteralDispatchAfterFi23AndB
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFiniteSporadicCarrierEquivalences

/-! INTERNAL enlargement of the actual classifier target. The original
old-non-M/raw-M menu is unchanged and native G2/F4 are separate actual
carriers. No recognition or quantitative property is a classification field.
Only nonabelian simple groups are requested: all consumers of this internal
construction already have that property. This file does not assert the
remaining carrier maps or invoke an unbuilt classifier. -/

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGCatalogueWithNativeGTwoFFour
def nativeActualIndex : NativeIndex → TauCeti.CFSGIndex
  | .finite j => .sporadic (CFSGNativeFiniteSporadicData.actualName j)
  | .g2 q hv => .lie ⟨.G2 q,hv⟩
  | .f4 q hv => .lie ⟨.F4 q,hv⟩

def nativeWitness (j : NativeIndex) : ModelWitness (nativeActualIndex j).Group :=
  match j with
  | .finite j => ⟨.inr (.finite j), (NativeFiniteSporadicCarrierEquivalences.equiv j).symm⟩
  | .g2 q hv => ⟨.inr (.g2 q hv), MulEquiv.refl _⟩
  | .f4 q hv => ⟨.inr (.f4 q hv), MulEquiv.refl _⟩

def of_old_hit {G : Type} [Group G]
    (h : TauCetiFinishedLiteralBridgeDispatch.Hit G) : ModelWitness G :=
  Classical.choice (show Nonempty (ModelWitness G) from by
    rcases h with h | h
    · obtain ⟨i,hi,he⟩ := h
      obtain ⟨e⟩ := he
      exact ⟨⟨.inl (.inl ⟨i,hi⟩),e⟩⟩
    · obtain ⟨e⟩ := h
      exact ⟨⟨.inl (.inr ()),e.trans CFSGAxiomTauCetiMonsterCarrier.rawMulEquiv.symm⟩⟩)

def IsNative (i : TauCeti.CFSGIndex) : Prop := ∃ j, i = nativeActualIndex j

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  TauCetiLiteralDispatchAfterFi23AndB.Remaining i ∧ ¬IsNative i

/-- Native constructors retain the SAME source G and literal e. Neither is
replaced by a historical presentation or a name-based identification. -/
theorem dispatch {G : Type} [Group G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (i : TauCeti.CFSGIndex) (e : G ≃* i.Group) :
    Nonempty (ModelWitness G) ∨ Remaining i := by
  classical
  by_cases hi : IsNative i
  · obtain ⟨j,rfl⟩ := hi
    let W := nativeWitness j
    exact Or.inl ⟨⟨W.index,e.trans W.equiv⟩⟩
  · rcases TauCetiLiteralDispatchAfterFi23AndB.dispatch hn i e with h | h
    · exact Or.inl ⟨of_old_hit h⟩
    · exact Or.inr ⟨h,hi⟩

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ := fun he => h.2 ⟨.g2 q hv,he⟩

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ := fun he => h.2 ⟨.f4 q hv,he⟩

/-- Construction-only: the callback contains only the genuinely unfinished
carrier maps, not generation, class-count, index or quantitative assertions. -/
theorem of_remaining
    (h : ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
      ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group))
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (i : TauCeti.CFSGIndex) (e : G ≃* i.Group) :
    Nonempty (ModelWitness G) := by
  rcases dispatch hn i e with hw | hr
  · exact hw
  · letI : Finite i.Group := Finite.of_equiv G e.toEquiv
    letI : IsSimpleGroup i.Group := e.symm.isSimpleGroup
    have hc : ¬IsMulCommutative i.Group :=
      fun hh => hn ((CFSGReduction.isMulCommutative_congr e).mpr hh)
    obtain ⟨W⟩ := h i hc hr
    exact ⟨⟨W.index,e.trans W.equiv⟩⟩

end SymmetricSubgroupAsymptotics.CFSGCatalogueWithNativeGTwoFFour
