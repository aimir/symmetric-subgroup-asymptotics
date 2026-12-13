import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiFinishedLiteralBridgeDispatch
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.CFSGFischerTwentyThreeTauCetiOldYEquiv
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiLiteralDispatchAfterFi23
open TauCeti TauCetiFinishedLiteralBridgeDispatch

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  TauCetiFinishedLiteralBridgeDispatch.Remaining i ∧ i≠.sporadic .Fi23

/-- Refinement using only properties of the given actual simple group.
There is no historical-model simplicity or unfinished branch callback. -/
theorem dispatch {G : Type} [Group G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (i : TauCeti.CFSGIndex) (e : G≃*i.Group) :
    Hit G ∨ Remaining i := by
  by_cases hi : i=.sporadic .Fi23
  · subst i
    change G≃*TauCeti.Sporadic.fi23Presentation.Group at e
    letI : IsSimpleGroup TauCeti.Sporadic.fi23Presentation.Group := e.symm.isSimpleGroup
    have hp : ¬IsMulCommutative TauCeti.Sporadic.fi23Presentation.Group := by
      intro hc
      apply hn
      apply IsMulCommutative.of_comm
      intro x y
      apply e.injective
      simpa only [map_mul] using hc.is_comm.comm (e x) (e y)
    exact Or.inl (Or.inl ⟨CFSG.Index.sporadic .fi23,(by intro he; cases he),
      ⟨e.trans (CFSGFischerTwentyThreeTauCetiOldYEquiv.actualEquivOld hp)⟩⟩)
  · rcases TauCetiFinishedLiteralBridgeDispatch.dispatch i with h|h
    · exact Or.inl (hit_transport e h)
    · exact Or.inr ⟨h,hi⟩
end SymmetricSubgroupAsymptotics.TauCetiLiteralDispatchAfterFi23
