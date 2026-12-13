import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiLiteralDispatchAfterFi23
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedBOddOldModel

/-! Internal carrier refinement. All B constructors are routed to genuine old
models; the given actual group and its equivalence are retained throughout. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiLiteralDispatchAfterFi23AndB
open TauCeti TauCetiFinishedLiteralBridgeDispatch

def IsB (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.B r q).Valid),
    i = .lie ⟨.B r q, hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  TauCetiLiteralDispatchAfterFi23.Remaining i ∧ ¬IsB i

/-- Every surviving B index has rank at least three; rank two was already
routed to C by the predecessor. The odd-field bridge itself has no simplicity
or recognition premise. -/
theorem hit_B (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) :
    Hit (ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex)) := by
  rcases TauCetiFinishedLiteralBridgeDispatch.lie_dispatch ⟨.B r q, hv⟩ with h | h
  · exact h
  · have hrem : r ≠ 2 ∧ q.p ≠ 2 := h
    have hrange : 2 ≤ r := hv.1.1
    have hr : 3 ≤ r := by omega
    let pp := TauCetiUntwistedAOldModel.oldPrimePower q
    let j : CFSG.Index := .B r pp hr
    refine Or.inl ⟨j, ?_, ?_⟩
    · dsimp only [j]
      intro he
      cases he
    · change Nonempty (ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
        CFSG.Models.Chevalley.Projective (CartanMatrix.B r).transpose pp.Field)
      exact ⟨TauCetiUntwistedBOddOldModel.toOriginalProjective r q hv hrem.2 hr⟩

/-- No B constructor or Fi23 carrier remains. There is no new classifier or
unfinished-carrier callback in this refinement. -/
theorem dispatch {G : Type} [Group G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (i : TauCeti.CFSGIndex) (e : G ≃* i.Group) :
    Hit G ∨ Remaining i := by
  classical
  by_cases hb : IsB i
  · rcases hb with ⟨r, q, hv, rfl⟩
    exact Or.inl (hit_transport e (hit_B r q hv))
  · rcases TauCetiLiteralDispatchAfterFi23.dispatch hn i e with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hb⟩

theorem remaining_not_B (i : TauCeti.CFSGIndex) (h : Remaining i)
    (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.B r q).Valid) :
    i ≠ .lie ⟨.B r q, hv⟩ := by
  intro he
  exact h.2 ⟨r, q, hv, he⟩

end SymmetricSubgroupAsymptotics.TauCetiLiteralDispatchAfterFi23AndB
