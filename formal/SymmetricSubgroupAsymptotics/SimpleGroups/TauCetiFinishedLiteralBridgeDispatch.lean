import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyThreeTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.CFSGMathieuTwentyFourTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoOneTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoThreeTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoFourTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.CFSGHigmanSimsTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.CFSGMcLaughlinTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.CFSGHeldTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CFSGCoTwoTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiCyclicAlternatingOldIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedAClassificationBranch
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedCOldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedBSymplecticOldC
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedDOldModel

/-! INTERNAL partial carrier dispatcher. Finished branches construct genuine
literal old-index equivalences. The actual native Monster is retained instead
of asserting an unproved identification with the historical Y555 model.
No classification theorem or unfinished recognition is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiFinishedLiteralBridgeDispatch
open TauCeti CFSG.Models.Chevalley

def Hit (G : Type) [Group G] : Prop :=
  (∃ i : CFSG.Index, i ≠ .sporadic .monster ∧ Nonempty (G ≃* i.Model)) ∨
    Nonempty (G ≃* TauCeti.CFSGIndex.Group (.sporadic .M))

theorem hit_transport {G H : Type} [Group G] [Group H] (e : G ≃* H) : Hit H → Hit G := by
  intro h
  rcases h with h | h
  · obtain ⟨i,hi,hf⟩ := h
    obtain ⟨f⟩ := hf
    exact Or.inl ⟨i,hi,⟨e.trans f⟩⟩
  · obtain ⟨f⟩ := h
    exact Or.inr ⟨e.trans f⟩

private theorem hit_of_old {G : Type} [Group G] (i : CFSG.Index)
    (hi : i ≠ .sporadic .monster) (e : G ≃* i.Model) : Hit G :=
  Or.inl ⟨i,hi,⟨e⟩⟩

private theorem hit_A (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) :
    Hit (ValidLieTypeIndex.Group (⟨.A r q,hv⟩ : ValidLieTypeIndex)) := by
  let pp := TauCetiUntwistedAOldModel.oldPrimePower q
  have hrange : 1 ≤ r ∧ (r = 1 → 4 ≤ pp.order) := by
    simpa only [LieTypeIndex.InStandardRange,pp,TauCetiUntwistedAOldModel.oldPrimePower,CFSG.PrimePower.order,
      TauCeti.PrimePower.card_def] using hv.1
  let i : CFSG.Index := .A r pp hrange.1 hrange.2
  apply hit_of_old i (by dsimp only [i]; intro he; cases he)
  change ValidLieTypeIndex.Group (⟨.A r q,hv⟩ : ValidLieTypeIndex) ≃*
    Matrix.ProjectiveSpecialLinearGroup (Fin (r+1)) pp.Field
  exact TauCetiUntwistedAClassificationBranch.canonicalEquiv r q hv

private theorem hit_C (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    Hit (ValidLieTypeIndex.Group (⟨.C r q,hv⟩ : ValidLieTypeIndex)) := by
  let pp := TauCetiUntwistedCOldModel.oldPrimePower q
  let i : CFSG.Index := .C r pp (TauCetiUntwistedCOldModel.old_rank r q hv)
    (TauCetiUntwistedCOldModel.old_small r q hv)
  apply hit_of_old i (by dsimp only [i]; intro he; cases he)
  change ValidLieTypeIndex.Group (⟨.C r q,hv⟩ : ValidLieTypeIndex) ≃*
    Projective (CartanMatrix.C r).transpose pp.Field
  exact TauCetiUntwistedCOldModel.equiv r q hv

private theorem hit_D (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid) :
    Hit (ValidLieTypeIndex.Group (⟨.D r q,hv⟩ : ValidLieTypeIndex)) := by
  let i : CFSG.Index := .D r (TauCetiUntwistedDOldModel.oldPrimePower q) hv.1
  apply hit_of_old i (by dsimp only [i]; intro he; cases he)
  change ValidLieTypeIndex.Group (⟨.D r q,hv⟩ : ValidLieTypeIndex) ≃*
    Projective (CartanMatrix.D r) (TauCetiUntwistedDOldModel.oldPrimePower q).Field
  exact TauCetiUntwistedDOldModel.equiv r q hv

private theorem hit_B_symplectic (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hb : r = 2 ∨ q.p = 2) :
    Hit (ValidLieTypeIndex.Group (⟨.B r q,hv⟩ : ValidLieTypeIndex)) := by
  let pp := TauCetiUntwistedCOldModel.oldPrimePower q
  let i : CFSG.Index := .C r pp (TauCetiUntwistedBSymplecticOldC.old_rank r q hv)
    (TauCetiUntwistedBSymplecticOldC.old_small r q hv)
  apply hit_of_old i (by dsimp only [i]; intro he; cases he)
  change ValidLieTypeIndex.Group (⟨.B r q,hv⟩ : ValidLieTypeIndex) ≃*
    Projective (CartanMatrix.C r).transpose pp.Field
  by_cases hr : r = 2
  · subst r
    exact TauCetiUntwistedBSymplecticOldC.rankTwoEquiv q hv
  · exact TauCetiUntwistedBSymplecticOldC.characteristicTwoEquiv r q hv
      (hb.resolve_left hr) (by have h := TauCetiUntwistedBSymplecticOldC.old_rank r q hv; omega)

private theorem hit_m23 : Hit (TauCeti.CFSGIndex.Group (.sporadic .M23)) := by
  apply hit_of_old (.sporadic .m23) (by intro he; cases he)
  change TauCeti.Sporadic.m23Presentation.Group ≃* CFSG.Index.Model (.sporadic .m23)
  exact CFSGMathieuTwentyThreeTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_m24 : Hit (TauCeti.CFSGIndex.Group (.sporadic .M24)) := by
  apply hit_of_old (.sporadic .m24) (by intro he; cases he)
  change TauCeti.Sporadic.m24Presentation.Group ≃* CFSG.Index.Model (.sporadic .m24)
  exact CFSGMathieuTwentyFourTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_j1 : Hit (TauCeti.CFSGIndex.Group (.sporadic .J1)) := by
  apply hit_of_old (.sporadic .j1) (by intro he; cases he)
  change TauCeti.Sporadic.j1Presentation.Group ≃* CFSG.Index.Model (.sporadic .j1)
  exact CFSGJankoOneTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_j3 : Hit (TauCeti.CFSGIndex.Group (.sporadic .J3)) := by
  apply hit_of_old (.sporadic .j3) (by intro he; cases he)
  change TauCeti.Sporadic.j3Presentation.Group ≃* CFSG.Index.Model (.sporadic .j3)
  exact CFSGJankoThreeTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_j4 : Hit (TauCeti.CFSGIndex.Group (.sporadic .J4)) := by
  apply hit_of_old (.sporadic .j4) (by intro he; cases he)
  change TauCeti.Sporadic.j4Presentation.Group ≃* CFSG.Index.Model (.sporadic .j4)
  exact CFSGJankoFourTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_hs : Hit (TauCeti.CFSGIndex.Group (.sporadic .HS)) := by
  apply hit_of_old (.sporadic .hs) (by intro he; cases he)
  change TauCeti.Sporadic.hsPresentation.Group ≃* CFSG.Index.Model (.sporadic .hs)
  exact CFSGHigmanSimsTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_mcl : Hit (TauCeti.CFSGIndex.Group (.sporadic .McL)) := by
  apply hit_of_old (.sporadic .mcl) (by intro he; cases he)
  change TauCeti.Sporadic.mclPresentation.Group ≃* CFSG.Index.Model (.sporadic .mcl)
  exact CFSGMcLaughlinTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_he : Hit (TauCeti.CFSGIndex.Group (.sporadic .He)) := by
  apply hit_of_old (.sporadic .he) (by intro he; cases he)
  change TauCeti.Sporadic.hePresentation.Group ≃* CFSG.Index.Model (.sporadic .he)
  exact CFSGHeldTauCetiPresentationEquiv.oldEquivTauCeti.symm

private theorem hit_co2 : Hit (TauCeti.CFSGIndex.Group (.sporadic .Co2)) := by
  apply hit_of_old (.sporadic .co2) (by intro he; cases he)
  change TauCeti.Sporadic.co2Presentation.Group ≃* CFSG.Index.Model (.sporadic .co2)
  exact CFSGCoTwoTauCetiPresentationEquiv.oldEquivTauCeti.symm

def RemainingLie : LieTypeIndex → Prop
  | .A _ _ | .C _ _ | .D _ _ => False
  | .B r q => r ≠ 2 ∧ q.p ≠ 2
  | _ => True

def Remaining : TauCeti.CFSGIndex → Prop
  | .cyclic _ _ | .alternating _ _ => False
  | .lie d => RemainingLie d.val
  | .sporadic .M23 | .sporadic .M24 | .sporadic .J1 | .sporadic .J3 | .sporadic .J4 | .sporadic .HS | .sporadic .McL | .sporadic .He | .sporadic .Co2 | .sporadic .M => False
  | .sporadic _ => True

/-- Honest source-level frontier: no unproved branch is silently closed. -/
theorem lie_dispatch (d : ValidLieTypeIndex) : Hit d.Group ∨ RemainingLie d.val := by
  rcases d with ⟨d,hv⟩
  cases d with
  | A r q => exact Or.inl (hit_A r q hv)
  | C r q => exact Or.inl (hit_C r q hv)
  | D r q => exact Or.inl (hit_D r q hv)
  | B r q =>
    by_cases hr : r = 2
    · exact Or.inl (hit_B_symplectic r q hv (Or.inl hr))
    · by_cases hp : q.p = 2
      · exact Or.inl (hit_B_symplectic r q hv (Or.inr hp))
      · exact Or.inr ⟨hr,hp⟩
  | _ => exact Or.inr trivial

theorem dispatch (i : TauCeti.CFSGIndex) : Hit i.Group ∨ Remaining i := by
  cases i with
  | cyclic p hp =>
    exact Or.inl (hit_of_old (.cyclic p hp) (by intro he; cases he)
      (TauCetiCyclicAlternatingOldIndex.cyclicEquiv p hp))
  | alternating n hn =>
    exact Or.inl (hit_of_old (.alternating n hn) (by intro he; cases he)
      (TauCetiCyclicAlternatingOldIndex.alternatingEquiv n hn))
  | lie d => exact lie_dispatch d
  | sporadic s =>
    cases s with
    | M23 => exact Or.inl hit_m23
    | M24 => exact Or.inl hit_m24
    | J1 => exact Or.inl hit_j1
    | J3 => exact Or.inl hit_j3
    | J4 => exact Or.inl hit_j4
    | HS => exact Or.inl hit_hs
    | McL => exact Or.inl hit_mcl
    | He => exact Or.inl hit_he
    | Co2 => exact Or.inl hit_co2
    | M => exact Or.inl (Or.inr ⟨MulEquiv.refl _⟩)
    | _ => exact Or.inr trivial

/-- Construction-only assembler. This is NOT installed in a published endpoint;
each remaining carrier bridge must be supplied by an actual checked theorem. -/
theorem of_remaining (h : ∀ i : TauCeti.CFSGIndex, Remaining i → Hit i.Group)
    (i : TauCeti.CFSGIndex) : Hit i.Group := by
  rcases dispatch i with hi | hr
  · exact hi
  · exact h i hr

end SymmetricSubgroupAsymptotics.TauCetiFinishedLiteralBridgeDispatch
