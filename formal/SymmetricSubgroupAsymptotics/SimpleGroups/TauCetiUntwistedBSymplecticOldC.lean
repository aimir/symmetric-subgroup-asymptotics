import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedBSymplecticBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedCOldModel
import SymmetricSubgroupAsymptotics.External.CFSG.Index

/-! Relabelling actual B2 and characteristic-two B into the historical C
entries of the deliberately non-disjoint old catalogue. This file only
composes the genuine native B-to-natural-symplectic comparison with the
closed original-C projective equivalence. It proves no old-B recognition
and uses no simplicity, order, classification, or capacity assumption.
The native B comparison prerequisite is retained explicitly as an import;
its pending kernel status must not be confused with this source draft. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedBSymplecticOldC
open TauCeti CFSG.Models.Chevalley

theorem old_rank (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) : 2 ≤ r :=
  ((LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1).1

theorem old_small (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) :
    r = 2 → (TauCetiUntwistedCOldModel.oldPrimePower q).order ≠ 2 := by
  intro hr hq
  have hbad :=
    ((LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1).2
  apply hbad
  refine ⟨hr, ?_⟩
  simpa only [TauCeti.PrimePower.card_def, CFSG.PrimePower.order,
    TauCetiUntwistedCOldModel.oldPrimePower] using hq

def rankTwoEquiv (q : TauCeti.PrimePower) (hv : (LieTypeIndex.B 2 q).Valid) :
    ValidLieTypeIndex.Group (⟨.B 2 q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective (CartanMatrix.C 2).transpose
        (TauCetiUntwistedCOldModel.oldPrimePower q).Field :=
  (TauCetiUntwistedBSymplecticBridge.rankTwoEquiv q hv).trans
    (CFSGSymplecticOriginalProjectiveEquivalence.projectiveEquivElementaryProjective
      (TauCetiUntwistedCOldModel.oldPrimePower q).Field 1).symm

def characteristicTwoEquiv (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hp : q.p = 2) (hr : 3 ≤ r) :
    ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective (CartanMatrix.C r).transpose
        (TauCetiUntwistedCOldModel.oldPrimePower q).Field := by
  cases r with
  | zero => omega
  | succ s =>
    exact (TauCetiUntwistedBSymplecticBridge.characteristicTwoEquiv (s + 1) q hv hp hr).trans
      (CFSGSymplecticOriginalProjectiveEquivalence.projectiveEquivElementaryProjective
        (TauCetiUntwistedCOldModel.oldPrimePower q).Field s).symm

private theorem exists_old_model_of_equiv (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid)
    (e : ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
      Projective (CartanMatrix.C r).transpose
        (TauCetiUntwistedCOldModel.oldPrimePower q).Field) :
    ∃ i : CFSG.Index, Nonempty
      (ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃* i.Model) := by
  refine ⟨.C r (TauCetiUntwistedCOldModel.oldPrimePower q)
    (old_rank r q hv) (old_small r q hv), ?_⟩
  change Nonempty (ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
    Projective (CartanMatrix.C r).transpose
      (TauCetiUntwistedCOldModel.oldPrimePower q).Field)
  exact ⟨e⟩

/-- The selector is literal index data; the equivalences in both branches
are constructed internally from the actual native comparison. -/
theorem exists_old_model (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hbranch : r = 2 ∨ q.p = 2) :
    ∃ i : CFSG.Index, Nonempty
      (ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃* i.Model) := by
  by_cases hr : r = 2
  · subst r
    exact exists_old_model_of_equiv 2 q hv (rankTwoEquiv q hv)
  · have hp : q.p = 2 := hbranch.resolve_left hr
    have hge : 3 ≤ r := by have h := old_rank r q hv; omega
    exact exists_old_model_of_equiv r q hv (characteristicTwoEquiv r q hv hp hge)

theorem exists_old_modelOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.B r q) (hbranch : r = 2 ∨ q.p = 2) :
    ∃ i : CFSG.Index, Nonempty (d.Group ≃* i.Model) := by
  rcases d with ⟨d, hv⟩
  change d = LieTypeIndex.B r q at hd
  subst d
  exact exists_old_model r q hv hbranch

end SymmetricSubgroupAsymptotics.TauCetiUntwistedBSymplecticOldC
