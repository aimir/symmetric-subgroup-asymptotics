module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationInverseData
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationValidity
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONRelation0BasisTemplate
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationNestedRecovery
open CFSG.Sporadic.ON CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.ONGPL.Native
open CFSG.KS.ON CFSG.KS.TW CFSG.KS.Words
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON
open ONPresentationWordAlgebra ONPresentationWordAction ONPresentationValidity
open ONSchreierMatrixAction ONSchreierBasisPresentation ONRelation0BasisTemplate

theorem inverse_codes : ∀ k : Fin 7,
    decW (ONPresentationInverseCodes.WC k.val) (ONPresentationInverseCodes.WL k.val) =
      inverseWord (decW (IMW.WC k.val) (IMW.WL k.val)) := by decide +kernel

@[expose] noncomputable def imagePoint (l : Nat × Bool) (x : Nat) : Nat :=
  if l.2 then trace TT UU (IMW.WC l.1) (IMW.WL l.1) x else
    trace TT UU (ONPresentationInverseCodes.WC l.1) (ONPresentationInverseCodes.WL l.1) x

theorem imagePoint_action (l : Nat × Bool) (hl : l.1 < 7) (x : Nat) (hx : x < 245520) :
    imagePoint l x < 245520 ∧
      (if l.2 then image l.1 else (image l.1)⁻¹) • Pq x = Pq (imagePoint l x) := by
  have hv := codes_valid ⟨l.1, hl⟩
  have he : eval (decW (IMW.WC l.1) (IMW.WL l.1)) = image l.1 := by
    change eval _ = eval (program l.1)
    unfold program
    rw [ONPresentationOriginalWords.img_words,
      getElem!_pos _ l.1 (by simpa using hl), Array.getElem_ofFn]
  rcases l with ⟨k, sign⟩
  cases sign
  · have hv' : Valid (decW (ONPresentationInverseCodes.WC k) (ONPresentationInverseCodes.WL k)) := by
      rw [inverse_codes ⟨k, hl⟩]
      exact valid_inverse hv
    have h := trace_action hv' hx
    have hi := inverse_codes ⟨k, hl⟩
    rw [hi, eval_inverse _ hv, he] at h
    exact h
  · have h := trace_action hv hx
    rw [he] at h
    exact h

theorem imageWord_action (w : List (Nat × Bool)) (hw : ∀ l ∈ w, l.1 < 7) :
    ∀ x < 245520, w.foldr imagePoint x < 245520 ∧
      wordProd image w • Pq x = Pq (w.foldr imagePoint x) := by
  revert hw
  induction w with
  | nil => intro hw x hx; exact ⟨hx, by simp [wordProd]⟩
  | cons l w ih =>
    intro hw x hx
    obtain ⟨ht, he⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem l hz)) x hx
    obtain ⟨hs, ha⟩ := imagePoint_action l (hw l List.mem_cons_self) _ ht
    refine ⟨hs, ?_⟩
    change ((if l.2 then image l.1 else (image l.1)⁻¹) * wordProd image w) • Pq x = _
    rw [mul_smul, he]
    exact ha

@[expose] noncomputable def recoveryPairs (k : Nat) : List (Nat × Bool) :=
  (decW (SRW.WC k) (SRW.WL k)).map signedPair
@[expose] noncomputable def recoveryPoint (k t : Nat) : Nat :=
  (recoveryPairs k).foldr imagePoint (point t)
@[expose] noncomputable def recoveryTarget (k t : Nat) : Nat :=
  if k = 0 then TT 0 (point t) else TT 1 (point t)
@[expose] noncomputable def recoveryCheck (k t : Nat) : Bool :=
  Nat.beq (recoveryPoint k t) (recoveryTarget k t)

theorem recovery_pairs_eq (k : Fin 2) : recoveryPairs k.val =
    ((surjWords ())[k.val]!).map signedPair := by
  unfold recoveryPairs
  rw [ONPresentationOriginalWords.surj_words,
    getElem!_pos _ k.val (by simpa using k.isLt), Array.getElem_ofFn]

theorem recovery_of_all (k : Fin 2) (hc : ∀ t < 154, recoveryCheck k.val t = true) :
    wordProd image (((surjWords ())[k.val]!).map signedPair) =
      (if k.val = 0 then ga else gb) := by
  rw [← recovery_pairs_eq]
  apply eq_of_agree_rows ONSchreierActualBasis.U ONSchreierActualBasis.X
    ONSchreierActualBasis.inverse_basis
  intro t
  rw [ONSchreierActualBasis.row_binding, ← point_eq_b]
  have ht : point t.val < 245520 := by rw [point_eq_b]; exact (ONSchreierActualBasis.b t).isLt
  have h := (imageWord_action (recoveryPairs k.val) (recovery_codes_bounded k) _ ht).2
  rw [h]
  have hp := Nat.eq_of_beq_eq_true (hc t.val t.isLt)
  change (recoveryPairs k.val).foldr imagePoint (point t.val) = recoveryTarget k.val t.val at hp
  rw [hp]
  by_cases hk : k.val = 0
  · rw [if_pos hk]
    have ha : ga • Pq (point t.val) = Pq (TT 0 (point t.val)) := ga_smul_Pq ht
    simpa only [recoveryTarget, if_pos hk] using ha.symm
  · rw [if_neg hk]
    have hb : gb • Pq (point t.val) = Pq (TT 1 (point t.val)) := gb_smul_Pq ht
    simpa only [recoveryTarget, if_neg hk] using hb.symm
end SymmetricSubgroupAsymptotics.ONPresentationNestedRecovery
end
