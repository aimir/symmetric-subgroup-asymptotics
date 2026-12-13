module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationValidity
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONRelation0BasisTemplate
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationCodeChecks
open CFSG.Sporadic.ON CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.ONGPL.Native
open CFSG.KS.ON CFSG.KS.TW CFSG.KS.Words
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON
open ONPresentationWordAction ONPresentationWordAlgebra ONPresentationValidity
open ONSchreierMatrixAction ONSchreierBasisPresentation ONRelation0BasisTemplate

@[expose] noncomputable def codeProgram (k : Nat) : List Int :=
  if k < 7 then decW (IMW.WC k) (IMW.WL k) else []

theorem codeProgram_eq (k : Nat) : codeProgram k = program k := by
  unfold codeProgram program
  rw [ONPresentationOriginalWords.img_words]
  by_cases hk : k < 7
  · rw [ite_eq_left hk, getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
  · rw [ite_eq_right hk, getElem!_neg _ k (by simpa using hk)]
    rfl

@[expose] noncomputable def codeSubstitute (r : List (Nat × Bool)) : List Int :=
  r.flatMap fun l => if l.2 then codeProgram l.1 else inverseWord (codeProgram l.1)

theorem codeSubstitute_eq (r : List (Nat × Bool)) : codeSubstitute r = substitute r := by
  unfold codeSubstitute substitute
  apply congrArg (fun f => r.flatMap f)
  funext l
  simp only [codeProgram_eq]

theorem code_valid (r : List (Nat × Bool)) : Valid (codeSubstitute r) := by
  rw [codeSubstitute_eq]
  exact valid_substitute programs_valid r

@[expose] def relator (r : Nat) : List (Nat × Bool) := (rels ())[r]!
@[expose] noncomputable def relationCheck (r t : Nat) : Bool :=
  Nat.beq ((codeSubstitute (relator r)).foldr (GZ TT UU) (point t)) (point t)

theorem relation_of_all (r : Nat) (hc : ∀ t < 154, relationCheck r t = true) :
    wordProd image (relator r) = 1 := by
  rw [← eval_substitute programs_valid, ← codeSubstitute_eq]
  apply eq_one_of_fixed_rows ONSchreierActualBasis.U ONSchreierActualBasis.X
    ONSchreierActualBasis.inverse_basis
  intro t
  rw [ONSchreierActualBasis.row_binding, ← point_eq_b]
  have ht : point t.val < 245520 := by
    rw [point_eq_b]; exact (ONSchreierActualBasis.b t).isLt
  rw [(eval_action _ (code_valid _) _ ht).2]
  exact congrArg Pq (Nat.eq_of_beq_eq_true (hc t.val t.isLt))

@[expose] noncomputable def recoveryWord (k : Nat) : List Int :=
  codeSubstitute ((decW (SRW.WC k) (SRW.WL k)).map signedPair)

theorem recoveryWord_eq (k : Fin 2) : recoveryWord k.val =
    substituteSigned ((surjWords ())[k.val]!) := by
  unfold recoveryWord substituteSigned
  rw [ONPresentationOriginalWords.surj_words,
    getElem!_pos _ k.val (by simpa using k.isLt), Array.getElem_ofFn, codeSubstitute_eq]

@[expose] noncomputable def recoveryTarget (k t : Nat) : Nat :=
  if k = 0 then TT 0 (point t) else TT 1 (point t)

theorem recovery_of_all (k : Fin 2)
    (hc : ∀ t < 154, (recoveryWord k.val).foldr (GZ TT UU) (point t) = recoveryTarget k.val t) :
    eval (recoveryWord k.val) = (if k.val = 0 then ga else gb) := by
  apply eval_eq_of_basis_points _ (code_valid _) _
  intro t
  rw [← point_eq_b]
  have h := hc t.val t.isLt
  by_cases hk : k.val = 0
  · have hr := rho_tab (g := ga) (T := CFSG.KS.ON.tab ONV.A)
      (fun i hi => ⟨(mv_facts hi).1, ga_smul_Pq hi⟩) (ONSchreierActualBasis.b t)
    rw [ite_eq_left hk, hr, ← point_eq_b]
    change (recoveryWord k.val).foldr (GZ TT UU) (point t.val) = TT 0 (point t.val)
    simpa only [recoveryTarget, ite_eq_left hk] using h
  · have hr := rho_tab (g := gb) (T := CFSG.KS.ON.tab ONV.B)
      (fun i hi => ⟨(mv_facts hi).2.1, gb_smul_Pq hi⟩) (ONSchreierActualBasis.b t)
    rw [ite_eq_right hk, hr, ← point_eq_b]
    change (recoveryWord k.val).foldr (GZ TT UU) (point t.val) = TT 1 (point t.val)
    simpa only [recoveryTarget, ite_eq_right hk] using h

-- Shared compositional certificate for arbitrarily long words. A chunk is
-- executed before the remaining prefix because the action is foldr.
inductive Runs : List Int → Nat → Nat → Prop
  | nil (x : Nat) : Runs [] x x
  | next (part rest : List Int) (x mid y : Nat)
      (first : part.foldr (GZ TT UU) x = mid)
      (tail : Runs rest mid y) : Runs (rest ++ part) x y

theorem Runs.sound {w : List Int} {x y : Nat} (h : Runs w x y) :
    w.foldr (GZ TT UU) x = y := by
  induction h with
  | nil x => rfl
  | next part rest x mid y first tail ih =>
    rw [List.foldr_append, first]
    exact ih

theorem eval_of_runs (w : List Int) (hw : Valid w) (g : J)
    (Y : Fin 154 → Nat)
    (hc : ∀ t, Runs w (point t.val) (Y t))
    (hy : ∀ t, Y t = (rho g (ONSchreierActualBasis.b t)).val) : eval w = g := by
  apply eval_eq_of_basis_points w hw g
  intro t
  rw [← point_eq_b]
  exact (hc t).sound.trans (hy t)

end SymmetricSubgroupAsymptotics.ONPresentationCodeChecks
end
