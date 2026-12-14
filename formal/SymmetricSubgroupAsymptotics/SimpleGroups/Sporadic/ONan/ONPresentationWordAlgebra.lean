module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationWordAction
import Mathlib.Tactic.NormNum
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationWordAlgebra
open CFSG.Sporadic.ON CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.ONGPL.Native
open SymmetricSubgroupAsymptotics.ONPresentationWordAction
open SymmetricSubgroupAsymptotics.ONSchreierBasisPresentation

@[expose] def Valid (w : List Int) : Prop :=
  ∀ z ∈ w, z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2

@[expose] def inverseWord (w : List Int) : List Int :=
  w.reverse.map (fun z => -z)

theorem eval_append (u v : List Int) : eval (u ++ v) = eval u * eval v := by
  induction u with
  | nil => simp [eval]
  | cons z u ih =>
    simpa only [eval, List.foldr_cons, List.cons_append, mul_assoc] using
      congrArg (fun g => seed z * g) ih

theorem seed_neg {z : Int} (hz : z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2) :
    seed (-z) = (seed z)⁻¹ := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp [seed]

theorem valid_append {u v : List Int} (hu : Valid u) (hv : Valid v) : Valid (u ++ v) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hu z h
  · exact hv z h

theorem valid_inverse {w : List Int} (hw : Valid w) : Valid (inverseWord w) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  have hx' := hw x (List.mem_reverse.mp hx)
  rcases hx' with rfl | rfl | rfl | rfl <;> norm_num

theorem eval_inverse (w : List Int) (hw : Valid w) : eval (inverseWord w) = (eval w)⁻¹ := by
  revert hw
  induction w with
  | nil => intro hw; simp [inverseWord, eval]
  | cons z w ih =>
    intro hw
    have hz := hw z (List.mem_cons_self)
    have ht : Valid w := fun x hx => hw x (List.mem_cons_of_mem z hx)
    have hi := ih ht
    have hs : inverseWord (z :: w) = inverseWord w ++ [-z] := by
      simp [inverseWord]
    rw [hs, eval_append, hi]
    change (eval w)⁻¹ * (seed (-z) * 1) = (seed z * eval w)⁻¹
    rw [seed_neg hz, mul_one, mul_inv_rev]

@[expose] noncomputable def program (k : Nat) : List Int := (imgWords ())[k]!
@[expose] noncomputable def image (k : Nat) : J := eval (program k)

theorem programs_valid_of_codes
    (hc : ∀ k < 7, Valid (CFSG.KS.Words.decW
      (CertificateChecks.KernelSpor.IMW.WC k) (CertificateChecks.KernelSpor.IMW.WL k))) :
    ∀ k, Valid (program k) := by
  intro k
  unfold program
  rw [ONPresentationOriginalWords.img_words]
  by_cases hk : k < 7
  · rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
    exact hc k hk
  · rw [getElem!_neg _ k (by simpa using hk)]
    change Valid []
    simp [Valid]

@[expose] noncomputable def substitute (r : List (Nat × Bool)) : List Int :=
  r.flatMap fun l => if l.2 then program l.1 else inverseWord (program l.1)

theorem valid_substitute (hprog : ∀ k, Valid (program k)) (r : List (Nat × Bool)) :
    Valid (substitute r) := by
  induction r with
  | nil => simp [substitute, Valid]
  | cons l r ih =>
    rcases l with ⟨k, sign⟩
    cases sign
    · exact valid_append (valid_inverse (hprog k)) ih
    · exact valid_append (hprog k) ih

-- A single substitution theorem handles every relator, including inverses.
theorem eval_substitute (hprog : ∀ k, Valid (program k)) (r : List (Nat × Bool)) :
    eval (substitute r) = wordProd image r := by
  induction r with
  | nil => simp [substitute, eval, wordProd]
  | cons l r ih =>
    rcases l with ⟨k, sign⟩
    cases sign
    · simp only [substitute, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte]
      rw [eval_append, eval_inverse _ (hprog k)]
      change (eval (program k))⁻¹ * eval (substitute r) =
        (eval (program k))⁻¹ * wordProd image r
      rw [ih]
    · simp only [substitute, List.flatMap_cons, ↓reduceIte]
      rw [eval_append]
      change eval (program k) * eval (substitute r) =
        eval (program k) * wordProd image r
      rw [ih]

theorem fixed_relators_exact : fixedPresentation.relatorLetters = rels () := by
  change TauCeti.Sporadic.onanPresentation.relatorLetters = rels ()
  rw [TauCeti.Sporadic.onanPresentation_relatorLetters]
  rfl

theorem fixed_relators_of_flattened (hprog : ∀ k, Valid (program k))
    (hc : ∀ r ∈ rels (), eval (substitute r) = 1) :
    ∀ r ∈ fixedPresentation.relatorLetters, wordProd image r = 1 := by
  intro r hr
  rw [fixed_relators_exact] at hr
  rw [← eval_substitute hprog]
  exact hc r hr

-- A common 154-point template; rho is the checked actual same-J action.
theorem eval_eq_of_basis_points (w : List Int) (hw : Valid w) (g : J)
    (hc : ∀ t : Fin 154,
      w.foldr (CFSG.KS.TW.GZ CertificateChecks.KernelSpor.ON.TT CertificateChecks.KernelSpor.ON.UU)
        (ONSchreierActualBasis.b t).val =
          (ONSchreierMatrixAction.rho g (ONSchreierActualBasis.b t)).val) : eval w = g := by
  apply eq_of_agree_rows ONSchreierActualBasis.U ONSchreierActualBasis.X
    ONSchreierActualBasis.inverse_basis
  intro t
  rw [ONSchreierActualBasis.row_binding]
  rw [(eval_action w hw _ (ONSchreierActualBasis.b t).isLt).2, hc t]
  exact ONSchreierMatrixAction.rho_apply g (ONSchreierActualBasis.b t)

theorem fixed_relators_of_basis_points (hprog : ∀ k, Valid (program k))
    (hc : ∀ r ∈ rels (), ∀ t : Fin 154,
      (substitute r).foldr
        (CFSG.KS.TW.GZ CertificateChecks.KernelSpor.ON.TT CertificateChecks.KernelSpor.ON.UU)
        (ONSchreierActualBasis.b t).val = (ONSchreierActualBasis.b t).val) :
    ∀ r ∈ fixedPresentation.relatorLetters, wordProd image r = 1 := by
  apply fixed_relators_of_flattened hprog
  intro r hr
  apply eval_eq_of_basis_points (substitute r) (valid_substitute hprog r) 1
  intro t
  simpa only [map_one, Equiv.Perm.one_apply] using hc r hr t

@[expose] def signedPair (z : Int) : Nat × Bool :=
  if 0 < z then (z.toNat - 1, true) else ((-z).toNat - 1, false)

@[expose] noncomputable def substituteSigned (w : List Int) : List Int :=
  substitute (w.map signedPair)

theorem eval_substituteSigned (hprog : ∀ k, Valid (program k)) (w : List Int) :
    eval (substituteSigned w) = wordProd image (w.map signedPair) :=
  eval_substitute hprog (w.map signedPair)

theorem recovery_of_flattened (hprog : ∀ k, Valid (program k))
    (ha : eval (substituteSigned ((surjWords ())[0]!)) = ga)
    (hb : eval (substituteSigned ((surjWords ())[1]!)) = gb) :
    wordProd image (((surjWords ())[0]!).map signedPair) = ga ∧
      wordProd image (((surjWords ())[1]!).map signedPair) = gb := by
  constructor
  · rw [← eval_substituteSigned hprog]; exact ha
  · rw [← eval_substituteSigned hprog]; exact hb

theorem surjective_of_flattened (hprog : ∀ k, Valid (program k))
    (hc : ∀ r ∈ rels (), eval (substitute r) = 1)
    (hwa : ∀ l ∈ (((surjWords ())[0]!).map signedPair), l.1 < fixedPresentation.generatorCount)
    (hwb : ∀ l ∈ (((surjWords ())[1]!).map signedPair), l.1 < fixedPresentation.generatorCount)
    (ha : eval (substituteSigned ((surjWords ())[0]!)) = ga)
    (hb : eval (substituteSigned ((surjWords ())[1]!)) = gb) :
    Function.Surjective (toJ image (fixed_relators_of_flattened hprog hc)) := by
  have hrec := recovery_of_flattened hprog ha hb
  exact surjective_of_recovery image (fixed_relators_of_flattened hprog hc)
    (((surjWords ())[0]!).map signedPair) (((surjWords ())[1]!).map signedPair)
    hwa hwb hrec.1 hrec.2

end SymmetricSubgroupAsymptotics.ONPresentationWordAlgebra
end
