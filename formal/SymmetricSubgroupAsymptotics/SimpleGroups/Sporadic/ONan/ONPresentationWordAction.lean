module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierActualBasis
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationOriginalWords
public import CFSG.Certificates.Kernel.Spor.TabWords
import Mathlib.Tactic.NormNum
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationWordAction
open CFSG.Sporadic.ON
open CFSG.KS.ON CFSG.KS.TW CFSG.KS.Words
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON
open SymmetricSubgroupAsymptotics.ONSchreierMatrixAction

@[expose] noncomputable def seed (z : Int) : J :=
  if 0 < z then (if z.toNat = 1 then ga else gb)
  else (if (-z).toNat = 1 then ga⁻¹ else gb⁻¹)

@[expose] noncomputable def eval (w : List Int) : J :=
  w.foldr (fun z g => seed z * g) 1

@[expose] noncomputable def images : Array J :=
  (CFSG.Sporadic.Bridge.ONGPL.Native.imgWords ()).map eval

theorem images_binding : images =
    (Array.ofFn (n := 7) fun k => decW (IMW.WC k.val) (IMW.WL k.val)).map eval := by
  unfold images
  rw [ONPresentationOriginalWords.img_words]

theorem inverse_action {g : J} {F I : Nat → Nat}
    (hF : ∀ i < 245520, F i < 245520)
    (hI : ∀ i < 245520, I (F i) = i)
    (ha : ∀ i < 245520, g • Pq i = Pq (F i))
    (i : Nat) (hi : i < 245520) : g⁻¹ • Pq i = Pq (I i) := by
  let j : Fin 245520 := rho g⁻¹ ⟨i, hi⟩
  have hj : Pq j.val = g⁻¹ • Pq i := rho_apply g⁻¹ ⟨i, hi⟩
  have hf : F j.val = i := by
    apply Pq_injective (hF j.val j.isLt) hi
    rw [← ha j.val j.isLt, hj]
    exact smul_inv_smul g (Pq i)
  have he := hI j.val j.isLt
  rw [hf] at he
  rw [he]
  exact hj.symm

theorem seed_action {z : Int} (hz : z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2)
    {i : Nat} (hi : i < 245520) :
    GZ TT UU z i < 245520 ∧ seed z • Pq i = Pq (GZ TT UU z i) := by
  have hga : ∀ i < 245520, ga • Pq i = Pq (TT 0 i) :=
    fun i hi => ga_smul_Pq hi
  have hgb : ∀ i < 245520, gb • Pq i = Pq (TT 1 i) :=
    fun i hi => gb_smul_Pq hi
  rcases hz with rfl | rfl | rfl | rfl
  · simpa [GZ, seed] using
      (show TT 0 i < 245520 ∧ ga • Pq i = Pq (TT 0 i) from
        ⟨(perm_facts' i hi 0 (by decide)).1, hga i hi⟩)
  · simpa [GZ, seed] using
      (show UU 0 i < 245520 ∧ ga⁻¹ • Pq i = Pq (UU 0 i) from
        ⟨(perm_facts' i hi 0 (by decide)).2.1,
          inverse_action (fun i hi => (perm_facts' i hi 0 (by decide)).1)
            (fun i hi => (perm_facts' i hi 0 (by decide)).2.2) hga i hi⟩)
  · simpa [GZ, seed] using
      (show TT 1 i < 245520 ∧ gb • Pq i = Pq (TT 1 i) from
        ⟨(perm_facts' i hi 1 (by decide)).1, hgb i hi⟩)
  · simpa [GZ, seed] using
      (show UU 1 i < 245520 ∧ gb⁻¹ • Pq i = Pq (UU 1 i) from
        ⟨(perm_facts' i hi 1 (by decide)).2.1,
          inverse_action (fun i hi => (perm_facts' i hi 1 (by decide)).1)
            (fun i hi => (perm_facts' i hi 1 (by decide)).2.2) hgb i hi⟩)

theorem eval_action (w : List Int)
    (hw : ∀ z ∈ w, z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2) :
    ∀ i < 245520, w.foldr (GZ TT UU) i < 245520 ∧
      eval w • Pq i = Pq (w.foldr (GZ TT UU) i) := by
  induction w with
  | nil => intro i hi; exact ⟨hi, by simp [eval]⟩
  | cons z w ih =>
    intro i hi
    obtain ⟨ht, he⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem z hx)) i hi
    obtain ⟨hs, ha⟩ := seed_action (hw z (List.mem_cons_self)) ht
    refine ⟨hs, ?_⟩
    change (seed z * eval w) • Pq i = _
    rw [mul_smul, he]
    exact ha

theorem trace_action {W L : Nat}
    (hw : ∀ z ∈ decW W L, z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2)
    {i : Nat} (hi : i < 245520) :
    trace TT UU W L i < 245520 ∧
      eval (decW W L) • Pq i = Pq (trace TT UU W L i) := by
  rw [trace_eq]
  exact eval_action _ hw i hi

theorem eval_eq_one_of_basis_trace {W L : Nat}
    (hw : ∀ z ∈ decW W L, z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2)
    (hc : ∀ t : Fin 154,
      trace TT UU W L (ONSchreierActualBasis.b t).val = (ONSchreierActualBasis.b t).val) :
    eval (decW W L) = 1 := by
  apply ONSchreierBasisPresentation.eq_one_of_fixed_rows
    ONSchreierActualBasis.U ONSchreierActualBasis.X ONSchreierActualBasis.inverse_basis
  intro t
  rw [ONSchreierActualBasis.row_binding]
  exact (trace_action hw (ONSchreierActualBasis.b t).isLt).2.trans (congrArg Pq (hc t))

end SymmetricSubgroupAsymptotics.ONPresentationWordAction
end
