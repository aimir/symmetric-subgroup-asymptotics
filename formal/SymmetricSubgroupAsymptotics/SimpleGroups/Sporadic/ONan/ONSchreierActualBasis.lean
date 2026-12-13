module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierBasisPresentation
import Mathlib.Tactic.NormNum
public section
set_option autoImplicit false
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONSchreierActualBasis
open Matrix CFSG.F3.Native CFSG.Sporadic.Fi23.Native
open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native CFSG.ONSchreier.Native
open CFSG.KS.ON
open SymmetricSubgroupAsymptotics.ONSchreierMatrixAction
open SymmetricSubgroupAsymptotics.ONSchreierBasisPresentation
noncomputable abbrev O := vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)
abbrev span := CFSG.ONSchreier.Data.spanIdx
noncomputable abbrev R := rowsOf 154 CFSG.ONSchreier.Data.spanInvPayload
noncomputable def U : FMatrix := toMat 154 (toVM (spanRows O span))
noncomputable def X : FMatrix := toMat 154 (transpose 154 R)

theorem basis_parts : span.size = 154 ∧ (∀ t < span.size, span[t]! < 245520) ∧
    mulW 154 ((transpose 154 R).map ofV) (spanRows O span) = idW 154 := by
  have h := CertificateChecks.KernelSpor.ONVec.basis_ok
  unfold basisOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, h.2⟩
  have ha := h.1.2
  rw [Array.all_eq_true] at ha
  intro t ht
  rw [getElem!_pos span t ht]
  exact of_decide_eq_true (ha t ht)

theorem rowsWF_span : RowsWF (toVM (spanRows O span)) := by
  rw [CertificateChecks.KernelSpor.ONVec.toVM_eq]
  exact RowsWF.of_canonM (canonM_rowsV CertificateChecks.KernelSpor.ONVec.skl_canon)

theorem inverse_basis : X * U = 1 := by
  have e := congrArg (fun Y => toMat 154 (toVM Y)) basis_parts.2.2
  rw [toVM_mulW, toVM_idW (by norm_num), toMat_idM,
    toVM_transpose_map_ofV] at e
  have hs : (transpose 154 R).size = 154 := by
    unfold CFSG.F3.Native.transpose
    exact Array.size_ofFn
  rw [toMat_mul hs (RowsWF.transpose 154 R) rowsWF_span] at e
  exact e

noncomputable def b (t : Fin 154) : Fin 245520 :=
  ⟨span[t.val]!, basis_parts.2.1 t.val (by rw [basis_parts.1]; exact t.isLt)⟩

theorem row_binding (t : Fin 154) : U t = Pq (b t).val := by
  funext j
  unfold U Pq b
  rw [toMat_apply, toVM_getElem!]
  unfold spanRows
  rw [getElem!_map' (by rw [basis_parts.1]; exact t.isLt)]
  rw [CertificateChecks.KernelSpor.ONVec.key_get
    (basis_parts.2.1 t.val (by rw [basis_parts.1]; exact t.isLt))]
  rfl

theorem rho_injective : Function.Injective rho :=
  rho_injective_of_basis U X inverse_basis b row_binding
end SymmetricSubgroupAsymptotics.ONSchreierActualBasis
end
