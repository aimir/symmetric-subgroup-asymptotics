module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationWordAction
import all SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierActualBasis
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationRelation0Point0
open CFSG.KS.ON CFSG.KS.Words CFSG.Sporadic.ON
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON
open SymmetricSubgroupAsymptotics.ONSchreierMatrixAction
open SymmetricSubgroupAsymptotics.ONPresentationWordAction

-- Exactly original image0, 425 letters; first fixed relator is image0 squared.
-- One genuine point gate (850 actual table steps), not a full relation proof.
theorem image0_letters : ∀ z ∈ decW (IMW.WC 0) (IMW.WL 0),
    z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2 := by decide +kernel

theorem relation0_point0_kernel :
    Nat.beq (trace TT UU (IMW.WC 0) (IMW.WL 0)
      (trace TT UU (IMW.WC 0) (IMW.WL 0) 0)) 0 = true := by
  decide +kernel

theorem relation0_point0_action :
    (eval (decW (IMW.WC 0) (IMW.WL 0)) *
      eval (decW (IMW.WC 0) (IMW.WL 0))) • Pq 0 = Pq 0 := by
  have h1 := trace_action image0_letters (i := 0) (by decide)
  have h2 := trace_action image0_letters h1.1
  rw [mul_smul, h1.2, h2.2]
  exact congrArg Pq (Nat.eq_of_beq_eq_true relation0_point0_kernel)

private theorem first_basis_index_defeq :
    (ONSchreierActualBasis.b (0 : Fin 154)).val = 0 := by
  unfold ONSchreierActualBasis.b
  rfl

theorem first_basis_index :
    (ONSchreierActualBasis.b (0 : Fin 154)).val = 0 := first_basis_index_defeq

theorem relation0_first_basis_action :
    (eval (decW (IMW.WC 0) (IMW.WL 0)) *
      eval (decW (IMW.WC 0) (IMW.WL 0))) •
        ONSchreierActualBasis.U (0 : Fin 154) = ONSchreierActualBasis.U (0 : Fin 154) := by
  rw [ONSchreierActualBasis.row_binding, first_basis_index]
  exact relation0_point0_action

end SymmetricSubgroupAsymptotics.ONPresentationRelation0Point0
end
