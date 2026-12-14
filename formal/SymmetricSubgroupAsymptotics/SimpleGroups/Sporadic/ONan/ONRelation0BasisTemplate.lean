module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRelation0Point0
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierActualBasis
import all SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierActualBasis
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONRelation0BasisTemplate
open CFSG.KS.ON CFSG.KS.Words CFSG.Sporadic.ON
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON
open SymmetricSubgroupAsymptotics.ONSchreierMatrixAction
open SymmetricSubgroupAsymptotics.ONPresentationWordAction
open SymmetricSubgroupAsymptotics.ONPresentationRelation0Point0

@[expose] def point (t : Nat) : Nat := CFSG.ONSchreier.Data.spanIdx[t]!
@[expose] noncomputable def check (t : Nat) : Bool :=
  Nat.beq (trace TT UU (IMW.WC 0) (IMW.WL 0)
    (trace TT UU (IMW.WC 0) (IMW.WL 0) (point t))) (point t)

private theorem point_eq_b_defeq (t : Fin 154) : point t.val = (ONSchreierActualBasis.b t).val := rfl

theorem point_eq_b (t : Fin 154) : point t.val = (ONSchreierActualBasis.b t).val :=
  point_eq_b_defeq t

theorem action_of_check (t : Fin 154) (h : check t.val = true) :
    (eval (decW (IMW.WC 0) (IMW.WL 0)) * eval (decW (IMW.WC 0) (IMW.WL 0))) •
      ONSchreierActualBasis.U t = ONSchreierActualBasis.U t := by
  rw [ONSchreierActualBasis.row_binding, ← point_eq_b]
  have hi : point t.val < 245520 := by
    rw [point_eq_b]
    exact (ONSchreierActualBasis.b t).isLt
  have h1 := trace_action image0_letters hi
  have h2 := trace_action image0_letters h1.1
  change (_ * _) • Pq (point t.val) = Pq (point t.val)
  rw [mul_smul, h1.2, h2.2]
  exact congrArg Pq (Nat.eq_of_beq_eq_true h)

theorem relation0_of_all (h : ∀ t < 154, check t = true) :
    eval (decW (IMW.WC 0) (IMW.WL 0)) * eval (decW (IMW.WC 0) (IMW.WL 0)) = 1 := by
  apply ONSchreierBasisPresentation.eq_one_of_fixed_rows
    ONSchreierActualBasis.U ONSchreierActualBasis.X ONSchreierActualBasis.inverse_basis
  intro t
  exact action_of_check t (h t.val t.isLt)
end SymmetricSubgroupAsymptotics.ONRelation0BasisTemplate
end
