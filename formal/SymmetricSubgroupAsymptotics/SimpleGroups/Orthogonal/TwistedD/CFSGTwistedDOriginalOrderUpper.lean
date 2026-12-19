module

public import Mathlib.FieldTheory.Finiteness
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDFixedQuadraticAction
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDRelativeProjectiveModel

@[expose] public section

/-! The ORIGINAL twisted-D model has the honest q^(4r²) matrix-space
upper bound over the ACTUAL fixed field. The relative group already
acts faithfully on its defining-fixed vector space of dimension2r. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGTwistedDOriginalOrderUpper
open CFSGTwistedDFixedQuadraticSpace CFSGTwistedDFixedQuadraticAction
open CFSGTwistedDRelativeElementaryGroup CFSGTwistedDRelativeProjectiveModel
open CFSGTwistedA2FixedField CFSGOrthogonalDSerreMatrices

theorem fixedSpace_finrank (n : ℕ) (q : CFSG.PrimePower) :
    Module.finrank (fixedField q) (fixedSpace n q)=2*(n+2) := by
  letI : Finite (fixedSpace n q) := Finite.of_injective
    (fun v : fixedSpace n q=>v.val) Subtype.val_injective
  apply Nat.pow_right_injective (CFSGTwistedAQuadraticTrace.order_two_le q)
  have hc := Module.natCard_eq_pow_finrank (K:=fixedField q) (V:=fixedSpace n q)
  rw [fixedSpace_card,fixedField_card] at hc
  exact hc.symm

end SymmetricSubgroupAsymptotics.CFSGTwistedDOriginalOrderUpper
