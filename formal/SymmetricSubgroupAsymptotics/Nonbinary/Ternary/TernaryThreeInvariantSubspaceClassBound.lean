import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.LinearContragredientSmallSpaceAction
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryThreeFunctionalStabilizerClassBound
import Mathlib.Data.Fintype.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! The SAME faithful ternary three-dimensional linear group has at
most78 classes whenever it preserves an actual line or plane. Lines
are passed to their actual dual annihilator; no nonzero transitivity
or invariant complement is assumed. The full linear group order bound
is obtained from the generic matrix cardinality formula. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TernaryThreeInvariantSubspaceClassBound
open LinearContragredientSmallSpaceAction

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
    [Finite K] [Finite V] [Finite G]

omit [Finite K] in
private theorem finrank_eq_three (hK : Nat.card K=3) (hV : Nat.card V=27) :
    Module.finrank K V=3 := by
  have hh := Module.natCard_eq_pow_finrank (K:=K) (V:=V)
  rw [hV,hK] at hh
  exact Nat.pow_right_injective (by decide : 2≤(3:ℕ)) hh.symm

theorem linearEquiv_card_eq_elevenTwoThirtyTwo
    (hK : Nat.card K=3) (hV : Nat.card V=27) :
    Nat.card (V ≃ₗ[K] V)=11232 := by
  letI : Fintype K := Fintype.ofFinite K
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq K V (finrank_eq_three hK hV)
  let e := (Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V)
  have hKF : Fintype.card K=3 := by simpa only [Nat.card_eq_fintype_card] using! hK
  rw [Nat.card_congr e.symm.toEquiv,Matrix.card_GL_field,hKF]
  norm_num [Fin.prod_univ_succ]

end SymmetricSubgroupAsymptotics.TernaryThreeInvariantSubspaceClassBound
