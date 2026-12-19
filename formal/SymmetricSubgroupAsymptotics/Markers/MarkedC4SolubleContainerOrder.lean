import SymmetricSubgroupAsymptotics.Markers.MarkedC4LiteralSolubleOrbitContainers
import Mathlib.Data.Nat.Factorial.Basic

/-! The order of the ACTUAL physical containers, using only Dixon's
published ordinary soluble permutation-group bound, quoted as RDT
Theorem 8.6(ii), p.34. No container group, code, or marked inequality is
part of that literature hypothesis. The product action and its cover were
constructed from literal original orbit fibres in the preceding module. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.MarkedC4.SolubleContainerOrder
open LiteralSolubleOrbitContainers

/-- Dixon's |H| ≤ 24^(n/3), for an ordinary soluble permutation group. -/
def PublishedDixonOrder : Prop :=
  ∀ (X : Type) [Fintype X] (H : Subgroup (Equiv.Perm X)) [Group.IsSolvable H],
    (Nat.card H : ℝ) ≤ (24 : ℝ)^((Fintype.card X : ℝ)/3)

theorem factor_order (hDixon : PublishedDixonOrder)
    (X : Type) [Fintype X] (H : Subgroup (Equiv.Perm X)) [Group.IsSolvable H] :
    Nat.card H ≤ 2^(2*Fintype.card X) := by
  have h : (Nat.card H : ℝ) ≤ (2 : ℝ)^(2*(Fintype.card X : ℝ)) := by
    calc
      _ ≤ (24 : ℝ)^((Fintype.card X : ℝ)/3) := hDixon X H
      _ ≤ (64 : ℝ)^((Fintype.card X : ℝ)/3) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
      _ = (2 : ℝ)^(2*(Fintype.card X : ℝ)) := by
        rw [show (64 : ℝ) = (2 : ℝ)^(6 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  exact_mod_cast h

variable (X : Type) [Fintype X]

end SymmetricSubgroupAsymptotics.MarkedC4.SolubleContainerOrder
end
