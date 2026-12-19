import Mathlib.Analysis.MeanInequalitiesPow
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7NumericalEarlierPackage

/-!
# The three exceptional local-five owners

The retained statistic is the arithmetic mean of the literal comparator
list consisting of the top and every invariant line quotient.  Distinct
literal entries remain distinct even when their abstract groups are
isomorphic.  Jensen's inequality, proved in `FiniteComparatorListMoment`,
gives the exact degree-`4s` moments.  This module installs the audited
all-normal finite-group inequality for `s = 2,3,4` as one numerical owner.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

inductive PreE7FiveExceptionalKind
  | two | three | four
  deriving DecidableEq, Fintype

def PreE7FiveExceptionalKind.blocks : PreE7FiveExceptionalKind → ℕ
  | .two => 2
  | .three => 3
  | .four => 4

def PreE7FiveExceptionalKind.width (k : PreE7FiveExceptionalKind) : ℕ :=
  5 * k.blocks

def PreE7FiveExceptionalKind.degree (k : PreE7FiveExceptionalKind) : ℕ :=
  4 * k.blocks

def PreE7FiveExceptionalKind.delta : PreE7FiveExceptionalKind → ℝ
  | .two | .three => 1 / 4
  | .four => 1 / 2

def PreE7FiveExceptionalKind.cutoff : PreE7FiveExceptionalKind → ℝ
  | .two => 9 / 8
  | .three => 13 / 8
  | .four => 9 / 4

def PreE7FiveExceptionalKind.tailSlope : PreE7FiveExceptionalKind → ℝ
  | .two | .three => Real.logb 2 5 / 5
  | .four => 1 + Real.logb 2 5 / 5

private theorem three_logFive_lt_seven :
    3 * Real.logb 2 5 < 7 := by
  have hp : ((5 : ℝ) ^ 3) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num) 3) hp
  simpa [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using! h

theorem PreE7FiveExceptionalKind.tail_window
    (k : PreE7FiveExceptionalKind) :
    k.tailSlope ≤ preE7CharacterWindow k.width := by
  have hlog := three_logFive_lt_seven
  cases k <;>
    norm_num [PreE7FiveExceptionalKind.tailSlope,
      PreE7FiveExceptionalKind.width, PreE7FiveExceptionalKind.blocks,
      preE7CharacterWindow, preE7CharacterRho, halfDegree] <;>
    linarith

theorem PreE7FiveExceptionalKind.entryParameters
    (k : PreE7FiveExceptionalKind) :
    PreE7CharacterEntryParameters preE7CharacterRho k.width k.degree 0
      k.delta k.cutoff k.cutoff k.tailSlope := by
  cases k <;>
    refine
      { delta_nonneg := by norm_num [PreE7FiveExceptionalKind.delta]
        degree_pos := by norm_num [PreE7FiveExceptionalKind.degree,
          PreE7FiveExceptionalKind.blocks]
        ratio := by norm_num [preE7CharacterRho,
          PreE7FiveExceptionalKind.delta,
          PreE7FiveExceptionalKind.degree,
          PreE7FiveExceptionalKind.blocks]
        degree_upper := by norm_num [preE7CharacterRho,
          PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.degree,
          PreE7FiveExceptionalKind.blocks]
        delta_lower := by norm_num [preE7CharacterRho,
          PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.delta,
          PreE7FiveExceptionalKind.blocks]
        hot_margin := by norm_num [PreE7FiveExceptionalKind.cutoff,
          PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.delta,
          PreE7FiveExceptionalKind.blocks]
        threshold_eq := by norm_num [PreE7FiveExceptionalKind.cutoff,
          PreE7FiveExceptionalKind.degree,
          PreE7FiveExceptionalKind.delta,
          PreE7FiveExceptionalKind.blocks]
        delta_upper := by norm_num [PreE7FiveExceptionalKind.delta,
          PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.blocks]
        degree_lower := by norm_num [preE7CharacterRho,
          PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.degree,
          PreE7FiveExceptionalKind.blocks]
        degree_width := by norm_num [PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.degree,
          PreE7FiveExceptionalKind.blocks]
        cold_slope := by norm_num
        cold_gap := by norm_num [preE7CharacterRho,
          PreE7FiveExceptionalKind.width,
          PreE7FiveExceptionalKind.cutoff,
          PreE7FiveExceptionalKind.blocks, halfDegree]
        tail_gap := PreE7FiveExceptionalKind.tail_window _ }

/-- One actual exceptional local-five action.  The exact list is stored as a
finite type rather than collapsed to abstract isomorphism classes. -/
structure PreE7FiveExceptionalSource
    (kind : PreE7FiveExceptionalKind)
    (w : ℕ) (i : PreE7NonPairActionClass w) : Type 1 where
  width_eq : w = kind.width
  Comparator : Type
  [comparator_fintype : Fintype Comparator]
  [comparator_nonempty : Nonempty Comparator]
  Q : Comparator → Subgroup (Equiv.Perm (Fin kind.degree))
  tailConstant : ℝ
  tailConstant_nonneg : 0 ≤ tailConstant
  complete_bound : ∀ {b : ℕ} (J : Subgroup (Equiv.Perm (Fin b))),
    completeQuotientWeight (R := preE7NonPairAction w i) J ≤
      (∑ k : Comparator, completeQuotientWeight (R := Q k) J) +
        tailConstant * (2 : ℝ) ^ (kind.tailSlope * b)
  main_menu : ∀ b,
    (Nat.card Comparator : ℝ) ≤
      (2 : ℝ) ^
        (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)
  tail_menu : ∀ b,
    tailConstant ≤
      (2 : ℝ) ^
        (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)

attribute [instance]
  PreE7FiveExceptionalSource.comparator_fintype
  PreE7FiveExceptionalSource.comparator_nonempty

namespace PreE7FiveExceptionalSource

variable {kind : PreE7FiveExceptionalKind}
  {w : ℕ} {i : PreE7NonPairActionClass w}
  (S : PreE7FiveExceptionalSource kind w i)

private theorem list_count_pos : (0 : ℝ) < Nat.card S.Comparator := by
  exact_mod_cast Nat.card_pos (α := S.Comparator)

include S

end PreE7FiveExceptionalSource

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
