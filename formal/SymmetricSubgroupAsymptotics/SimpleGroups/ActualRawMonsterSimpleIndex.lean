import CFSG.Monster.AxisCount.HSCount
import CFSG.Monster.AxisCount.BabySetup
import CFSG.YGroups.Y443.Native.Surjective
import CFSG.YGroups.Y443.Native.TerminalInputs
import SymmetricSubgroupAsymptotics.GroupTheory.ActualRawMonsterOneFactorOrdinary
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport

/-! Actual raw Y443 least-index square without old Monster recognition or
raw/native order identification. A genuine surjection to the constructed
Griess matrix group pulls back its axis stabilizer with unchanged index.
The target's proved orbit and subgroup cardinalities supply the strict
square comparison. No source injectivity or source simplicity is needed
for the square bound. Upstream outer triviality supplies the other budget.
-/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ActualRawMonsterSimpleIndex
open PrimitiveSocleRawStructure CFSGReduction
open ActualRawMonsterOneFactorOrdinary

abbrev Gmat := CFSG.Monster.Generated.Gmat
abbrev axis := CFSG.Monster.B.Short.aStar
abbrev axisIndex : ℕ := 97239461142009186000

def openDerivedEquiv : Raw.Derived ≃* CFSG.Open.MonsterY443Derived :=
  DerivedCenterSandwichEquivalence.derivedEquiv openRawEquiv.symm

def gmatQuotient : Raw.Derived →* Gmat :=
  CFSG.YGroups.Y443.fM.comp openDerivedEquiv.toMonoidHom

theorem gmatQuotient_surjective : Function.Surjective gmatQuotient :=
  (CFSG.YGroups.Y443.fM_surjective_of_order CFSG.YGroups.Y443.fM_terminal_order).comp
    openDerivedEquiv.surjective

/-- This stabilizer is an actual subgroup of the actual target group. -/
def axisStabilizer : Subgroup Gmat := MulAction.stabilizer Gmat axis

theorem axisStabilizer_index : axisStabilizer.index=axisIndex := by
  rw [axisStabilizer,MulAction.index_stabilizer]
  change Nat.card (MulAction.orbit Gmat axis)=axisIndex
  exact CFSG.Monster.AxisCount.HS.natCard_orbit_Gmat_aStar

theorem axisStabilizer_ne_top : axisStabilizer≠⊤ := by
  intro htop
  have h := axisStabilizer_index
  rw [htop,Subgroup.index_top] at h
  exact (by decide : (1 : ℕ)≠axisIndex) h

theorem axisIndex_square_lt_card : axisIndex^2<Nat.card Gmat := by
  have hC : axisIndex<Nat.card CFSG.Monster.B.Cgen := by
    rw [CFSG.Monster.AxisCount.Baby.natCard_Cgen,CFSG.Monster.AxisCount.natCard_Jstar]
    norm_num [axisIndex]
  calc
    axisIndex^2 = axisIndex*axisIndex := pow_two _
    _ < axisIndex*Nat.card CFSG.Monster.B.Cgen :=
      Nat.mul_lt_mul_of_pos_left hC (by decide)
    _ = Nat.card Gmat := CFSG.Monster.AxisCount.HS.natCard_Gmat.symm

theorem least_index_le_axisIndex (ell : ℕ)
    (hell : LeastProperIndex Raw.Derived ell) : ell≤axisIndex := by
  let K := axisStabilizer.comap gmatQuotient
  have hK : K≠⊤ := by
    intro htop
    apply axisStabilizer_ne_top
    apply top_unique
    intro g _
    obtain ⟨x,rfl⟩ := gmatQuotient_surjective g
    have hx : x∈K := by rw [htop]; trivial
    exact hx
  have hindex : K.index=axisIndex :=
    (axisStabilizer.index_comap_of_surjective gmatQuotient_surjective).trans axisStabilizer_index
  exact (hell.2 K hK).trans_eq hindex

theorem index_square [Finite Raw.Derived] (ell : ℕ)
    (hell : LeastProperIndex Raw.Derived ell) : ell^2<Nat.card Raw.Derived := by
  have hcard : Nat.card Gmat≤Nat.card Raw.Derived :=
    Nat.card_le_card_of_surjective gmatQuotient gmatQuotient_surjective
  exact ((Nat.pow_le_pow_left (least_index_le_axisIndex ell hell) 2).trans_lt
    axisIndex_square_lt_card).trans_le hcard

theorem sufficient_outer_budget [Finite Raw.Derived] [IsSimpleGroup Raw.Derived]
    (hn : ¬IsMulCommutative Raw.Derived) (ell : ℕ)
    (hell : LeastProperIndex Raw.Derived ell) :
    SufficientOuterOrderBudget ell (Nat.card (Outer Raw.Derived)) := by
  have h27 := CFSGAxiomMonsterY443SmallAction.least_index_ge_twentySeven hn ell hell
  have hlog : (1 : ℝ)≤Real.logb 2 (ell : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by norm_num : (0 : ℝ)<2) (by exact_mod_cast (show 2≤ell by omega) : (2 : ℝ)≤ell)
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] using hh
  apply SufficientOuterOrderBudget.of_sharp (by omega)
  rw [raw_outer_card_eq_one]
  norm_num only [Nat.cast_one]
  linarith only [hlog]

theorem sufficientSimpleIndexBounds [Finite Raw.Derived] [IsSimpleGroup Raw.Derived]
    (hn : ¬IsMulCommutative Raw.Derived) (ell : ℕ)
    (hell : LeastProperIndex Raw.Derived ell) :
    ell^2<Nat.card Raw.Derived ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer Raw.Derived)) :=
  ⟨index_square ell hell,sufficient_outer_budget hn ell hell⟩

end SymmetricSubgroupAsymptotics.ActualRawMonsterSimpleIndex
