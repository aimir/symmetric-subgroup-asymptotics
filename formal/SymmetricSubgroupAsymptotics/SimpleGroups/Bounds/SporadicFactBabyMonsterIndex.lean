import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.LMMProperSubgroupSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.ActualSporadicNumericalTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Monster.BabyMonsterActualSimpleOldModel
import CFSG.YGroups.Y443.TerminalOrder
import Certificates.Kernel.B433Alt.Exact
import CFSG.RankThree.PartOne.SPOR.OuterB

/-! The least-index hypothesis for the Baby Monster. Our model, the simple section of the
Y433 group, is isomorphic to TauCeti's Baby Monster (`BabyMonsterActualSimpleOldModel`, which
needs TauCeti's group to be simple), hence to AxiomMath's quotient `B433` of the Y433 group and
to its 4370-dimensional native model. In `B433` the image of the Y432 group has order
|Fi23| = 4089470473293004800, which is proper and whose square exceeds |B|, and every
automorphism of the native model is inner. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses
open PrimitiveSocleRawStructure

abbrev OldBaby := CFSG.Models.BabyMonster
abbrev NativeBaby := CFSG.Blueprint.NativeSporadic.B
abbrev TauCetiBaby := TauCeti.SporadicName.B.Group

/-- TauCeti's Baby Monster is simple, being isomorphic to `B433`. -/
theorem tauceti_baby_simple : IsSimpleGroup TauCetiBaby :=
  @MulEquiv.isSimpleGroup TauCetiBaby _ CFSG.YGroups.B433 _
    CFSG.YGroups.Y443Edge.B433_isSimpleGroup
    BabyMonsterActualSimpleOldModel.b433EquivActual.symm

/-- Our model of the Baby Monster is isomorphic to `B433`. -/
def oldBabyEquivB433 : OldBaby ≃* CFSG.YGroups.B433 :=
  (@BabyMonsterActualSimpleOldModel.oldToActual tauceti_baby_simple).trans
    BabyMonsterActualSimpleOldModel.b433EquivActual.symm

/-- Our model of the Baby Monster is isomorphic to AxiomMath's native model. -/
def oldBabyEquivNative : OldBaby ≃* NativeBaby :=
  oldBabyEquivB433.trans CFSG.YGroups.Y443Edge.B433EquivB

attribute [local irreducible] oldBabyEquivB433 oldBabyEquivNative

theorem b433_psi_card :
    Nat.card (CFSG.YGroups.DCE.B433.psi).range = 4089470473293004800 :=
  CertificateChecks.KernelB433.card_psi_range CFSG.YGroups.Y443Edge.B433_card_ge

theorem b433_psi_proper : (CFSG.YGroups.DCE.B433.psi).range ≠ ⊤ := by
  intro h
  have hc := b433_psi_card
  rw [h, Subgroup.card_top] at hc
  have hg := CFSG.YGroups.Y443Edge.B433_card_ge
  omega

theorem b433_psi_large :
    Nat.card CFSG.YGroups.B433 < (Nat.card (CFSG.YGroups.DCE.B433.psi).range) ^ 2 := by
  rw [b433_psi_card]
  exact CFSG.YGroups.B433_finite_card_le.2.trans_lt (by norm_num)

theorem b433_index_square (ell : ℕ) (hell : LeastProperIndex CFSG.YGroups.B433 ell) :
    ell ^ 2 < Nat.card CFSG.YGroups.B433 := by
  haveI := CFSG.YGroups.B433_finite_card_le.1
  exact LMMProperSubgroupSquare.least_index_square _ b433_psi_proper b433_psi_large ell hell

theorem baby_old_index_square (ell : ℕ) (hell : LeastProperIndex OldBaby ell) :
    ell ^ 2 < Nat.card OldBaby := by
  haveI := CFSG.YGroups.B433_finite_card_le.1
  have hB := @CFSGReduction.leastProperIndex_of_mulEquiv OldBaby CFSG.YGroups.B433 inferInstance
    inferInstance oldBabyEquivB433 ell hell
  rw [Nat.card_congr oldBabyEquivB433.toEquiv]
  exact b433_index_square ell hB

theorem baby_native_outer_le_two :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer NativeBaby) ≤ 2 := by
  have h : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer NativeBaby) = 1 :=
    CFSG.RankThree.PartOne.SPOR.card_outer_B
  rw [h]
  norm_num

theorem baby_old_outer_le_two : Nat.card (Outer OldBaby) ≤ 2 :=
  @ActualSporadicNumericalTransport.outer_card_le_two OldBaby NativeBaby inferInstance
    inferInstance oldBabyEquivNative baby_native_outer_le_two

theorem baby_model_bounds [Finite OldBaby] [IsSimpleGroup OldBaby]
    (hn : ¬IsMulCommutative OldBaby) (ell : ℕ) (hell : LeastProperIndex OldBaby ell) :
    ell ^ 2 < Nat.card OldBaby ∧ SufficientOuterOrderBudget ell (Nat.card (Outer OldBaby)) :=
  ⟨baby_old_index_square ell hell,
    @ActualSporadicNumericalTransport.outer_budget_of_le_two OldBaby inferInstance inferInstance
      inferInstance hn baby_old_outer_le_two ell hell⟩

theorem indexBounds_babyMonster : IndexBounds .babyMonster := by
  intro _ _ hn ell hell
  letI : Finite OldBaby := inferInstanceAs (Finite ((CFSG.Index.sporadic .babyMonster).Model))
  letI : IsSimpleGroup OldBaby :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .babyMonster).Model))
  exact baby_model_bounds hn ell hell

end SymmetricSubgroupAsymptotics.SporadicHypotheses
