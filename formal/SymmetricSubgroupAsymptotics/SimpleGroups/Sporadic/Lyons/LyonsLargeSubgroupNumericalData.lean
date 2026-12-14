import SymmetricSubgroupAsymptotics.SimpleGroups.LMMProperSubgroupSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
import CFSG.Sporadic.Schreier.LySevenProof
import CFSG.Sporadic.Schreier.LyOuter

/-! Reuse the actual seven-space subgroup, not a new coset/orbit producer.
Every LySeed instance is supplied by the imported original checked chain. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyonsLargeSubgroupNumericalData
open PrimitiveSocleRawStructure CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier
abbrev Model := CFSG.Blueprint.NativeSporadic.Ly
attribute [local irreducible] lyEquivJ

private def nativeToJ : Model ≃* J := lyEquivJ
attribute [local irreducible] nativeToJ

private theorem least_index_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (ell : ℕ) (h : LeastProperIndex A ell) :
    LeastProperIndex B ell :=
  CFSGReduction.leastProperIndex_of_mulEquiv e ell h

private theorem outer_dvd_two_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B)
    (h : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer B) ∣ 2) :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A) ∣ 2 := by
  let f := CFSG.ComponentClassification.OuterAutomorphisms.equivalence e
  rw [Nat.card_congr f.toEquiv]
  exact h

theorem subgroup_card : Nat.card lyH = 5859000000 :=
  seven_space_centralizer_bound.2.1

theorem subgroup_proper : lyH ≠ ⊤ := by
  intro h
  have hc := subgroup_card
  rw [h, Subgroup.card_top, card_J] at hc
  norm_num at hc

theorem subgroup_large : Nat.card J < (Nat.card lyH)^2 := by
  rw [card_J, subgroup_card]
  decide

theorem index_square (ell : ℕ) (hell : LeastProperIndex Model ell) :
    ell^2 < Nat.card Model := by
  rw [Nat.card_congr nativeToJ.toEquiv]
  exact LMMProperSubgroupSquare.least_index_square lyH subgroup_proper subgroup_large ell
    (@least_index_transport Model J inferInstance inferInstance nativeToJ ell hell)

theorem outer_card_le_two : Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer Model) ≤ 2 := by
  have h := @outer_dvd_two_transport Model J inferInstance inferInstance
    nativeToJ card_outer_J_dvd
  exact Nat.le_of_dvd (by decide : 0 < 2) h

end SymmetricSubgroupAsymptotics.LyonsLargeSubgroupNumericalData
