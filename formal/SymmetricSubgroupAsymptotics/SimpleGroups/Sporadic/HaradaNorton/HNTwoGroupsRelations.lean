module
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HaradaNorton
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HaradaNorton
public import Mathlib.Tactic
public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.HNTwoGroupsRelations
open TauCeti
abbrev P := Sporadic.hnPresentation
abbrev G := P.Group
private theorem generatorCount : P.generatorCount = 5 := by
  simp [P,GroupPresentation.generatorCount,Sporadic.hnPresentation_generatorNames]
@[expose] def index (i : Fin 5) : Fin P.generatorCount :=
  ⟨i.val,by rw [generatorCount]; exact i.isLt⟩
@[expose] def gen (i : Fin 5) : G := PresentedGroup.of (index i)
abbrev a : G := gen 0
abbrev b : G := gen 1
abbrev c : G := gen 2
abbrev d : G := gen 3
abbrev t : G := gen 4
private theorem relation (r : Relator (Fin P.generatorCount)) (hr : r ∈ P.transcribed) :
    PresentedGroup.mk P.relatorSet r.toFreeGroup = 1 := by
  apply PresentedGroup.one_of_mem
  exact (GroupPresentation.mem_relatorSet_iff P r.toFreeGroup).mpr ⟨r,hr,rfl⟩
private theorem comm_of_word (x y : G) (h : x⁻¹*y⁻¹*x*y=1) : Commute x y := by
  apply Commute.inv_inv_iff.mp
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [commutatorElement_def,inv_inv] using h

theorem a_four : a^4=1 := by
  have h := relation (.pow (.gen (index 0)) 4)
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem b_seven : b^7=1 := by
  have h := relation (.pow (.gen (index 1)) 7)
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem ab_two_four : (a*b^2)^4=1 := by
  have h := relation (.pow (.mul (.gen (index 0)) (.pow (.gen (index 1)) 2)) 4)
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem c_square_a : c^2*a^2=1 := by
  have h := relation (.mul (.pow (.gen (index 2)) 2) (.pow (.gen (index 0)) 2))
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem a_comm_c : Commute a c := by
  have h := relation (Relator.commInvInv (.gen (index 0)) (.gen (index 2)))
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  apply comm_of_word (a) (c)
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem a_square_comm_b : Commute (a^2) b := by
  have h := relation (Relator.commInvInv (.pow (.gen (index 0)) 2) (.gen (index 1)))
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  apply comm_of_word (a^2) (b)
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem d_square : d^2=1 := by
  have h := relation (.pow (.gen (index 3)) 2)
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem ad_square : (a*d)^2=1 := by
  have h := relation (.pow (.mul (.gen (index 0)) (.gen (index 3))) 2)
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem b_comm_d : Commute b d := by
  have h := relation (Relator.commInvInv (.gen (index 1)) (.gen (index 3)))
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  apply comm_of_word (b) (d)
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem t_five : t^5=1 := by
  have h := relation (.pow (.gen (index 4)) 5)
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem t_conjugate : a⁻¹*t*a=(t^2)⁻¹ := by
  have h := relation (.mul (.mul (.mul (.inv (.gen (index 0))) (.gen (index 4))) (.gen (index 0))) (.pow (.gen (index 4)) 2))
    (by simp [P,Sporadic.hnPresentation_transcribed,Relator.commInvInv,index,Fin.ext_iff])
  apply mul_eq_one_iff_eq_inv.mp
  simpa [gen, a, b, c, d, t, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, Relator.toFreeGroup_commInvInv, map_pow, map_mul, map_inv] using h

theorem generates : Subgroup.closure (Set.range gen) = ⊤ := by
  have hr : Set.range gen = Set.range (PresentedGroup.of (rels := P.relatorSet)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < 5 := by simpa only [generatorCount] using i.isLt
      refine ⟨⟨i.val, hi⟩, ?_⟩
      change PresentedGroup.of (index ⟨i.val, hi⟩) = PresentedGroup.of i
      congr 1
  rw [hr]
  exact PresentedGroup.closure_range_of P.relatorSet
end SymmetricSubgroupAsymptotics.HNTwoGroupsRelations
