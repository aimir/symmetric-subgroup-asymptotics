module
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Lyons
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Lyons
public import Mathlib.Tactic
public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.LyTwoGroupsRelations
open TauCeti
abbrev P := Sporadic.Lyons.presentation
abbrev G := P.Group
private theorem generatorCount : P.generatorCount = 6 := by
  simp [P,GroupPresentation.generatorCount,Sporadic.Lyons.presentation_generatorNames]
@[expose] def index (i : Fin 6) : Fin P.generatorCount :=
  ⟨i.val,by rw [generatorCount]; exact i.isLt⟩
@[expose] def gen (i : Fin 6) : G := PresentedGroup.of (index i)
abbrev a : G := gen 0
abbrev b : G := gen 1
abbrev c : G := gen 2
abbrev d : G := gen 3
abbrev e : G := gen 4
abbrev z : G := gen 5
private theorem relation (r : Relator (Fin P.generatorCount)) (hr : r ∈ P.transcribed) :
    PresentedGroup.mk P.relatorSet r.toFreeGroup = 1 := by
  apply PresentedGroup.one_of_mem
  exact (GroupPresentation.mem_relatorSet_iff P r.toFreeGroup).mpr ⟨r,hr,rfl⟩
private theorem comm_of_word (x y : G) (h : x⁻¹*y⁻¹*x*y=1) : Commute x y := by
  apply Commute.inv_inv_iff.mp
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [commutatorElement_def,inv_inv] using h

theorem a_eight : a^8=1 := by
  have h := relation (.pow (.gen (index 0)) 8)
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem b_five : b^5=1 := by
  have h := relation (.pow (.gen (index 1)) 5)
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem c_five : c^5=1 := by
  have h := relation (.pow (.gen (index 2)) 5)
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem ab_four : (a*b)^4=1 := by
  have h := relation (.pow (.mul (.gen (index 0)) (.gen (index 1))) 4)
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem a_square_comm_b : Commute (a^2) b := by
  have h := relation (Relator.commInvInv (.pow (.gen (index 0)) 2) (.gen (index 1)))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  apply comm_of_word (a^2) (b)
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem d_square : d^2=a^4 := by
  have h := relation (Relator.div (.pow (.gen (index 3)) 2) (.pow (.gen (index 0)) 4))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem b_comm_d : Commute b d := by
  have h := relation (Relator.commInvInv (.gen (index 1)) (.gen (index 3)))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  apply comm_of_word (b) (d)
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem a_conj_d : d⁻¹*a*d=a^3 := by
  have h := relation (Relator.div (Relator.conj (.gen (index 0)) (.gen (index 3))) (.pow (.gen (index 0)) 3))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem z_square : z^2=a^2 := by
  have h := relation (Relator.div (.pow (.gen (index 5)) 2) (.pow (.gen (index 0)) 2))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one] using h

theorem a_conj_z : z⁻¹*a*z=(a⁻¹)^3 := by
  have h := relation (Relator.div (Relator.conj (.gen (index 0)) (.gen (index 5))) (.pow (.inv (.gen (index 0))) 3))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one,mul_eq_one_iff_eq_inv] using h

theorem c_conj_a_square : (a^2)⁻¹*c*(a^2)=(c^2)⁻¹ := by
  have h := relation (Relator.div (Relator.conj (Relator.conj (.gen (index 2)) (.gen (index 0))) (.gen (index 0))) (.pow (.inv (.gen (index 2))) 2))
    (by simp [P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  have hc : a⁻¹*(a⁻¹*c*a)*a=(c⁻¹)^2 := by
    simpa [gen,a,b,c,d,e,z,PresentedGroup.of,Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv,mul_inv_eq_one,mul_eq_one_iff_eq_inv] using h
  calc
    (a^2)⁻¹*c*(a^2)=a⁻¹*(a⁻¹*c*a)*a := by simp only [pow_two]; group
    _=(c⁻¹)^2 := hc
    _=(c^2)⁻¹ := inv_pow _ _

local infixl:70 " ⬝ " => Relator.mul
@[expose] def eRel : Relator (Fin P.generatorCount) :=
  let A := Relator.gen (index 0)
  let B := Relator.gen (index 1)
  let C := Relator.gen (index 2)
  let D := Relator.gen (index 3)
  Relator.pow (Relator.inv B) 2 ⬝ Relator.commInvInv A C ⬝ Relator.inv A ⬝ C ⬝ A ⬝ D ⬝ C ⬝ B ⬝ A ⬝ Relator.inv B ⬝ D ⬝ C ⬝ D
@[expose] def eWord : G :=
  (b⁻¹)^2 * (a⁻¹*c⁻¹*a*c) * a⁻¹ * c * a * d * c * b * a * b⁻¹ * d * c * d

theorem e_eq : e=eWord := by
  have h := relation (Relator.div (.gen (index 4)) eRel)
    (by simp [eRel,P,Sporadic.Lyons.presentation_transcribed,index,Fin.ext_iff])
  have hh : e * eWord⁻¹ = 1 := by
    simpa only [eWord,eRel,gen,a,b,c,d,e,z,PresentedGroup.of,
      Relator.toFreeGroup_pow,Relator.toFreeGroup_mul,Relator.toFreeGroup_inv,
      Relator.toFreeGroup_gen,Relator.toFreeGroup_commInvInv,Relator.toFreeGroup_conj,
      Relator.toFreeGroup_div,map_pow,map_mul,map_inv,div_eq_mul_inv] using h
  exact mul_inv_eq_one.mp hh

theorem generates : Subgroup.closure (Set.range gen) = ⊤ := by
  have hr : Set.range gen = Set.range (PresentedGroup.of (rels := P.relatorSet)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < 6 := by simpa only [generatorCount] using i.isLt
      refine ⟨⟨i.val, hi⟩, ?_⟩
      change PresentedGroup.of (index ⟨i.val, hi⟩) = PresentedGroup.of i
      congr 1
  rw [hr]
  exact PresentedGroup.closure_range_of P.relatorSet
end SymmetricSubgroupAsymptotics.LyTwoGroupsRelations
