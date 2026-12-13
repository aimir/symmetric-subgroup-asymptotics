import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyTwoGroupsRelations
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.FiniteTwoGroupTools
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.OddFiveTwoGroupRecovery
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyTwoSubgroups
open LyTwoGroupsRelations
abbrev s : G := a^2
abbrev x : G := a*b
@[expose] def AS : Set G := {a}
@[expose] def ES : Set G := {s,x}
@[expose] def U : Subgroup G := Subgroup.zpowers z⁻¹ ⊔ Subgroup.closure AS
@[expose] def V : Subgroup G := Subgroup.zpowers d⁻¹ ⊔ Subgroup.closure ES
@[expose] def Uc : Subgroup G := U.map (MulAut.conj c⁻¹).toMonoidHom

private theorem z_eight : z^8=1 := by
  calc
    z^8=(z^2)^4 := by rw [←pow_mul]
    _=(a^2)^4 := by rw [z_square]
    _=1 := by rw [←pow_mul]; exact a_eight
private theorem d_four : d^4=1 := by
  calc
    d^4=(d^2)^2 := by rw [←pow_mul]
    _=(a^4)^2 := by rw [d_square]
    _=1 := by rw [←pow_mul]; exact a_eight
private theorem comm_AS : AS.Pairwise Commute := by
  intro y hy w hw _
  have hy' : y=a := Set.mem_singleton_iff.mp hy
  have hw' : w=a := Set.mem_singleton_iff.mp hw
  subst y; subst w
  exact Commute.refl _
private theorem pow_AS : ∀ y ∈ AS,y^(2^3)=1 := by
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact a_eight
private theorem z_conj_AS : ∀ y ∈ AS,z⁻¹*y*(z⁻¹)⁻¹ ∈ Subgroup.closure AS := by
  have ha : a ∈ Subgroup.closure AS := Subgroup.subset_closure (by simp [AS])
  intro y hy
  rw [Set.mem_singleton_iff.mp hy,inv_inv,a_conj_z]
  exact (Subgroup.closure AS).pow_mem ((Subgroup.closure AS).inv_mem ha) 3

theorem U_two [Finite G] : IsPGroup 2 U :=
  FiniteTwoGroupTools.extend_by_two_power z⁻¹ AS 3 3
    (by change (z⁻¹)^8=1; rw [inv_pow,z_eight,inv_one]) comm_AS pow_AS z_conj_AS

theorem Uc_two [Finite G] : IsPGroup 2 Uc := U_two.map (MulAut.conj c⁻¹).toMonoidHom

private theorem sx : Commute s x :=
  ((Commute.refl a).pow_left 2).mul_right a_square_comm_b
private theorem comm_ES : ES.Pairwise Commute := by
  intro y hy w hw _
  simp only [ES,Set.mem_insert_iff,Set.mem_singleton_iff] at hy hw
  rcases hy with rfl | rfl <;> rcases hw with rfl | rfl
  · exact Commute.refl _
  · exact sx
  · exact sx.symm
  · exact Commute.refl _
private theorem pow_ES : ∀ y ∈ ES,y^(2^2)=1 := by
  intro y hy
  rcases hy with rfl | hy
  · change (a^2)^4=1
    rw [←pow_mul]
    exact a_eight
  · rw [Set.mem_singleton_iff.mp hy]
    exact ab_four
private theorem d_conj_s : d⁻¹*s*d=s^3 := by
  have h : MulAut.conj d⁻¹ a=a^3 := by simpa only [MulAut.conj_apply,inv_inv] using a_conj_d
  calc
    d⁻¹*s*d=MulAut.conj d⁻¹ (a^2) := by simp only [MulAut.conj_apply,inv_inv]
    _=(a^3)^2 := by rw [map_pow,h]
    _=s^3 := by change (a^3)^2=(a^2)^3; rw [←pow_mul,←pow_mul]
private theorem d_conj_b : d⁻¹*b*d=b := by
  have hdb : Commute d⁻¹ b := b_comm_d.symm.inv_left
  rw [hdb.eq,mul_assoc,inv_mul_cancel,mul_one]
private theorem d_conj_x : d⁻¹*x*d=s*x := by
  calc
    d⁻¹*x*d=MulAut.conj d⁻¹ (a*b) := by simp only [MulAut.conj_apply,inv_inv]
    _=(d⁻¹*a*d)*(d⁻¹*b*d) := by rw [map_mul]; rfl
    _=a^3*b := by rw [a_conj_d,d_conj_b]
    _=s*x := by rw [pow_succ]; exact mul_assoc _ _ _
private theorem d_conj_ES : ∀ y ∈ ES,d⁻¹*y*(d⁻¹)⁻¹ ∈ Subgroup.closure ES := by
  have hs : s ∈ Subgroup.closure ES := Subgroup.subset_closure (by simp [ES])
  have hx : x ∈ Subgroup.closure ES := Subgroup.subset_closure (by simp [ES])
  intro y hy
  rcases hy with rfl | hy
  · rw [inv_inv,d_conj_s]
    exact (Subgroup.closure ES).pow_mem hs 3
  · rw [Set.mem_singleton_iff.mp hy,inv_inv,d_conj_x]
    exact (Subgroup.closure ES).mul_mem hs hx

theorem V_two [Finite G] : IsPGroup 2 V :=
  FiniteTwoGroupTools.extend_by_two_power d⁻¹ ES 2 2
    (by change (d⁻¹)^4=1; rw [inv_pow,d_four,inv_one]) comm_ES pow_ES d_conj_ES

/-- Exact odd-five recovery, now applied to the square of the order-eight generator. -/
theorem recover_c : ((c⁻¹*(a^4)*c)*(a^4))^2=c := by
  have ha : (a^2)^4=1 := by rw [←pow_mul]; exact a_eight
  simpa only [←pow_mul] using
    OddFiveTwoGroupRecovery.recover (a^2) c ha c_five c_conj_a_square

theorem sup_eq_top : V ⊔ Uc = ⊤ := by
  let J : Subgroup G := V ⊔ Uc
  have hV : V ≤ J := le_sup_left
  have hUc : Uc ≤ J := le_sup_right
  have hES : Subgroup.closure ES ≤ V := le_sup_right
  have hdV : Subgroup.zpowers d⁻¹ ≤ V := le_sup_left
  have hAS : Subgroup.closure AS ≤ U := le_sup_right
  have hzU : Subgroup.zpowers z⁻¹ ≤ U := le_sup_left
  have hs2 : s ∈ J := hV (hES (Subgroup.subset_closure (by simp [ES])))
  have hs : a^4 ∈ J := by
    have h := J.pow_mem hs2 2
    simpa only [s,←pow_mul] using h
  have hx : x ∈ J := hV (hES (Subgroup.subset_closure (by simp [ES])))
  have hd : d ∈ J := by
    have h := J.inv_mem (hV (hdV (Subgroup.mem_zpowers d⁻¹)))
    simpa only [inv_inv] using h
  have haU : a ∈ U := hAS (Subgroup.subset_closure (by simp [AS]))
  have hzU' : z ∈ U := by
    have h := U.inv_mem (hzU (Subgroup.mem_zpowers z⁻¹))
    simpa only [inv_inv] using h
  have hsU : a^4 ∈ U := U.pow_mem haU 4
  have hsC : c⁻¹*(a^4)*c ∈ J := hUc (show c⁻¹*(a^4)*c ∈ Uc from
    ⟨a^4,hsU,by simp [MulAut.conj_apply]⟩)
  have hc : c ∈ J := by
    have h := J.pow_mem (J.mul_mem hsC hs) 2
    rwa [recover_c] at h
  have haC : c⁻¹*a*c ∈ J := hUc (show c⁻¹*a*c ∈ Uc from
    ⟨a,haU,by simp [MulAut.conj_apply]⟩)
  have hzC : c⁻¹*z*c ∈ J := hUc (show c⁻¹*z*c ∈ Uc from
    ⟨z,hzU',by simp [MulAut.conj_apply]⟩)
  have ha : a ∈ J := by
    have h := J.mul_mem (J.mul_mem hc haC) (J.inv_mem hc)
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one,inv_mul_cancel_left,mul_inv_cancel_left] using h
  have hz : z ∈ J := by
    have h := J.mul_mem (J.mul_mem hc hzC) (J.inv_mem hc)
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one,inv_mul_cancel_left,mul_inv_cancel_left] using h
  have hb : b ∈ J := by
    have h := J.mul_mem (J.inv_mem ha) hx
    simpa only [x,inv_mul_cancel_left] using h
  have he : e ∈ J := by
    rw [e_eq]
    unfold eWord
    have hcomm : a⁻¹*c⁻¹*a*c ∈ J :=
      J.mul_mem (J.mul_mem (J.mul_mem (J.inv_mem ha) (J.inv_mem hc)) ha) hc
    exact J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.pow_mem (J.inv_mem hb) 2) (hcomm)) (J.inv_mem ha)) (hc)) (ha)) (hd)) (hc)) (hb)) (ha)) (J.inv_mem hb)) (hd)) (hc)) (hd)
  apply top_unique
  rw [←generates]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hz
end SymmetricSubgroupAsymptotics.LyTwoSubgroups
