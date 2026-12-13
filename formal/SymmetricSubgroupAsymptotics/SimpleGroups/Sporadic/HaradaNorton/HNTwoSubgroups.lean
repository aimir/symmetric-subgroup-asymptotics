import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNTwoGroupsRelations
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoGroupClosureTools
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNTwoSubgroups
open HNTwoGroupsRelations
abbrev s : G := a^2
abbrev x : G := a*b^2
@[expose] def US : Set G := {a,c}
@[expose] def ES : Set G := {s,x}
@[expose] def U : Subgroup G := Subgroup.closure US
@[expose] def V : Subgroup G := Subgroup.zpowers d ⊔ Subgroup.closure ES
@[expose] def Ut : Subgroup G := U.map (MulAut.conj t⁻¹).toMonoidHom

private theorem s_square : s^2=1 := by
  change (a^2)^2=1
  simpa only [←pow_mul] using a_four
private theorem s_inv : s⁻¹=s := inv_eq_iff_mul_eq_one.mpr (by simpa [pow_two] using s_square)
private theorem d_inv : d⁻¹=d := inv_eq_iff_mul_eq_one.mpr (by simpa [pow_two] using d_square)
private theorem c_four : c^4=1 := by
  have hc : c^2=(a^2)⁻¹ := mul_eq_one_iff_eq_inv.mp c_square_a
  calc
    c^4=(c^2)^2 := by rw [←pow_mul]
    _=((a^2)⁻¹)^2 := by rw [hc]
    _=1 := by rw [inv_pow,←pow_mul,a_four,inv_one]

private theorem comm_US : US.Pairwise Commute := by
  intro y hy z hz _
  simp only [US,Set.mem_insert_iff,Set.mem_singleton_iff] at hy hz
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact Commute.refl _
  · exact a_comm_c
  · exact a_comm_c.symm
  · exact Commute.refl _
private theorem pow_US : ∀ y ∈ US, y^(2^2)=1 := by
  intro y hy
  rcases hy with rfl | hy
  · exact a_four
  · rw [Set.mem_singleton_iff.mp hy]
    exact c_four

theorem U_two : IsPGroup 2 U := TwoGroupClosureTools.commuting_closure US 2 comm_US pow_US

theorem Ut_two : IsPGroup 2 Ut := U_two.map (MulAut.conj t⁻¹).toMonoidHom

private theorem sx : Commute s x :=
  ((Commute.refl a).pow_left 2).mul_right (a_square_comm_b.pow_right 2)
private theorem comm_ES : ES.Pairwise Commute := by
  intro y hy z hz _
  simp only [ES,Set.mem_insert_iff,Set.mem_singleton_iff] at hy hz
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact Commute.refl _
  · exact sx
  · exact sx.symm
  · exact Commute.refl _
private theorem pow_ES : ∀ y ∈ ES, y^(2^2)=1 := by
  intro y hy
  rcases hy with rfl | hy
  · have h := s_square
    simp only [show (2^2:ℕ)=2*2 by decide,pow_mul,h,one_pow]
  · rw [Set.mem_singleton_iff.mp hy]
    exact ab_two_four

private theorem d_conj_a : d*a*d⁻¹=a⁻¹ := by
  have h : a*(d*a*d)=1 := by simpa only [pow_two,mul_assoc] using ad_square
  rw [d_inv]
  exact mul_eq_one_iff_eq_inv'.mp h
private theorem d_conj_s : d*s*d⁻¹=s := by
  change d*(a^2)*d⁻¹=a^2
  have h : MulAut.conj d (a^2)=(a⁻¹)^2 := by rw [map_pow]; rw [MulAut.conj_apply,d_conj_a]
  have hsi : (a^2)⁻¹=a^2 := s_inv
  simpa only [MulAut.conj_apply,inv_pow,hsi] using h
private theorem d_conj_b : d*b*d⁻¹=b := by
  rw [b_comm_d.symm.eq,mul_assoc,mul_inv_cancel,mul_one]
private theorem d_conj_x : d*x*d⁻¹=s*x := by
  have hai : a⁻¹=s*a := inv_eq_iff_mul_eq_one.mpr (by
    change a*(a^2*a)=1
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using a_four)
  calc
    d*x*d⁻¹=(MulAut.conj d) (a*b^2) := rfl
    _=(d*a*d⁻¹)*(d*b*d⁻¹)^2 := by rw [map_mul,map_pow]; rfl
    _=a⁻¹*b^2 := by rw [d_conj_a,d_conj_b]
    _=s*x := by rw [hai]; exact mul_assoc _ _ _
private theorem d_normalizes : ∀ y ∈ ES, d*y*d⁻¹ ∈ Subgroup.closure ES := by
  have hs : s ∈ Subgroup.closure ES := Subgroup.subset_closure (by simp [ES])
  have hx : x ∈ Subgroup.closure ES := Subgroup.subset_closure (by simp [ES])
  intro y hy
  rcases hy with rfl | hy
  · rw [d_conj_s]
    exact hs
  · rw [Set.mem_singleton_iff.mp hy,d_conj_x]
    exact (Subgroup.closure ES).mul_mem hs hx

theorem V_two [Finite G] : IsPGroup 2 V :=
  TwoGroupClosureTools.extend_by_involution d ES 2 d_square comm_ES pow_ES d_normalizes

/-- The conjugate square and the original square recover the odd generator;
this is literal presentation algebra, not a membership assumption. -/
theorem recover_t : ((t⁻¹*s*t)*s)^2=t := by
  let α := MulAut.conj a⁻¹
  have hα : α t=(t^2)⁻¹ := by simpa [α,MulAut.conj_apply] using t_conjugate
  have hαα : α (α t)=t^4 := by
    calc
      α (α t)=α ((t^2)⁻¹) := congrArg α hα
      _=((α t)^2)⁻¹ := by rw [map_inv,map_pow]
      _=(((t^2)⁻¹)^2)⁻¹ := by rw [hα]
      _=t^4 := by rw [inv_pow,inv_inv,←pow_mul]
  have hsconj : s⁻¹*t*s=t^4 := by
    calc
      s⁻¹*t*s=a⁻¹*(a⁻¹*t*a)*a := by dsimp only [s]; simp only [pow_two]; group
      _=α (α t) := by simp only [α,MulAut.conj_apply,inv_inv]
      _=t^4 := hαα
  rw [s_inv] at hsconj
  have hw : (t⁻¹*s*t)*s=t^3 := by
    calc
      (t⁻¹*s*t)*s=t⁻¹*(s*t*s) := by group
      _=t⁻¹*t^4 := by rw [hsconj]
      _=t⁻¹*(t*t^3) := by rw [pow_succ']
      _=t^3 := by group
  rw [hw,←pow_mul]
  change t^6=t
  rw [show (6:ℕ)=5+1 by decide,pow_succ,t_five,one_mul]

theorem sup_eq_top : V ⊔ Ut = ⊤ := by
  let J : Subgroup G := V ⊔ Ut
  have hV : V ≤ J := le_sup_left
  have hUt : Ut ≤ J := le_sup_right
  have hES : Subgroup.closure ES ≤ V := le_sup_right
  have hdV : Subgroup.zpowers d ≤ V := le_sup_left
  have hs : s ∈ J := hV (hES (Subgroup.subset_closure (by simp [ES])))
  have hx : x ∈ J := hV (hES (Subgroup.subset_closure (by simp [ES])))
  have hd : d ∈ J := hV (hdV (Subgroup.mem_zpowers d))
  have haU : a ∈ U := Subgroup.subset_closure (by simp [US])
  have hcU : c ∈ U := Subgroup.subset_closure (by simp [US])
  have hsU : s ∈ U := U.pow_mem haU 2
  have hsT : t⁻¹*s*t ∈ J := hUt (show t⁻¹*s*t ∈ Ut from
    ⟨s,hsU,by simp [MulAut.conj_apply]⟩)
  have ht : t ∈ J := by
    have h := J.pow_mem (J.mul_mem hsT hs) 2
    rwa [recover_t] at h
  have haT : t⁻¹*a*t ∈ J := hUt (show t⁻¹*a*t ∈ Ut from
    ⟨a,haU,by simp [MulAut.conj_apply]⟩)
  have hcT : t⁻¹*c*t ∈ J := hUt (show t⁻¹*c*t ∈ Ut from
    ⟨c,hcU,by simp [MulAut.conj_apply]⟩)
  have ha : a ∈ J := by
    have h := J.mul_mem (J.mul_mem ht haT) (J.inv_mem ht)
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one,inv_mul_cancel_left,mul_inv_cancel_left] using h
  have hc : c ∈ J := by
    have h := J.mul_mem (J.mul_mem ht hcT) (J.inv_mem ht)
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one,inv_mul_cancel_left,mul_inv_cancel_left] using h
  have hb2 : b^2 ∈ J := by
    have h := J.mul_mem (J.inv_mem ha) hx
    simpa only [x,inv_mul_cancel_left] using h
  have hb : b ∈ J := by
    have h := J.pow_mem hb2 4
    have hp : (b^2)^4=b := by
      rw [←pow_mul]
      change b^8=b
      rw [show (8:ℕ)=7+1 by decide,pow_succ,b_seven,one_mul]
    rwa [hp] at h
  apply top_unique
  rw [←generates]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact ht
end SymmetricSubgroupAsymptotics.HNTwoSubgroups
