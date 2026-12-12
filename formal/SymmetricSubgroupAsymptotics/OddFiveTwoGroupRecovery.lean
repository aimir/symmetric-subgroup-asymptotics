import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.OddFiveTwoGroupRecovery

/-- A fourth-order element acting by minus-two on an order-five element
allows that odd element to be recovered from two conjugate square involutions. -/
theorem recover {G : Type*} [Group G] (a t : G)
    (ha : a^4=1) (ht : t^5=1) (hconj : a⁻¹*t*a=(t^2)⁻¹) :
    ((t⁻¹*(a^2)*t)*(a^2))^2=t := by
  let s : G := a^2
  have hs : s^2=1 := by
    change (a^2)^2=1
    simpa only [←pow_mul] using ha
  have hsi : s⁻¹=s := inv_eq_iff_mul_eq_one.mpr (by simpa [pow_two] using hs)
  change ((t⁻¹*s*t)*s)^2=t
  let α := MulAut.conj a⁻¹
  have hα : α t=(t^2)⁻¹ := by simpa [α,MulAut.conj_apply] using hconj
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
  rw [hsi] at hsconj
  have hw : (t⁻¹*s*t)*s=t^3 := by
    calc
      (t⁻¹*s*t)*s=t⁻¹*(s*t*s) := by group
      _=t⁻¹*t^4 := by rw [hsconj]
      _=t⁻¹*(t*t^3) := by rw [pow_succ']
      _=t^3 := by group
  rw [hw,←pow_mul]
  change t^6=t
  rw [show (6:ℕ)=5+1 by decide,pow_succ,ht,one_mul]

end SymmetricSubgroupAsymptotics.OddFiveTwoGroupRecovery
