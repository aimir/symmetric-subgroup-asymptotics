import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoBinaryRecoveryWords
import SymmetricSubgroupAsymptotics.GroupTheory.SylowTwoNormalizerOfOddOrderSolvability
import SymmetricSubgroupAsymptotics.GroupTheory.InvertingBinaryCyclicJoin

/-! A binary Sylow-pair construction from a literal recovery word, proved
on an abstract finite group so word cancellation never unfolds matrix data. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRecoverySylowPair
open CFSGReduction CFSGJankoTwoBinaryRecoveryWords

theorem goodSylowPrime {G : Type} [Group G] [Finite G]
    (hodd : SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability)
    (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 3 = 1)
    (hrotation : (a * (b⁻¹ * a * b)) ^ 12 = 1)
    (hrecovery : node034 a b = b)
    (hgenerated : Subgroup.closure ({a, b} : Set G) = ⊤) : GoodSylowPrime G 2 := by
  have hbi : b⁻¹=b*b := inv_eq_of_mul_eq_one_right (by
    calc
      b*(b*b)=b^3 := by simp only [pow_succ,pow_zero]; group
      _=1 := hb)
  let t : G := b⁻¹*a*b
  let r : G := a*t
  let z : G := r^3
  let v : G := b⁻¹*z*b
  have ht : t^2=1 := by
    calc
      t^2=b⁻¹*a^2*b := by dsimp [t]; simp only [pow_two]; group
      _=1 := by rw [ha,mul_one,inv_mul_cancel]
  have hr : r^12=1 := hrotation
  let U : Subgroup G := Subgroup.zpowers a ⊔ Subgroup.zpowers z
  let V : Subgroup G := U.map (MulAut.conj b⁻¹).toMonoidHom
  have hU : IsPGroup 2 U := InvertingBinaryCyclicJoin.involution_rotation_binary a t ha ht hr
  have hV : IsPGroup 2 V := hU.map (MulAut.conj b⁻¹).toMonoidHom
  let J : Subgroup G := U ⊔ V
  have hma : a∈J := Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers a))
  have hmz : z∈J := Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
  have hmt : t∈J := by
    apply Subgroup.mem_sup_right
    refine ⟨a,Subgroup.mem_sup_left (Subgroup.mem_zpowers a),?_⟩
    change b⁻¹*a*(b⁻¹)⁻¹=t
    rw [inv_inv]
  have hmv : v∈J := by
    apply Subgroup.mem_sup_right
    refine ⟨z,Subgroup.mem_sup_right (Subgroup.mem_zpowers z),?_⟩
    change b⁻¹*z*(b⁻¹)⁻¹=v
    rw [inv_inv]
  have hn5 : node005 a b=t := by
    change (b*b*a)*b=b⁻¹*a*b
    rw [hbi]
  have hn8 : node008 a b=z := by
    change (a*(b*b*a*b))*(a*(b*b*a*b))*(a*(b*b*a*b))=r^3
    simp only [r,t,hbi,pow_succ,pow_zero,one_mul]
  have hn10 : node010 a b=z^3 := by
    change (node008 a b*node008 a b)*node008 a b=z^3
    rw [hn8]
    simp only [pow_succ,pow_zero,one_mul]
  have hn12 : node012 a b=v := by
    change (b*b*node008 a b)*b=v
    rw [hn8]
    simp only [v,hbi]
  have hn14 : node014 a b=v^3 := by
    change (node012 a b*node012 a b)*node012 a b=v^3
    rw [hn12]
    simp only [pow_succ,pow_zero,one_mul]
  have hm5 : node005 a b∈J := hn5.symm ▸ hmt
  have hm8 : node008 a b∈J := hn8.symm ▸ hmz
  have hm10 : node010 a b∈J := hn10.symm ▸ J.pow_mem hmz 3
  have hm12 : node012 a b∈J := hn12.symm ▸ hmv
  have hm14 : node014 a b∈J := hn14.symm ▸ J.pow_mem hmv 3
  have hm15 : node015 a b∈J := J.mul_mem J.one_mem hm5
  have hm16 : node016 a b∈J := J.mul_mem hm15 hm12
  have hm17 : node017 a b∈J := J.mul_mem hm16 hm12
  have hm18 : node018 a b∈J := J.mul_mem hm17 hm12
  have hm19 : node019 a b∈J := J.mul_mem hm18 hma
  have hm20 : node020 a b∈J := J.mul_mem hm19 hm8
  have hm21 : node021 a b∈J := J.mul_mem hm20 hm5
  have hm22 : node022 a b∈J := J.mul_mem hm21 hm12
  have hm23 : node023 a b∈J := J.mul_mem hm22 hma
  have hm24 : node024 a b∈J := J.mul_mem hm23 hm8
  have hm25 : node025 a b∈J := J.mul_mem hm24 hm8
  have hm26 : node026 a b∈J := J.mul_mem hm25 hm8
  have hm27 : node027 a b∈J := J.mul_mem hm26 hm14
  have hm28 : node028 a b∈J := J.mul_mem hm27 hm14
  have hm29 : node029 a b∈J := J.mul_mem hm28 hm14
  have hm30 : node030 a b∈J := J.mul_mem hm29 hm10
  have hm31 : node031 a b∈J := J.mul_mem hm30 hma
  have hm32 : node032 a b∈J := J.mul_mem hm31 hm14
  have hm33 : node033 a b∈J := J.mul_mem hm32 hm5
  have hm34 : node034 a b∈J := J.mul_mem hm33 hm10
  have hmb : b∈J := hrecovery ▸ hm34
  have hjoin : U ⊔ V = ⊤ := by
    have hab : Subgroup.closure ({a, b} : Set G) ≤ J := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      change x = a ∨ x = b at hx
      rcases hx with rfl | rfl
      · exact hma
      · exact hmb
    rw [hgenerated] at hab
    exact top_unique hab
  exact SylowTwoNormalizerOfOddOrderSolvability.goodSylowTwo_of_two_binary_subgroups
    hodd U V hU hV hjoin

end SymmetricSubgroupAsymptotics.BinaryRecoverySylowPair
