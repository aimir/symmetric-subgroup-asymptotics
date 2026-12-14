import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.CentralKernelDerivedFullCenterEquivalence
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Small normal kernels in a perfect source. The order-three argument is
extracted from the proved upstream GoldschmidtFamJ4M2Hat lemma; no CFSG
or recognition hypothesis is introduced. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PerfectSmallNormalCenter
variable {X : Type*} [Group X]

theorem normal_cyclic_le_center (hperf : commutator X = ⊤)
    (W : Subgroup X) [W.Normal] [IsCyclic W] : W ≤ Subgroup.center X := by
  have hcomm : ∀ f g : MulAut W, f * g = g * f := fun f g =>
    (IsCyclic.mulAutMulEquiv W).injective (by simp only [map_mul, mul_comm])
  let φ : X →* MulAut W := MulAut.conjNormal
  have hker : commutator X ≤ φ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm _ _
  intro w hw
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ φ.ker := hker (by rw [hperf]; exact Subgroup.mem_top g)
  rw [MonoidHom.mem_ker] at hg
  have h1 : g * w * g⁻¹ = w := by
    have := congrArg (fun f : MulAut W => ((f ⟨w, hw⟩ : W) : X)) hg
    simpa [φ, MulAut.conjNormal_apply] using this
  calc g * w = g * w * g⁻¹ * g := by group
       _ = w * g := by rw [h1]

theorem normal_three_le_center (hperf : commutator X = ⊤)
    (W : Subgroup X) [W.Normal] (hW : Nat.card W = 3) : W ≤ Subgroup.center X := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : IsCyclic W := isCyclic_of_prime_card hW
  exact normal_cyclic_le_center hperf W

theorem normal_card_le_three [Group.IsPerfect X]
    (W : Subgroup X) [W.Normal] [Finite W] (hW : Nat.card W ≤ 3) :
    W ≤ Subgroup.center X := by
  have hp : 0 < Nat.card W := Nat.card_pos
  have hc : Nat.card W = 1 ∨ Nat.card W = 2 ∨ Nat.card W = 3 := by omega
  rcases hc with h | h | h
  · have hsub : Subsingleton W := (Nat.card_eq_one_iff_unique.mp h).1
    intro w hw
    have he : (⟨w, hw⟩ : W) = 1 := @Subsingleton.elim W hsub _ _
    have hw1 : w = 1 := congrArg Subtype.val he
    rw [hw1]
    exact Subgroup.one_mem _
  · exact CentralKernelDerivedFullCenterEquivalence.normal_two_le_center W h
  · exact normal_three_le_center Group.IsPerfect.commutator_eq_top W h
end SymmetricSubgroupAsymptotics.PerfectSmallNormalCenter
