module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCompositionLengthCardinality
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGNormalSubgroupSimpleProduct
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Composition-chain bounds across an actual homomorphism with a
semisimple kernel. Every strict step changes either the literal kernel
intersection or the literal quotient image; neither is replaced by a
specially chosen composition series. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGCompositionExtension
open CFSGCompositionLengthCardinality
variable {G Q : Type} [Group G] [Group Q] (f : G →* Q)

theorem eq_of_kernel_intersection_and_image {H K : Subgroup G} (hle : H ≤ K)
    (hk : H.subgroupOf f.ker = K.subgroupOf f.ker) (hi : H.map f = K.map f) : H = K := by
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy, he⟩ := show f x ∈ H.map f by rw [hi]; exact ⟨x, hx, rfl⟩
  have hz : x * y⁻¹ ∈ f.ker := by simp only [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have hzk : (⟨x * y⁻¹, hz⟩ : f.ker) ∈ K.subgroupOf f.ker := K.mul_mem hx (K.inv_mem (hle hy))
  rw [← hk] at hzk
  change x * y⁻¹ ∈ H at hzk
  simpa only [inv_mul_cancel_right] using! H.mul_mem hzk hy

theorem strict_step_dichotomy {H K : Subgroup G} (h : H < K) :
    H.subgroupOf f.ker < K.subgroupOf f.ker ∨ H.map f < K.map f := by
  by_cases hk : H.subgroupOf f.ker = K.subgroupOf f.ker
  · right
    exact lt_of_le_of_ne (Subgroup.map_mono h.le)
      (fun hi => h.ne (eq_of_kernel_intersection_and_image f h.le hk hi))
  · exact Or.inl (lt_of_le_of_ne (Subgroup.subgroupOf_mono _ h.le) hk)

variable {I : Type} [Fintype I] [DecidableEq I]
    (S : I → Type) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (hn : ∀ i, ¬ IsMulCommutative (S i)) (e : f.ker ≃* ∀ i, S i)

def kernelCoordinates (H : Subgroup G) : Subgroup (∀ i, S i) :=
  (H.subgroupOf f.ker).map e.toMonoidHom

omit [Fintype I] [DecidableEq I] [∀ i, IsSimpleGroup (S i)] in
theorem kernelCoordinates_mono {H K : Subgroup G} (h : H ≤ K) :
    kernelCoordinates f S e H ≤ kernelCoordinates f S e K :=
  Subgroup.map_mono (Subgroup.subgroupOf_mono _ h)

omit [Fintype I] [DecidableEq I] [∀ i, IsSimpleGroup (S i)] in
theorem kernelCoordinates_subnormal (H : Subgroup G) (hH : H.IsSubnormal) :
    (kernelCoordinates f S e H).IsSubnormal :=
  hH.subgroupOf.map e.surjective

end SymmetricSubgroupAsymptotics.CFSGCompositionExtension
