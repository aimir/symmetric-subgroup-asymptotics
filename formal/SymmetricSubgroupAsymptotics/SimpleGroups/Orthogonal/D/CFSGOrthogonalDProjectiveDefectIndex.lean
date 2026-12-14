import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGProjectiveFixedCentralDefect
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDCenterCardinality
import Mathlib.GroupTheory.Index

/-! The first finite-index bound in projective twisted-D descent is actual:
the quotient of projectively fixed natural lifts by strictly fixed lifts has
order at most two, using the proved centre of the SAME natural elementary group. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveDefectIndex
open CFSGOrthogonalDSerreMatrices CFSGProjectiveFixedCentralDefect
variable (K : Type) [Field K] [Finite K] (s : ℕ)
    (phi : MulAut (elementaryRootGroup K (s+4)))

theorem delta_kernel_iff (g : lifts phi) :
    g ∈ (delta phi).ker ↔ phi (g : elementaryRootGroup K (s+4)) = g := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have h' : (g : elementaryRootGroup K (s+4))⁻¹ * phi g = 1 := congrArg Subtype.val h
    have he : (g : elementaryRootGroup K (s+4)) = phi g := inv_mul_eq_one.mp h'
    exact he.symm
  · intro h
    apply Subtype.ext
    change (g : elementaryRootGroup K (s+4))⁻¹ * phi g = 1
    rw [h, inv_mul_cancel]

theorem strict_fixed_index_le_two : (delta phi).ker.index ≤ 2 := by
  rw [Subgroup.index_ker]
  exact (Nat.card_le_card_of_injective
    ((delta phi).range.subtype) Subtype.val_injective).trans
    (CFSGOrthogonalDCenterCardinality.center_card_le_two K s)

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveDefectIndex
