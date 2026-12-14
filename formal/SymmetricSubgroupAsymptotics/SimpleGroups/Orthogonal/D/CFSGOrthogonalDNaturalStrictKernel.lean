import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalDiagramCovariance
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictFixedOmega
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDProjectiveDefectIndex

/-! Exact strict natural fixed group / central-defect-kernel identification.
The natural group remains independently defined by literal matrix operations. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictKernel
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDOriginalDiagramCovariance
open CFSGOrthogonalDElementaryFieldEquivalence CFSGOrthogonalDForkMatrixCovariance
open CFSGOrthogonalDNaturalFixedMatrixDescent CFSGOrthogonalDNaturalStrictFixedOmega
open CFSGProjectiveFixedCentralDefect CFSGOrthogonalDProjectiveDefectIndex
variable (L : Type) [Field L] [Finite L] (s : ℕ) (theta : L ≃+* L)

/-- Actual coefficient-field map then independent signed-coordinate fork. -/
def elementaryAut : MulAut (elementaryRootGroup L (s+4)) :=
  (elementaryEquiv theta (s+4)).trans (elementaryForkAut L s)

theorem elementaryAut_matrix (g : elementaryRootGroup L (s+4)) :
    ((elementaryAut L s theta g).val : Mat L (s+4)) =
      ((g.val : Mat L (s+4)).map theta.toRingHom).submatrix
        (fork (s+4) (by omega)) (fork (s+4) (by omega)) := rfl

theorem fork_eq_upstream : fork (s+4) (by omega) = tauM (s+3) := by
  unfold fork last tauM
  rfl

theorem elementaryAut_eq_iff_matrix_fixed (g : elementaryRootGroup L (s+4)) :
    elementaryAut L s theta g = g ↔ g.val ∈ fixedMatrices (s+3) L theta.toRingHom := by
  change elementaryAut L s theta g = g ↔ graphFieldHom (s+3) L theta.toRingHom g.val = g.val
  have he : ((graphFieldHom (s+3) L theta.toRingHom g.val : GL (DI (s+4)) L) :
      Mat L (s+4)) = ((elementaryAut L s theta g).val : Mat L (s+4)) := by
    rw [elementaryAut_matrix]
    simp only [graphFieldHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Equiv.coe_reindexGL, Equiv.symm_swap, fork_eq_upstream]
    rfl
  constructor
  · intro h
    apply Units.ext
    rw [he,h]
  · intro h
    apply Subtype.ext
    apply Units.ext
    rw [← he,h]

def strictKernelEquiv :
    strict (by omega : 4 ≤ (s+3)+1) theta.toRingHom ≃*
      (delta (elementaryAut L s theta)).ker where
  toFun w := by
    let g : elementaryRootGroup L (s+4) := ⟨w.val,w.property.1⟩
    have hg : elementaryAut L s theta g = g :=
      (elementaryAut_eq_iff_matrix_fixed L s theta g).mpr w.property.2
    let z : lifts (elementaryAut L s theta) := ⟨g,by
      change (QuotientGroup.mk' (Subgroup.center (elementaryRootGroup L (s+4))))
        (elementaryAut L s theta g) = _
      rw [hg]⟩
    exact ⟨z,(delta_kernel_iff L s (elementaryAut L s theta) z).mpr hg⟩
  invFun z := ⟨z.val.val.val,z.val.val.property,
    (elementaryAut_eq_iff_matrix_fixed L s theta z.val.val).mp
      ((delta_kernel_iff L s (elementaryAut L s theta) z.val).mp z.property)⟩
  left_inv w := Subtype.ext rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Normality of the actual strict fixed group inside all projectively fixed
lifts follows from its explicit identification as the defect homomorphism kernel. -/
theorem strict_kernel_normal : ((delta (elementaryAut L s theta)).ker).Normal := inferInstance

theorem strict_derived_normal :
    ⁅(delta (elementaryAut L s theta)).ker,(delta (elementaryAut L s theta)).ker⁆.Normal :=
  inferInstance

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictKernel
