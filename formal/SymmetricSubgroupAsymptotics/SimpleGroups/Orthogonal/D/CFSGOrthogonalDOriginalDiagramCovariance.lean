import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDForkMatrixCovariance
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalFieldCovariance
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreForkDiagram
import Mathlib.Algebra.Group.Units.Equiv

/-! The independent terminal coordinate automorphism restricts to the
actual natural elementary subgroup and its own full-centre quotient.
The original D equivalence commutes with that automorphism because its
literal signed-root parameters agree and those roots generate the source.
No fixed-subgroup/derived comparison or recognition input is asserted. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalDiagramCovariance
open CFSG.Models.Chevalley CFSGSerreModelRootGeneration CFSGSerreDiagram
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDForkMatrixCovariance
open CFSGOrthogonalDOriginalFieldCovariance CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields
variable (K : Type) [Field K] (s : ℕ)
local notation "r" => s+4

def forkUnitAut : MulAut ((Mat K r)ˣ) :=
  Units.mapEquiv (forkRingEquiv r (by omega) K).toMulEquiv

theorem forkUnitAut_root (negative : Bool) (i : Fin r) (t : K) :
    forkUnitAut K s (rootTransvection K r negative i t) =
      rootTransvection K r negative (CFSG.Models.dTwist i) t := by
  apply Units.ext
  ext x y
  exact (rootTransvection_fork r (by omega) K negative i t x y).symm

theorem elementary_fork_map :
    (elementaryRootGroup K r).map (forkUnitAut K s).toMonoidHom = elementaryRootGroup K r := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro u ⟨negative,i,t,rfl⟩
    change forkUnitAut K s (rootTransvection K r negative i t) ∈ elementaryRootGroup K r
    rw [forkUnitAut_root]
    exact rootTransvection_mem K r negative (CFSG.Models.dTwist i) t
  · apply (Subgroup.closure_le _).mpr
    rintro u ⟨negative,i,t,rfl⟩
    refine ⟨rootTransvection K r negative (CFSG.Models.dTwist i) t,
      rootTransvection_mem K r negative _ t,?_⟩
    change forkUnitAut K s (rootTransvection K r negative (CFSG.Models.dTwist i) t) = _
    rw [forkUnitAut_root, dTwist_involutive r i]

def elementaryForkAut : MulAut (elementaryRootGroup K r) :=
  ((forkUnitAut K s).subgroupMap (elementaryRootGroup K r)).trans
    (MulEquiv.subgroupCongr (elementary_fork_map K s))

theorem elementaryForkAut_val (g : elementaryRootGroup K r) :
    (elementaryForkAut K s g).val = forkUnitAut K s g.val := rfl

theorem elementaryForkAut_root (negative : Bool) (i : Fin r) (t : K) :
    elementaryForkAut K s (CFSGOrthogonalDBinaryElements.rootElement K r negative i t) =
      CFSGOrthogonalDBinaryElements.rootElement K r negative (CFSG.Models.dTwist i) t := by
  apply Subtype.ext
  rw [elementaryForkAut_val]
  exact forkUnitAut_root K s negative i t

/-- Full-centre transport uses the independent natural matrix automorphism. -/
def projectiveForkAut : MulAut (elementaryProjective K r) :=
  CFSGCenterQuotientEquiv.equiv (elementaryForkAut K s)

theorem projectiveForkAut_root (negative : Bool) (i : Fin r) (t : K) :
    projectiveForkAut K s (matrixRoot K s negative i t) =
      matrixRoot K s negative (CFSG.Models.dTwist i) t := by
  change QuotientGroup.mk' (Subgroup.center (elementaryRootGroup K r))
      (elementaryForkAut K s (CFSGOrthogonalDBinaryElements.rootElement K r negative i t)) = _
  rw [elementaryForkAut_root]
  rfl

def sourceDiagramAut : MulAut (Model (CartanMatrix.D r) K) := dDiagramAutomorphism r K

theorem sourceDiagramAut_root (negative : Bool) (i : Fin r) (t : K) :
    sourceDiagramAut K s (modelRoot (CartanMatrix.D r) K negative i t) =
      modelRoot (CartanMatrix.D r) K negative (CFSG.Models.dTwist i) t := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  have h := conjugate_isRootElement (CartanMatrix.D r) K (dPermutation r) (d_preserves r)
    negative i t (CFSGSerreLocalNilpotence.rootEquiv (CartanMatrix.D r) K negative i t)
    (CFSGSerreLocalNilpotence.rootEquiv_isRootElement (CartanMatrix.D r) K negative i t)
  exact h.trans (CFSGSerreLocalNilpotence.rootEquiv_isRootElement
    (CartanMatrix.D r) K negative (CFSG.Models.dTwist i) t).symm

/-- Covariance on the entire original group, not just its projective image. -/
theorem sourceEquiv_diagram (g : Model (CartanMatrix.D r) K) :
    projectiveForkAut K s (sourceEquivElementaryProjective K s g) =
      sourceEquivElementaryProjective K s (sourceDiagramAut K s g) := by
  let f := (projectiveForkAut K s).toMonoidHom.comp
    (sourceEquivElementaryProjective K s).toMonoidHom
  let h := (sourceEquivElementaryProjective K s).toMonoidHom.comp
    (sourceDiagramAut K s).toMonoidHom
  have he : f = h := by
    apply MonoidHom.eq_of_eqOn_dense (rootSet_generate (CartanMatrix.D r) K)
    rintro _ ⟨negative,i,t,rfl⟩
    change projectiveForkAut K s
        (sourceEquivElementaryProjective K s (modelRoot _ K negative i t)) =
      sourceEquivElementaryProjective K s (sourceDiagramAut K s (modelRoot _ K negative i t))
    rw [sourceDiagramAut_root,sourceEquiv_root,sourceEquiv_root,projectiveForkAut_root]
  exact DFunLike.congr_fun he g

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDOriginalDiagramCovariance
