import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictFixedOmega
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Abelianization.Defs

/-! The strict natural descent lands in SPECIAL orthogonal matrices: the
independent elementary group is a derived image, so every character, including
determinant after coordinate conjugation, vanishes on it. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictFixedSpecial
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin CFSG.Assembly.LowTwoRank
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDSpinElementaryImage
open CFSGOrthogonalDNaturalStrictFixedOmega
variable {m : ℕ} (hn : 4 ≤ m+1) {L : Type} [Field L] (theta : L →+* L)
    (S : Subfield L) (hS : ∀ x, x ∈ S ↔ theta x = x)
    (omega : L) (hne : omega ≠ theta omega) (hcycle : theta (theta omega) = omega)

theorem descent_det (g : strict hn theta) :
    ((descent hn theta S hS omega hne hcycle g : GL (MI m) S) :
      Matrix (MI m) (MI m) S).det = 1 := by
  let d : GL (DI (m+1)) L →* Lˣ :=
    Matrix.GeneralLinearGroup.det.comp (conjGL (phi omega (theta omega) hne))
  have hg : g.val ∈ commutator (GL (DI (m+1)) L) := by
    have h := g.property.1
    rw [elementary_eq_derived_spin_image (m+1) hn L] at h
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top h
  have hk := Abelianization.commutator_subset_ker d hg
  rw [MonoidHom.mem_ker] at hk
  have hv : ((conjGL (phi omega (theta omega) hne) g.val : GL (MI m) L) :
      Matrix (MI m) (MI m) L).det = 1 := congrArg (fun u : Lˣ => (u : L)) hk
  have hm := congrArg (fun A : GL (MI m) L => (A : Matrix (MI m) (MI m) L).det)
    (map_descent hn theta S hS omega hne hcycle g)
  change (((descent hn theta S hS omega hne hcycle g : GL (MI m) S) :
    Matrix (MI m) (MI m) S).map S.subtype).det = _ at hm
  have hd : S.subtype
      (((descent hn theta S hS omega hne hcycle g : GL (MI m) S) :
        Matrix (MI m) (MI m) S).det) =
      ((((descent hn theta S hS omega hne hcycle g : GL (MI m) S) :
        Matrix (MI m) (MI m) S).map S.subtype).det) := by
    simpa only [RingHom.mapMatrix_apply] using
      (S.subtype.map_det (((descent hn theta S hS omega hne hcycle g :
        GL (MI m) S) : Matrix (MI m) (MI m) S)))
  apply S.subtype_injective
  exact hd.trans (hm.trans hv)

theorem descent_linear_det (g : strict hn theta) :
    LinearEquiv.det (toLinEquiv (MI m) S (descent hn theta S hS omega hne hcycle g)) = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (Matrix.toLin' (((descent hn theta S hS omega hne hcycle g :
    GL (MI m) S) : Matrix (MI m) (MI m) S))) = 1
  rw [LinearMap.det_toLin']
  exact descent_det hn theta S hS omega hne hcycle g

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictFixedSpecial
