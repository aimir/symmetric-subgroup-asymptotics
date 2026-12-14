import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictKernel
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictFixedIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.CFSGSmallIndexDerivedComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGProjectiveFixedQuotient

/-! Exact projectively-fixed derived/full-centre comparison in odd
characteristic, using both ACTUAL geometric index bounds. Perfectness comes
only from the actual nonsplit Omega image, never the historical source. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveFixedOmegaOdd
open TauCeti
open CFSG.LieType.Universal.Spin CFSG.Assembly.LowTwoRank
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDNaturalStrictKernel
open CFSGOrthogonalDNaturalStrictFixedOmega CFSGOrthogonalDNaturalStrictFixedIndex
open CFSGOrthogonalDProjectiveDefectIndex CFSGProjectiveFixedCentralDefect
open CFSGSmallIndexDerivedComparison CFSGProjectiveFixedQuotient
variable (L : Type) [Field L] [Finite L] (s : ℕ) (theta : L ≃+* L)
    (S : Subfield L) [Finite S] (hS : ∀ x, x ∈ S ↔ theta x = x)
    (omega : L) (hne : omega ≠ theta omega) (hcycle : theta (theta omega) = omega)

def kernelDescent : ((delta (elementaryAut L s theta)).ker) →* GL (MI (s+3)) S :=
  (descent (by omega : 4 ≤ (s+3)+1) theta.toRingHom S hS omega hne hcycle).comp
    (strictKernelEquiv L s theta).symm.toMonoidHom

theorem kernelDescent_injective : Function.Injective (kernelDescent L s theta S hS omega hne hcycle) :=
  (descent_injective (by omega : 4 ≤ (s+3)+1) theta.toRingHom S hS omega hne hcycle).comp
    (strictKernelEquiv L s theta).symm.injective

theorem kernelDescent_derived_range :
    ⁅(kernelDescent L s theta S hS omega hne hcycle).range,
      (kernelDescent L s theta S hS omega hne hcycle).range⁆ = (StatedOmega (StatedQuadMinus (s+4) S (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) := by
  have hr : (kernelDescent L s theta S hS omega hne hcycle).range =
      (descent (by omega : 4 ≤ (s+3)+1) theta.toRingHom S hS omega hne hcycle).range := by
    rw [kernelDescent, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (strictKernelEquiv L s theta).symm.surjective, Subgroup.map_top]
  rw [hr]
  exact commutator_descent_range (by omega : 4 ≤ (s+3)+1) theta.toRingHom S hS omega hne hcycle

def kernelDerivedEquivOmega : commutator ((delta (elementaryAut L s theta)).ker) ≃* (StatedOmega (StatedQuadMinus (s+4) S (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) :=
  ((commutator ((delta (elementaryAut L s theta)).ker)).equivMapOfInjective (kernelDescent L s theta S hS omega hne hcycle)
    (kernelDescent_injective L s theta S hS omega hne hcycle)).trans
    (MulEquiv.subgroupCongr (by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, kernelDescent_derived_range]))

private def kernelDerivedInLifts : commutator ((delta (elementaryAut L s theta)).ker) ≃* (⁅((delta (elementaryAut L s theta)).ker),((delta (elementaryAut L s theta)).ker)⁆ : Subgroup (lifts (elementaryAut L s theta))) :=
  ((commutator ((delta (elementaryAut L s theta)).ker)).equivMapOfInjective ((delta (elementaryAut L s theta)).ker).subtype ((delta (elementaryAut L s theta)).ker).subtype_injective).trans
    (MulEquiv.subgroupCongr (Subgroup.map_subtype_commutator ((delta (elementaryAut L s theta)).ker)))

include hS hne hcycle in
theorem derived_lifts_eq (hodd : ringChar S ≠ 2) : commutator (lifts (elementaryAut L s theta)) = (⁅((delta (elementaryAut L s theta)).ker),((delta (elementaryAut L s theta)).ker)⁆ : Subgroup (lifts (elementaryAut L s theta))) := by
  letI : Group.IsPerfect (StatedOmega (StatedQuadMinus (s+4) S (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) := isPerfect_statedOmega_quadMinus (K := S) (n := s+4) (by omega)
    (coef_irreducible theta.toRingHom S hS hcycle hne)
  letI : Group.IsPerfect (commutator ((delta (elementaryAut L s theta)).ker)) := Group.IsPerfect.ofSurjective
    (f := (kernelDerivedEquivOmega L s theta S hS omega hne hcycle).symm.toMonoidHom)
    (kernelDerivedEquivOmega L s theta S hS omega hne hcycle).symm.surjective
  letI : Group.IsPerfect (⁅((delta (elementaryAut L s theta)).ker),((delta (elementaryAut L s theta)).ker)⁆ : Subgroup (lifts (elementaryAut L s theta))) := Group.IsPerfect.ofSurjective
    (f := (kernelDerivedInLifts L s theta).toMonoidHom) (kernelDerivedInLifts L s theta).surjective
  have hindex : (commutator ((delta (elementaryAut L s theta)).ker)).index ≤ 2 := by
    let e := strictKernelEquiv L s theta
    have hmap : (commutator (strict (by omega : 4 ≤ (s+3)+1) theta.toRingHom)).map e.toMonoidHom = commutator ((delta (elementaryAut L s theta)).ker) := by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr e.surjective, commutator_def]
    have hindexmap :
        ((commutator (strict (by omega : 4 ≤ (s+3)+1) theta.toRingHom)).map
          e.toMonoidHom).index =
        (commutator (strict (by omega : 4 ≤ (s+3)+1) theta.toRingHom)).index :=
      Subgroup.index_map_eq _ (f := e.toMonoidHom) e.surjective (by
        rw [e.toMonoidHom.ker_eq_bot e.injective]
        exact bot_le)
    rw [← hmap, hindexmap]
    exact strict_commutator_index_le_two (by omega : 4 ≤ (s+3)+1)
      theta.toRingHom S hS omega hne hcycle hodd
  have hrel : (⁅((delta (elementaryAut L s theta)).ker),((delta (elementaryAut L s theta)).ker)⁆ : Subgroup (lifts (elementaryAut L s theta))).relIndex ((delta (elementaryAut L s theta)).ker) ≤ 2 := by
    have h := Subgroup.relIndex_map_map_of_injective (commutator ((delta (elementaryAut L s theta)).ker)) ⊤ ((delta (elementaryAut L s theta)).ker).subtype_injective
    rw [Subgroup.map_subtype_commutator, Subgroup.map_top, Subgroup.range_subtype,
      Subgroup.relIndex_top_right] at h
    rw [h]
    exact hindex
  exact commutator_eq_of_two_steps (⁅((delta (elementaryAut L s theta)).ker),((delta (elementaryAut L s theta)).ker)⁆ : Subgroup (lifts (elementaryAut L s theta))) ((delta (elementaryAut L s theta)).ker) (Subgroup.commutator_le_left _ _) hrel
    (strict_fixed_index_le_two L s (elementaryAut L s theta))

def liftsDerivedEquivOmega (hodd : ringChar S ≠ 2) : commutator (lifts (elementaryAut L s theta)) ≃* (StatedOmega (StatedQuadMinus (s+4) S (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) :=
  (MulEquiv.subgroupCongr (derived_lifts_eq L s theta S hS omega hne hcycle hodd)).trans
    ((kernelDerivedInLifts L s theta).symm.trans
      (kernelDerivedEquivOmega L s theta S hS omega hne hcycle))

/-- Full-centre quotient of the DERIVED PROJECTIVELY fixed natural group.
All quotient projection surjectivity and derived-image equalities are explicit. -/
def projectiveFixedDerivedCentralEquiv (hodd : ringChar S ≠ 2) :
    DerivedCentralQuotient (fixedClasses (elementaryAut L s theta)) ≃* StatedProj (StatedOmega (StatedQuadMinus (s+4) S (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) := by
  let e := liftsDerivedEquivOmega L s theta S hS omega hne hcycle hodd
  letI : Group.IsPerfect (StatedOmega (StatedQuadMinus (s+4) S (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) := isPerfect_statedOmega_quadMinus (K := S) (n := s+4) (by omega)
    (coef_irreducible theta.toRingHom S hS hcycle hne)
  letI : Group.IsPerfect (commutator (lifts (elementaryAut L s theta))) :=
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  letI : Group.IsPerfect (commutator (fixedClasses (elementaryAut L s theta))) :=
    Group.IsPerfect.ofSurjective (f := derivedProjection (elementaryAut L s theta)) (derivedProjection_surjective (elementaryAut L s theta))
  have hc : ⁅(projection (elementaryAut L s theta)).range,(projection (elementaryAut L s theta)).range⁆ = commutator (fixedClasses (elementaryAut L s theta)) := by
    rw [MonoidHom.range_eq_top.mpr (projection_surjective (elementaryAut L s theta)), commutator_def]
  have hp : ⁅commutator (fixedClasses (elementaryAut L s theta)),commutator (fixedClasses (elementaryAut L s theta))⁆ =
      commutator (fixedClasses (elementaryAut L s theta)) := Subgroup.commutator_eq_self
  let eqProj : DerivedCentralQuotient (lifts (elementaryAut L s theta)) ≃* DerivedCentralQuotient (fixedClasses (elementaryAut L s theta)) :=
    dcqEquivOfCentralKernel (projection (elementaryAut L s theta)) (projection_kernel_central (elementaryAut L s theta)) hc hp
  exact eqProj.symm.trans ((CFSGCenterQuotientEquiv.equiv e).trans
    (QuotientGroup.quotientMulEquivOfEq (center_statedOmega_quadMinus (by omega)
      (coef_irreducible theta.toRingHom S hS hcycle hne))))

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveFixedOmegaOdd
