import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryNaturalPerfect
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryNaturalFullCenterBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryRankTwoKernelCentral
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGPerfectCentralKernel

/-! Actual derived/full-centre recognition in all valid unitary ranks.
Rank two uses the checked central kernel and proved perfectness, rather
than assuming the simplicity of an unrecognized old carrier. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalOldModel
open CFSGTwistedANaturalMatrices CFSGTwistedAUpperUnipotent
open CFSGTwistedAUnitaryCoordinates TauCetiUnitaryNaturalPerfect

def projectiveEquivOfPerfectCentral {G H : Type*} [Group G] [Group H]
    [Group.IsPerfect G] (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ Subgroup.center G) :
    G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H := by
  let p := (QuotientGroup.mk' (Subgroup.center H)).comp f
  have hpk : p.ker = Subgroup.center G :=
    CFSGPerfectCentralKernel.projective_kernel_eq_center f hf
      Group.IsPerfect.commutator_eq_top hker
  exact (QuotientGroup.quotientMulEquivOfEq hpk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p
      ((QuotientGroup.mk'_surjective _).comp hf))

def rankTwoEquiv (q : CFSG.PrimePower) (hq : 3 ≤ q.order) :
    TauCeti.DerivedCentralQuotient (naturalFixed 2 q) ≃*
      CFSG.Models.TwistedA 2 q := by
  letI := naturalFixed_perfect q 2 (by omega) (by
    intro he
    have hh : q.order=2 := congrArg Prod.snd he
    omega)
  have hker : (rankTwoDerivedCover q hq).ker ≤ Subgroup.center (naturalFixed 2 q) := by
    intro g hg
    apply rankTwoProjectiveCover_kernel_central q hq
    change QuotientGroup.mk' _ (rankTwoDerivedCover q hq g)=1
    rw [show rankTwoDerivedCover q hq g=1 from hg, map_one]
  exact (DerivedCenterSandwichEquivalence.ofPerfectTarget (MulEquiv.refl _)).trans
    (projectiveEquivOfPerfectCentral (rankTwoDerivedCover q hq)
      (rankTwoDerivedCover_surjective q hq) hker)

def derivedCentreEquivOld (q : CFSG.PrimePower) (r : ℕ) (hr : 2 ≤ r)
    (hq : r=2 → 3 ≤ q.order) :
    TauCeti.DerivedCentralQuotient (naturalFixed r q) ≃*
      CFSG.Models.TwistedA r q := by
  by_cases htwo : r=2
  · subst r
    exact rankTwoEquiv q (hq rfl)
  · let s : ℕ := r - 3
    have heq : r = s + 3 := by dsimp only [s]; omega
    rw [heq]
    letI := naturalFixed_perfect q (s+3) (by omega) (by
      intro he
      have hh : s+3+1=3 := congrArg Prod.fst he
      omega)
    exact TauCetiUnitaryNaturalFullCenterBridge.derivedCentreEquivOld q s

end SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalOldModel
