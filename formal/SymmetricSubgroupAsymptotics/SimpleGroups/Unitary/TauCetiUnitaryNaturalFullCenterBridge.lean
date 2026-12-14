import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TauCetiUnitaryNaturalSignedComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUnitaryProjectiveCover
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence

/-! A literal full-centre comparison in every rank at least three. The
natural fixed group covers the original derived group, and the checked
central-lift theorem identifies its kernel with its OWN full centre.
The first equivalence below does not use perfectness or simplicity. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalFullCenterBridge
open CFSGTwistedANaturalMatrices CFSGTwistedAUpperUnipotent
open CFSGTwistedAUnitaryCoordinates

theorem cover_kernel_eq_center (q : CFSG.PrimePower) (s : ℕ) :
    (originalDerivedCover q s).ker = Subgroup.center (naturalFixed (s+3) q) := by
  ext g
  constructor
  · intro hg
    have hfg : originalDerivedCover q s g = 1 := hg
    have hz : originalDerivedCover q s g ∈
        Subgroup.center (commutator (Fixed (s+3) q)) := by
      rw [hfg]
      exact Subgroup.one_mem _
    obtain ⟨c,hc⟩ := central_cover_scalar q s g hz
    apply Subgroup.mem_center_iff.mpr
    intro h
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change (h.val.val : Mat (q.Extension 2) (s+3)) *
        (g.val.val : Mat (q.Extension 2) (s+3)) =
      (g.val.val : Mat (q.Extension 2) (s+3)) *
        (h.val.val : Mat (q.Extension 2) (s+3))
    rw [hc]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro hg
    have hz : originalDerivedCover q s g ∈
        Subgroup.center (commutator (Fixed (s+3) q)) := by
      apply Subgroup.mem_center_iff.mpr
      intro d
      obtain ⟨h,rfl⟩ := originalDerivedCover_surjective q s d
      simpa only [map_mul] using congrArg (originalDerivedCover q s)
        (Subgroup.mem_center_iff.mp hg h)
    rw [originalDerived_center_eq_bot] at hz
    exact Subgroup.mem_bot.mp hz

def fullCentreEquivDerived (q : CFSG.PrimePower) (s : ℕ) :
    naturalFixed (s+3) q ⧸ Subgroup.center (naturalFixed (s+3) q) ≃*
      commutator (Fixed (s+3) q) :=
  (QuotientGroup.quotientMulEquivOfEq (cover_kernel_eq_center q s).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (originalDerivedCover q s)
      (originalDerivedCover_surjective q s))

def fullCentreEquivOld (q : CFSG.PrimePower) (s : ℕ) :
    naturalFixed (s+3) q ⧸ Subgroup.center (naturalFixed (s+3) q) ≃*
      CFSG.Models.TwistedA (s+3) q :=
  (fullCentreEquivDerived q s).trans
    ((QuotientGroup.quotientMulEquivOfEq (originalDerived_center_eq_bot q s)).trans
      QuotientGroup.quotientBot).symm

/- This generic composition is subsequently instantiated with proved
natural-unitary perfectness. It is not a classification or T1 premise. -/
def derivedCentreEquivOld (q : CFSG.PrimePower) (s : ℕ)
    [Group.IsPerfect (naturalFixed (s+3) q)] :
    TauCeti.DerivedCentralQuotient (naturalFixed (s+3) q) ≃*
      CFSG.Models.TwistedA (s+3) q :=
  (DerivedCenterSandwichEquivalence.ofPerfectTarget
    (MulEquiv.refl (naturalFixed (s+3) q))).trans (fullCentreEquivOld q s)

end SymmetricSubgroupAsymptotics.TauCetiUnitaryNaturalFullCenterBridge
