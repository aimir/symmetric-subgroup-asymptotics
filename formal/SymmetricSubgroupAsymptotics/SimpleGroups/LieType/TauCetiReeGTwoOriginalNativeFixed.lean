import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiGTwoOriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoFixedModelEquivalence
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
import CFSG.Adapters.TauCetiExceptional.ReeModel

/-! Exceptional root powers, not only the underlying G2 carrier, commute
with the original/native comparison. All parameter values retain the actual derived subgroup and its full centre. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiReeGTwoOriginalNativeFixed
open TauCeti CFSG.Models.Chevalley CFSGSerreModelRootGeneration
open CFSGReeGTwoFieldParameters CFSGReeGTwoOriginalAutomorphism
open CFSGReeGTwoFixedModelEquivalence TauCetiGTwoOriginalAdjointGroup
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree CFSG.LieType.Chevalley

/-- Reversing the source's short/long convention preserves the precise
exceptional exponent, including at m=0. -/
theorem exponent_compatible (m : ℕ) (i : Fin 2) :
    originalExponent m i = ReeTag.G2.relationExponent m (Fin.rev i) := by
  fin_cases i <;> rfl

theorem permutation_compatible (i : Fin 2) :
    Fin.rev (CFSG.Models.reverseNode i) = ReeTag.G2.perm (Fin.rev i) := by
  fin_cases i <;> rfl

theorem equivariance_root (m : ℕ) (neg : Bool) (i : Fin 2) (c : Field m) :
    originalEquivAdjoint (Field m)
      (reeAutomorphism m (modelRoot CartanMatrix.G₂ (Field m) neg i c)) =
      CFSG.TauCetiBridge.Ree.reeF (Field m) m
        (originalEquivAdjoint (Field m) (modelRoot CartanMatrix.G₂ (Field m) neg i c)) := by
  rw [reeAutomorphism_root, originalEquivAdjoint_root, originalEquivAdjoint_root]
  cases neg
  · change xElement (τ := Tag.G2) (Fin.rev (CFSG.Models.reverseNode i)) (c ^ originalExponent m i) =
      CFSG.TauCetiBridge.Ree.reeF (Field m) m (xElement (Fin.rev i) c)
    rw [CFSG.TauCetiBridge.Ree.reeF_xElement]
    fin_cases i <;> rfl
  · change yElement (τ := Tag.G2) (Fin.rev (CFSG.Models.reverseNode i)) (c ^ originalExponent m i) =
      CFSG.TauCetiBridge.Ree.reeF (Field m) m (yElement (Fin.rev i) c)
    rw [CFSG.TauCetiBridge.Ree.reeF_yElement]
    fin_cases i <;> rfl

theorem equivariance (m : ℕ) :
    (originalEquivAdjoint (Field m)).toMonoidHom.comp (reeAutomorphism m).toMonoidHom =
      (CFSG.TauCetiBridge.Ree.reeF (Field m) m).comp
        (originalEquivAdjoint (Field m)).toMonoidHom := by
  apply MonoidHom.eq_of_eqOn_dense (rootSet_generate CartanMatrix.G₂ (Field m))
  rintro _ ⟨neg, i, c, rfl⟩
  exact equivariance_root m neg i c

def originalFixedEquivNative (m : ℕ) : originalModelFixed m ≃*
    TauCeti.fixedSubgroup (CFSG.TauCetiBridge.Ree.reeF (Field m) m) :=
  (MulEquiv.subgroupCongr (show originalModelFixed m =
      TauCeti.fixedSubgroup (reeAutomorphism m).toMonoidHom from rfl)).trans
    (TauCeti.fixedSubgroupCongr (originalEquivAdjoint (Field m)) (equivariance m))

def originalReeEquivNativeCandidate (m : ℕ) : CFSG.Models.ReeG2 m ≃*
    FixedPointCandidate (CFSG.TauCetiBridge.Ree.reeF (Field m) m) :=
  (originalReeEquiv m).trans
    (DerivedCenterSandwichEquivalence.congr (originalFixedEquivNative m))

end SymmetricSubgroupAsymptotics.TauCetiReeGTwoOriginalNativeFixed
