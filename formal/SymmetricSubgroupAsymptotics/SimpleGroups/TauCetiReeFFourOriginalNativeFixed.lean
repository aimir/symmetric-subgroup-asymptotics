import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiFFourOriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourFixedModelEquivalence
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
import CFSG.LieType.Ree.Endo
import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Model

/-! Exceptional root powers, not only the underlying F4 carrier, commute
with the original/native comparison. Both parameter values m=0 (Tits)
and m>0 (ReeF4) retain the actual derived subgroup and its full centre. -/
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiReeFFourOriginalNativeFixed
open TauCeti CFSG.Models.Chevalley CFSGSerreModelRootGeneration
open CFSGReeFFourFieldParameters CFSGReeFFourOriginalAutomorphism
open CFSGReeFFourFixedModelEquivalence TauCetiFFourOriginalAdjointGroup
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree CFSG.LieType.Chevalley

/-- Reversing the source's short/long convention preserves the precise
exceptional exponent, including at m=0. -/
theorem exponent_compatible (m : ℕ) (i : Fin 4) :
    originalExponent m i = ReeTag.F4.relationExponent m (Fin.rev i) := by
  fin_cases i <;> rfl

theorem permutation_compatible (i : Fin 4) :
    Fin.rev (CFSG.Models.reverseNode i) = ReeTag.F4.perm (Fin.rev i) := by
  fin_cases i <;> rfl

theorem equivariance_root (m : ℕ) (neg : Bool) (i : Fin 4) (c : Field m) :
    originalEquivAdjoint (Field m)
      (reeAutomorphism m (modelRoot CartanMatrix.F₄ (Field m) neg i c)) =
      CFSG.TauCetiBridge.ReeF4.reeF (Field m) m
        (originalEquivAdjoint (Field m) (modelRoot CartanMatrix.F₄ (Field m) neg i c)) := by
  rw [reeAutomorphism_root, originalEquivAdjoint_root, originalEquivAdjoint_root]
  cases neg
  · change xElement (τ := Tag.F4) (Fin.rev (CFSG.Models.reverseNode i)) (c ^ originalExponent m i) =
      CFSG.TauCetiBridge.ReeF4.reeF (Field m) m (xElement (Fin.rev i) c)
    rw [CFSG.TauCetiBridge.ReeF4.reeF_xElement]
    fin_cases i <;> rfl
  · change yElement (τ := Tag.F4) (Fin.rev (CFSG.Models.reverseNode i)) (c ^ originalExponent m i) =
      CFSG.TauCetiBridge.ReeF4.reeF (Field m) m (yElement (Fin.rev i) c)
    rw [CFSG.TauCetiBridge.ReeF4.reeF_yElement]
    fin_cases i <;> rfl

theorem equivariance (m : ℕ) :
    (originalEquivAdjoint (Field m)).toMonoidHom.comp (reeAutomorphism m).toMonoidHom =
      (CFSG.TauCetiBridge.ReeF4.reeF (Field m) m).comp
        (originalEquivAdjoint (Field m)).toMonoidHom := by
  apply MonoidHom.eq_of_eqOn_dense (rootSet_generate CartanMatrix.F₄ (Field m))
  rintro _ ⟨neg, i, c, rfl⟩
  exact equivariance_root m neg i c

def originalFixedEquivNative (m : ℕ) : originalModelFixed m ≃*
    TauCeti.fixedSubgroup (CFSG.TauCetiBridge.ReeF4.reeF (Field m) m) :=
  (MulEquiv.subgroupCongr (show originalModelFixed m =
      TauCeti.fixedSubgroup (reeAutomorphism m).toMonoidHom from rfl)).trans
    (TauCeti.fixedSubgroupCongr (originalEquivAdjoint (Field m)) (equivariance m))

def originalReeEquivNativeCandidate (m : ℕ) : CFSG.Models.ReeF4 m ≃*
    FixedPointCandidate (CFSG.TauCetiBridge.ReeF4.reeF (Field m) m) :=
  (originalReeEquiv m).trans
    (DerivedCenterSandwichEquivalence.congr (originalFixedEquivNative m))

def originalTitsEquivNativeCandidate : CFSG.Models.Tits ≃*
    FixedPointCandidate (CFSG.TauCetiBridge.ReeF4.reeF (Field 0) 0) :=
  originalReeEquivNativeCandidate 0

end SymmetricSubgroupAsymptotics.TauCetiReeFFourOriginalNativeFixed
