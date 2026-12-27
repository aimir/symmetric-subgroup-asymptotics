module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedC2V4ImageRecovery
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedCyclicFourImageRecovery
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedD8E8ImageRecovery
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedOrbitImageRecovery

@[expose] public section

/-!
# Complete action recovery on every unrecorded S16 source orbit

This is the carrier-sector copy of `BinaryS16UnrecordedOrbitImageRecovery`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedOrbitImageRecovery`.

The five constructors which can be absent from the mixed block table are
one-cell routes.  Their branch theorems recover both the target orbit and its
complete restriction image.  The two positive carrier constructors always
write a mixed-table record, so the same seven-way certificate split gives
the unconditional unrecorded result below.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitImageRecovery

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitImageRecovery hiding unrecorded_sourceOrbitImage_is_targetOrbitImage

open SymmetricSubgroupAsymptotics
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
open SymmetricSubgroupAsymptotics.BinaryS16DirectFixedSupportClosure hiding FixedSupportFamily directOldSupport directOldSupport_le directOldSupport_pos positiveResidualSigmaEquiv positiveResidual_card_eq_sum positiveResidual_card_le_packed_sum_of_keyFibre_subsingleton residual_card_le_critical_add_packed_sum_of_keyFibre_subsingleton supportIndex
open S16DirectFixedSupportClosure
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedC2V4ImageRecovery hiding c2_sourceOrbitImage_is_targetOrbitImage v4_sourceOrbitImage_is_targetOrbitImage
open S16UnrecordedC2V4ImageRecovery
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedD8E8ImageRecovery hiding d8_sourceOrbitImage_is_targetOrbitImage e8_sourceOrbitImage_is_targetOrbitImage
open S16UnrecordedD8E8ImageRecovery
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedCyclicFourRecovery hiding carrier16_profile_not_unrecorded carrier8_profile_not_unrecorded cyclicFour_sourceOrbit_is_targetOrbit
open S16UnrecordedCyclicFourRecovery
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedCyclicFourImageRecovery hiding cyclicFour_sourceOrbitImage_is_targetOrbitImage
open S16UnrecordedCyclicFourImageRecovery
variable {N : ℕ} (C : SupportIndex N)

/-- Every source orbit omitted from the mixed block table is a target orbit,
and after the proof-only cast between their equal point sets the target's
complete permutation image is exactly the original source image. -/
theorem unrecorded_sourceOrbitImage_is_targetOrbitImage
    (A : S16DirectPhysicalTarget.Actual C)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (hunrecorded : recordAt (subgroup C A) (residualSector C A) o = none) :
    ∃ p : OrbitProfileFromOrbits.Orbit (targetSubgroup C A),
      ∃ hp : p.orbit = o.orbit,
        relabelSubgroup (Set.equivOfEq hp)
            (OrbitProfileFromOrbits.orbitImage (targetSubgroup C A) p) =
          OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  generalize hp : profile (subgroup C A) (residualSector C A) o = P at hunrecorded
  cases P with
  | c2 e he =>
      exact c2_sourceOrbitImage_is_targetOrbitImage C A o e he hp
  | v4 e he =>
      exact v4_sourceOrbitImage_is_targetOrbitImage C A o e he hp
  | d8 e he =>
      exact d8_sourceOrbitImage_is_targetOrbitImage C A o hp
  | e8 e he =>
      exact e8_sourceOrbitImage_is_targetOrbitImage C A o hp
  | cyclicFour W hpoint R =>
      exact cyclicFour_sourceOrbitImage_is_targetOrbitImage
        C A o W hpoint R hp
  | carrier8 W hpoint R =>
      exact False.elim
        (carrier8_profile_not_unrecorded C A o W hpoint R hp hunrecorded)
  | carrier16 W hpoint R =>
      exact False.elim
        (carrier16_profile_not_unrecorded C A o W hpoint R hp hunrecorded)

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitImageRecovery

end
