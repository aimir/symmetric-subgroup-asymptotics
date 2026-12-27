module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16SourceOrbitPartition
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16SourceOrbitRecordStatus

@[expose] public section

/-!
# Recorded status under the S16 source-orbit matching

This is the carrier-sector copy of `BinaryS16SourceOrbitRecordStatus`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16SourceOrbitRecordStatus`.

The source-orbit equivalence obtained from equality of the two concrete keys
preserves the recorded/unrecorded split.  In the recorded branch it also
preserves the complete mixed route record, not merely its sorting key or its
degree discriminator.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16SourceOrbitRecordStatus

open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitRecordStatus hiding Actual sourceOrbitEquiv_recordAt sourceOrbitEquiv_recorded sourceOrbitEquiv_unrecorded

open SymmetricSubgroupAsymptotics
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16FixedTableMatching hiding Actual blocks_eq_fixedTable fixedRecordedOrbitCount fixedTable matching_recordedOrbit_of_blocks_eq
open S16FixedTableMatching
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitPartition hiding Actual matchedOrbit matchedOrbit_orbit matching_sourceOrbit_of_keys_eq sourceOrbitEquiv sourceOrbitEquiv_orbit sourceOrbitEquiv_symm_orbit
open S16SourceOrbitPartition
variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)

abbrev Actual := S16DirectPhysicalTarget.Actual C

/-- A recorded source orbit remains recorded after applying the literal
source-orbit equivalence, and its complete mixed route record is unchanged. -/
theorem sourceOrbitEquiv_recorded
    {H K : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C H))
    (ho : (recordAt (subgroup C H) (residualSector C H) o).isSome) :
    ∃ hp : (recordAt (subgroup C K) (residualSector C K)
        ((sourceOrbitEquiv C hblocks htarget) o)).isSome,
      recordOf (subgroup C K) (residualSector C K)
          ⟨(sourceOrbitEquiv C hblocks htarget) o,hp⟩ =
        recordOf (subgroup C H) (residualSector C H) ⟨o,ho⟩ := by
  have hblocksTarget : S16DirectPhysicalTarget.blocks C H =
      S16DirectPhysicalTarget.blocks C K := by
    simpa only [S16DirectPhysicalEncoding.blocks,
      S16DirectPhysicalEncoding.rawBlocks,
      S16DirectPhysicalTarget.blocks] using! hblocks
  obtain ⟨p,hp,_hp_unique⟩ := matching_recordedOrbit_of_blocks_eq C
    hblocksTarget
    (⟨o,ho⟩ : RecordedOrbit (subgroup C H) (residualSector C H))
  have hpo : p.1 = (sourceOrbitEquiv C hblocks htarget) o :=
    MulAction.orbitRel.Quotient.orbit_injective
      (hp.2.2.trans (sourceOrbitEquiv_orbit C hblocks htarget o).symm)
  let hp' : (recordAt (subgroup C K) (residualSector C K)
      ((sourceOrbitEquiv C hblocks htarget) o)).isSome := hpo ▸ p.2
  refine ⟨hp',?_⟩
  have hsub :
      (⟨(sourceOrbitEquiv C hblocks htarget) o,hp'⟩ :
        RecordedOrbit (subgroup C K) (residualSector C K)) = p := by
    apply Subtype.ext
    exact hpo.symm
  rw [hsub]
  exact hp.2.1

/-- The optional record itself is invariant under the source-orbit
equivalence.  This packages both recordedness and equality of the complete
record in the form most convenient for route case splits. -/
theorem sourceOrbitEquiv_recordAt
    {H K : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C H)) :
    recordAt (subgroup C K) (residualSector C K)
        ((sourceOrbitEquiv C hblocks htarget) o) =
      recordAt (subgroup C H) (residualSector C H) o := by
  by_cases ho : (recordAt (subgroup C H) (residualSector C H) o).isSome
  · obtain ⟨hp,hrecord⟩ := sourceOrbitEquiv_recorded C
      hblocks htarget o ho
    calc
      recordAt (subgroup C K) (residualSector C K)
          ((sourceOrbitEquiv C hblocks htarget) o) =
          some (recordOf (subgroup C K) (residualSector C K)
            ⟨(sourceOrbitEquiv C hblocks htarget) o,hp⟩) :=
        Option.eq_some_of_isSome hp
      _ = some (recordOf (subgroup C H) (residualSector C H) ⟨o,ho⟩) :=
        congrArg some hrecord
      _ = recordAt (subgroup C H) (residualSector C H) o :=
        (Option.eq_some_of_isSome ho).symm
  · have hleft : recordAt (subgroup C H) (residualSector C H) o = none :=
      Option.not_isSome_iff_eq_none.mp ho
    have hright : recordAt (subgroup C K) (residualSector C K)
        ((sourceOrbitEquiv C hblocks htarget) o) = none := by
      apply Option.not_isSome_iff_eq_none.mp
      intro hp
      have hblocksTarget : S16DirectPhysicalTarget.blocks C H =
          S16DirectPhysicalTarget.blocks C K := by
        simpa only [S16DirectPhysicalEncoding.blocks,
          S16DirectPhysicalEncoding.rawBlocks,
          S16DirectPhysicalTarget.blocks] using! hblocks
      obtain ⟨q,hq,_hq_unique⟩ := matching_recordedOrbit_of_blocks_eq C
        hblocksTarget.symm
        (⟨(sourceOrbitEquiv C hblocks htarget) o,hp⟩ :
          RecordedOrbit (subgroup C K) (residualSector C K))
      have hqo : q.1 = o :=
        MulAction.orbitRel.Quotient.orbit_injective
          (hq.2.2.trans (sourceOrbitEquiv_orbit C hblocks htarget o))
      exact ho (hqo ▸ q.2)
    exact hright.trans hleft.symm

/-- In particular, the omitted one-cell branch is preserved by the matched
source-orbit equivalence. -/
theorem sourceOrbitEquiv_unrecorded
    {H K : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C H =
      S16DirectPhysicalEncoding.blocks C K)
    (htarget : targetSubgroup C H = targetSubgroup C K)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C H))
    (ho : recordAt (subgroup C H) (residualSector C H) o = none) :
    recordAt (subgroup C K) (residualSector C K)
        ((sourceOrbitEquiv C hblocks htarget) o) = none := by
  rw [sourceOrbitEquiv_recordAt C hblocks htarget o]
  exact ho

end SymmetricSubgroupAsymptotics.OrderMoments.S16SourceOrbitRecordStatus

end
