module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierS16TaggedPositiveRoutes
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RecordedBlockRecovery
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16RecordedSourceAction

@[expose] public section

/-!
# The source action retained by an S16 positive-block record

This is the carrier-sector copy of `BinaryS16RecordedSourceAction`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16RecordedSourceAction`.

The point representatives in a positive mixed record are not merely an
enumeration of the underlying source block.  Together with the finite route
tag they are a chart for one fixed source action on `Fin 8` or `Fin 16`.
This file removes the hidden registry conjugator (and, in the exceptional
degree-eight branches, the hidden registry index) from that statement.

Consequently equality of positive records aligns both ingredients needed by
the local decoder: the fixed source action and its pointwise placement on the
original ambient labels.  Normal-axis and cross-orbit correlation recovery
remain separate carrier-transport statements.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16RecordedSourceAction

open SymmetricSubgroupAsymptotics.BinaryS16RecordedSourceAction hiding recordedOrbit_orbitImage_eq
export SymmetricSubgroupAsymptotics.BinaryS16RecordedSourceAction (degreeEightChangedBlock_sourceAction degreeEightOrbitImage_eq_of_record_eq degreeEightRepresentative_eq_of_record_eq degreeEightRoute_sourceAction degreeEightSourceAction degreeEightSourceAction_eq_of_record_eq degreeSixteenChangedBlock_sourceAction degreeSixteenOrbitImage_eq_of_record_eq degreeSixteenRepresentative_eq_of_record_eq degreeSixteenRoute_sourceAction degreeSixteenSourceAction degreeSixteenSourceAction_eq_of_record_eq orbitImage_eq_of_positive_certificate_records)

open SymmetricSubgroupAsymptotics
open BinaryActionRegistry8
open BinaryCarrierS16TaggedPositiveRoutes
open BinaryDegreeEightBaseRoutes
open BinaryDegreeEightPhysicalDecoration
open BinaryDegreeEightSixteenPhysicalDecoration
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
open SymmetricSubgroupAsymptotics.BinaryS16JointOrbitData hiding AxisRouting HasPositiveOrbit Points action data fiberEquivPUnit hasPositiveOrbit_iff_oldSupport_pos hasPositiveOrbit_or_allCritical hasPositiveOrbit_or_isEvenCritical localModel multiplicity_eq_one multiplicity_oldSupport_sum multiplicity_parameter_sum occurrence_oldSupport_sum occurrence_parameter_sum oldSupport oldSupportAt oldSupport_le_halfDegree orbitIndex_eq_fst parameter parameter_sum pointsFintype two_mul_parameter_eq_orbit_card
open S16JointOrbitData
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16RecordedBlockRecovery hiding matching_recordedOrbit_of_table_eq recordOf_representedPointSet recordedOrbitLeast_injective representedPointSet_of_recordAt_eq_some
open S16RecordedBlockRecovery
/-! ## Degree eight -/

/-! ## Degree sixteen -/

/-! ## What literal record equality retains -/

/-! ## Literal restriction images of matched positive records -/

/-- Public recorded-orbit form used after canonical-table matching.  Equality
of the retained record and of the literal point set already aligns the full
source restriction images; no target-subgroup hypothesis is needed here. -/
theorem recordedOrbit_orbitImage_eq
    {N : ℕ}
    {H K : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hH : ResidualSector H) (hK : ResidualSector K)
    (o : RecordedOrbit H hH) (p : RecordedOrbit K hK)
    (hrecord : recordOf K hK p = recordOf H hH o)
    (horbit : p.1.orbit = o.1.orbit) :
    relabelSubgroup (Set.equivOfEq horbit.symm)
        (OrbitProfileFromOrbits.orbitImage H o.1) =
      OrbitProfileFromOrbits.orbitImage K p.1 := by
  apply orbitImage_eq_of_positive_certificate_records
      (profile H hH o.1) (profile K hK p.1)
  · exact Option.eq_some_of_isSome o.2
  · change recordAt K hK p.1 = some (recordOf H hH o)
    calc
      recordAt K hK p.1 = some (recordOf K hK p) :=
        Option.eq_some_of_isSome p.2
      _ = some (recordOf H hH o) := congrArg some hrecord
  · exact horbit

end SymmetricSubgroupAsymptotics.OrderMoments.S16RecordedSourceAction

end
