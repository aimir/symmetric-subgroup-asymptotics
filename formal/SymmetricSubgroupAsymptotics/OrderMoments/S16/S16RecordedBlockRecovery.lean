module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16CanonicalMixedBlockTable
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16RecordedBlockRecovery

@[expose] public section

/-!
# Recovering recorded S16 source blocks from the canonical mixed table

This is the carrier-sector copy of `BinaryS16RecordedBlockRecovery`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16RecordedBlockRecovery`.

The mixed table stores a labelled representative chart for every positive
degree-eight and degree-sixteen source orbit.  This file records the semantic
fact needed by the chart-varying decoder: the range of that chart is exactly
the original labelled source orbit.  Consequently equality of two canonical
S16 tables matches every recorded orbit on one side with a unique recorded
orbit on the other side having the same literal ambient point set.

Only the source blocks represented in the mixed table are treated here.  The
recovery of omitted identity-route blocks from the common transported target
is deliberately left to the subsequent decoder module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16RecordedBlockRecovery

open SymmetricSubgroupAsymptotics.BinaryS16RecordedBlockRecovery hiding matching_recordedOrbit_of_table_eq recordOf_representedPointSet recordedOrbitLeast_injective representedPointSet_of_recordAt_eq_some
export SymmetricSubgroupAsymptotics.BinaryS16RecordedBlockRecovery (Orbit changedDegreeEight_representedPointSet changedDegreeSixteen_representedPointSet degreeEight_changedBlock_orbit degreeSixteen_changedBlock_orbit orbit_eq_block_of_transitive recordOfCertificate_carrier16_eq_toRecord recordOfCertificate_carrier8_eq_toRecord representedPointSet representedPointSet_of_recordOfCertificate_eq_some)

open SymmetricSubgroupAsymptotics
open BinaryCarrierS16TaggedPositiveRoutes
open BinaryDegreeEightPhysicalDecoration
open BinaryDegreeEightSixteenPhysicalDecoration
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16DirectCertifiedOrbitProfile hiding orbitCertificate_nonempty profile profileColor profile_realizes
open S16DirectCertifiedOrbitProfile
/-! ## A local orbit lemma for omitted one-cell routes -/

/-! ## The literal point set encoded by a mixed record -/

/-! ## The record extracted from a retained S16 certificate -/

variable {N : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin (2 * N))))
variable (hH : ResidualSector H)

/-- The optional record at a literal orbit, when present, contains precisely
that orbit's ambient point set. -/
theorem representedPointSet_of_recordAt_eq_some
    {o : Orbit H} {r : MixedBlockRecord N}
    (hr : recordAt H hH o = some r) :
    representedPointSet r = o.orbit := by
  exact representedPointSet_of_recordOfCertificate_eq_some H
    (profile H hH o) hr

/-- The record extracted from a `RecordedOrbit` contains precisely that
orbit's ambient point set. -/
@[simp] theorem recordOf_representedPointSet
    (o : RecordedOrbit H hH) :
    representedPointSet (recordOf H hH o) = o.1.orbit := by
  exact representedPointSet_of_recordAt_eq_some H hH
    (Option.eq_some_of_isSome o.2)

/-! ## Matching recorded source blocks across equal canonical tables -/

/-- Least ambient points remain injective after restricting to the recorded
orbits. -/
theorem recordedOrbitLeast_injective :
    Function.Injective
      (fun o : RecordedOrbit H hH ↦ orbitLeast H o.1) := by
  intro o p hop
  exact Subtype.ext (orbitLeast_injective H hop)

/-- If the two record families give the same canonical table in one common
padding length, then every recorded orbit on the left has a unique recorded
orbit on the right with the same record and hence the same literal ambient
point set.  Using a common padding length avoids dependent elimination across
the two separately computed old-support sums. -/
theorem matching_recordedOrbit_of_table_eq
    {K : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hK : ResidualSector K)
    {Cold : ℕ}
    (hcountH : Fintype.card (RecordedOrbit H hH) ≤ Cold)
    (hcountK : Fintype.card (RecordedOrbit K hK) ≤ Cold)
    (htable :
      canonicalMixedBlockTableOfRecords
          (fun q : RecordedOrbit H hH ↦ orbitLeast H q.1)
          (recordedOrbitLeast_injective H hH)
          (recordOf H hH) (recordOf_leastPoint H hH) hcountH =
        canonicalMixedBlockTableOfRecords
          (fun q : RecordedOrbit K hK ↦ orbitLeast K q.1)
          (recordedOrbitLeast_injective K hK)
          (recordOf K hK) (recordOf_leastPoint K hK) hcountK)
    (o : RecordedOrbit H hH) :
    ∃! p : RecordedOrbit K hK,
      orbitLeast K p.1 = orbitLeast H o.1 ∧
        recordOf K hK p = recordOf H hH o ∧
        p.1.orbit = o.1.orbit := by
  have hmatch := canonicalMixedBlockTableOfRecords_matching_record
    (fun q : RecordedOrbit H hH ↦ orbitLeast H q.1)
    (recordedOrbitLeast_injective H hH)
    (recordOf H hH)
    (recordOf_leastPoint H hH)
    hcountH
    (fun q : RecordedOrbit K hK ↦ orbitLeast K q.1)
    (recordedOrbitLeast_injective K hK)
    (recordOf K hK)
    (recordOf_leastPoint K hK)
    hcountK
    htable
    o
  obtain ⟨p,⟨hkey,hrecord⟩,hunique⟩ := hmatch
  have horbit : p.1.orbit = o.1.orbit := by
    calc
      p.1.orbit = representedPointSet (recordOf K hK p) :=
        (recordOf_representedPointSet K hK p).symm
      _ = representedPointSet (recordOf H hH o) :=
        congrArg representedPointSet hrecord
      _ = o.1.orbit := recordOf_representedPointSet H hH o
  refine ⟨p,⟨hkey,hrecord,horbit⟩,?_⟩
  intro p' hp'
  exact hunique p' ⟨hp'.1,hp'.2.1⟩

end SymmetricSubgroupAsymptotics.OrderMoments.S16RecordedBlockRecovery

end
