module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectPhysicalTarget
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RecordedBlockRecovery
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16FixedTableMatching

@[expose] public section

/-!
# Recorded-block matching on one fixed S16 support fibre

This is the carrier-sector copy of `BinaryS16FixedTableMatching`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16FixedTableMatching`.

`BinaryS16RecordedBlockRecovery` proves the semantic matching theorem with a
single common padding length.  The concrete fixed-support encoder obtains its
table by casting each subgroup's exact old-support table to that common
length.  This file removes precisely those two casts.  Thus equality of the
actual `blocks` keys already matches recorded source orbits, their complete
records, and their literal ambient point sets.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16FixedTableMatching

open SymmetricSubgroupAsymptotics.BinaryS16FixedTableMatching hiding Actual blocks_eq_fixedTable fixedRecordedOrbitCount fixedTable matching_recordedOrbit_of_blocks_eq
export SymmetricSubgroupAsymptotics.BinaryS16FixedTableMatching (cast_canonicalMixedBlockTableOfRecords)

open SymmetricSubgroupAsymptotics
open BinaryDegreeEightPhysicalDecoration
open BinaryDegreeEightSixteenPhysicalDecoration
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalCarrierProfile hiding HasPositiveSupport ResidualSector checkedProfile checked_hasPositiveSupport_or_allCritical checked_hasPositiveSupport_or_isEvenCritical exists_realization hasPositiveSupport_or_allCritical hasPositiveSupport_or_isEvenCritical profile profile_realizes
open S16CanonicalCarrierProfile
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16DirectFixedSupportClosure hiding FixedSupportFamily directOldSupport directOldSupport_le directOldSupport_pos positiveResidualSigmaEquiv positiveResidual_card_eq_sum positiveResidual_card_le_packed_sum_of_keyFibre_subsingleton residual_card_le_critical_add_packed_sum_of_keyFibre_subsingleton supportIndex
open S16DirectFixedSupportClosure
open SymmetricSubgroupAsymptotics.BinaryS16RecordedBlockRecovery hiding matching_recordedOrbit_of_table_eq recordOf_representedPointSet recordedOrbitLeast_injective representedPointSet_of_recordAt_eq_some
open S16RecordedBlockRecovery
variable {N : ℕ} (C : SupportIndex N)

abbrev Actual := S16DirectPhysicalTarget.Actual C

/-! ## Transporting the canonical padded table -/

/-- The record-count bound transported to the fixed support index. -/
def fixedRecordedOrbitCount (H : Actual C) :
    Fintype.card
        (RecordedOrbit
          (S16DirectPhysicalTarget.subgroup C H)
          (S16DirectPhysicalTarget.residualSector C H)) ≤ C.1.1 :=
  S16DirectPhysicalTarget.oldSupport_eq C H ▸
    recordedOrbit_card_le_oldSupport
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H)

/-- The exact record family written directly with the common fixed padding
length.  This is propositionally the same table as the cast used by the
concrete physical key. -/
def fixedTable (H : Actual C) : CanonicalMixedBlockTable N C.1.1 :=
  canonicalMixedBlockTableOfRecords
    (fun o : RecordedOrbit
        (S16DirectPhysicalTarget.subgroup C H)
        (S16DirectPhysicalTarget.residualSector C H) ↦
      orbitLeast (S16DirectPhysicalTarget.subgroup C H) o.1)
    (by
      intro o p hop
      exact Subtype.ext
        (orbitLeast_injective
          (S16DirectPhysicalTarget.subgroup C H) hop))
    (recordOf
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H))
    (recordOf_leastPoint
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H))
    (fixedRecordedOrbitCount C H)

/-- The casted table used in the concrete key equals the same canonical table
constructed directly at the fixed padding length. -/
theorem blocks_eq_fixedTable (H : Actual C) :
    S16DirectPhysicalTarget.blocks C H = fixedTable C H := by
  unfold S16DirectPhysicalTarget.blocks
  unfold S16CanonicalMixedBlockTable.table
  unfold fixedTable fixedRecordedOrbitCount
  exact cast_canonicalMixedBlockTableOfRecords
    (fun o : RecordedOrbit
        (S16DirectPhysicalTarget.subgroup C H)
        (S16DirectPhysicalTarget.residualSector C H) ↦
      orbitLeast (S16DirectPhysicalTarget.subgroup C H) o.1)
    (by
      intro o p hop
      exact Subtype.ext
        (orbitLeast_injective
          (S16DirectPhysicalTarget.subgroup C H) hop))
    (recordOf
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H))
    (recordOf_leastPoint
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H))
    (recordedOrbit_card_le_oldSupport
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H))
    (S16DirectPhysicalTarget.oldSupport_eq C H)

/-! ## The concrete fixed-key matching theorem -/

/-- Equality of the concrete fixed-support block keys matches every recorded
source orbit on the left with a unique recorded orbit on the right.  Besides
the sorting key and full route record, the conclusion includes equality of
the original labelled point sets. -/
theorem matching_recordedOrbit_of_blocks_eq
    {H K : Actual C}
    (hblocks : S16DirectPhysicalTarget.blocks C H =
      S16DirectPhysicalTarget.blocks C K)
    (o : RecordedOrbit
      (S16DirectPhysicalTarget.subgroup C H)
      (S16DirectPhysicalTarget.residualSector C H)) :
    ∃! p : RecordedOrbit
        (S16DirectPhysicalTarget.subgroup C K)
        (S16DirectPhysicalTarget.residualSector C K),
      orbitLeast (S16DirectPhysicalTarget.subgroup C K) p.1 =
          orbitLeast (S16DirectPhysicalTarget.subgroup C H) o.1 ∧
        recordOf
            (S16DirectPhysicalTarget.subgroup C K)
            (S16DirectPhysicalTarget.residualSector C K) p =
          recordOf
            (S16DirectPhysicalTarget.subgroup C H)
            (S16DirectPhysicalTarget.residualSector C H) o ∧
        p.1.orbit = o.1.orbit := by
  have hfixed : fixedTable C H = fixedTable C K :=
    (blocks_eq_fixedTable C H).symm.trans
      (hblocks.trans (blocks_eq_fixedTable C K))
  apply matching_recordedOrbit_of_table_eq
    (S16DirectPhysicalTarget.subgroup C H)
    (S16DirectPhysicalTarget.residualSector C H)
    (S16DirectPhysicalTarget.residualSector C K)
    (fixedRecordedOrbitCount C H)
    (fixedRecordedOrbitCount C K)
  simpa only [fixedTable] using! hfixed

end SymmetricSubgroupAsymptotics.OrderMoments.S16FixedTableMatching

end
