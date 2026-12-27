module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RecordedSourceAction
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16SourceOrbitRecordStatus
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16SourceOrbitReindex
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitImageRecovery
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16LocalActionAlignment

@[expose] public section

/-!
# Alignment of every matched S16 local source action

This is the carrier-sector copy of `BinaryS16LocalActionAlignment`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16LocalActionAlignment`.

Equality of the mixed table and physical target first identifies the literal
source-orbit partition.  On a recorded orbit, equality of the retained record
identifies the complete source restriction image.  On an unrecorded orbit,
the one-cell theorem identifies that restriction image with the restriction
of the common physical target.  Hence every pair of matched source orbits has
conjugate complete local actions.

The final theorem expresses this conjugacy in the exact local point
equivalence already used by `BinaryS16SourceOrbitReindex`.  It is the local
input needed to transport the complete correlated flat source, rather than
only its orbit partition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16LocalActionAlignment

open SymmetricSubgroupAsymptotics.BinaryS16LocalActionAlignment hiding Actual matched_recordedOrbitImage matched_sourceOrbitImage matched_unrecordedOrbitImage occurrenceLocalPointEquiv_action

open SymmetricSubgroupAsymptotics
open SymmetricSubgroupAsymptotics.BinaryS16CanonicalMixedBlockTable hiding RecordedOrbit recordAt recordAt_leastPoint recordOf recordOf_leastPoint recordedOrbitFintype recordedOrbit_card_le_oldSupport recorded_oldSupport_pos supportToken supportToken_injective table
open S16CanonicalMixedBlockTable
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalEncoding hiding Actual ReflectsPhysicalKey ReflectsTargetSubgroup actual_ext blocks keyFibre_subsingleton_of_physicalKey_injective keyFibre_subsingleton_of_reflection keyFibre_subsingleton_of_targetSubgroup_reflection physicalEncodingOfPhysicalKeyInjective physicalEncodingOfReflection physicalEncodingOfTargetSubgroupReflection physicalKey physicalKey_injective_of_reflection physicalKey_injective_of_targetSubgroup_reflection positiveResidual_card_le_packed_sum_of_reflection positiveResidual_card_le_packed_sum_of_targetSubgroup_reflection rawBlocks reflectsPhysicalKey_of_reflectsTargetSubgroup residual_card_le_critical_add_packed_sum_of_reflection residual_card_le_critical_add_packed_sum_of_targetSubgroup_reflection targetSubgroup
open S16DirectPhysicalEncoding
open SymmetricSubgroupAsymptotics.BinaryS16DirectPhysicalTarget hiding Actual ambientEmbedding_wordPointChart blocks fixedLiteralPointChart hasNoncritical oldSupport_eq oldSupport_pos parameter_eq rawTarget residualSector retention slot subgroup target wordLiteralPointChart wordLiteralPointChart_eq wordLiteralPointChart_trans_parameterCast wordParameterCast wordPointChart wordSource
open S16DirectPhysicalTarget
open SymmetricSubgroupAsymptotics.BinaryS16JointOrbitData hiding AxisRouting HasPositiveOrbit Points action data fiberEquivPUnit hasPositiveOrbit_iff_oldSupport_pos hasPositiveOrbit_or_allCritical hasPositiveOrbit_or_isEvenCritical localModel multiplicity_eq_one multiplicity_oldSupport_sum multiplicity_parameter_sum occurrence_oldSupport_sum occurrence_parameter_sum oldSupport oldSupportAt oldSupport_le_halfDegree orbitIndex_eq_fst parameter parameter_sum pointsFintype two_mul_parameter_eq_orbit_card
open S16JointOrbitData
open SymmetricSubgroupAsymptotics.BinaryS16RecordedSourceAction hiding recordedOrbit_orbitImage_eq
open S16RecordedSourceAction
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitPartition hiding Actual matchedOrbit matchedOrbit_orbit matching_sourceOrbit_of_keys_eq sourceOrbitEquiv sourceOrbitEquiv_orbit sourceOrbitEquiv_symm_orbit
open S16SourceOrbitPartition
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitRecordStatus hiding Actual sourceOrbitEquiv_recordAt sourceOrbitEquiv_recorded sourceOrbitEquiv_unrecorded
open S16SourceOrbitRecordStatus
open SymmetricSubgroupAsymptotics.BinaryS16SourceOrbitReindex hiding Actual Occurrence assemble_occurrencePointEquiv occurrenceEquiv occurrenceEquiv_fst occurrenceEquiv_orbit occurrenceEquiv_orbitIndex occurrenceLocalPointEquiv occurrenceLocalPointEquiv_chart occurrencePointEquiv occurrencePointEquiv_fst profilePointEquiv profilePointEquiv_chart
open S16SourceOrbitReindex
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitImageRecovery hiding unrecorded_sourceOrbitImage_is_targetOrbitImage
open S16UnrecordedOrbitImageRecovery
variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)

abbrev Actual := S16DirectPhysicalTarget.Actual C

/-- Equality of the retained mixed record aligns the complete restriction
images on a matched recorded orbit. -/
theorem matched_recordedOrbitImage
    {A B : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C A =
      S16DirectPhysicalEncoding.blocks C B)
    (htarget : targetSubgroup C A = targetSubgroup C B)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (ho : (recordAt (subgroup C A) (residualSector C A) o).isSome) :
    relabelSubgroup
        (Set.equivOfEq (sourceOrbitEquiv_orbit C hblocks htarget o))
        (OrbitProfileFromOrbits.orbitImage (subgroup C B)
          ((sourceOrbitEquiv C hblocks htarget) o)) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  obtain ⟨hp,hrecord⟩ := sourceOrbitEquiv_recorded C
    hblocks htarget o ho
  let pA : RecordedOrbit (subgroup C A) (residualSector C A) := ⟨o,ho⟩
  let pB : RecordedOrbit (subgroup C B) (residualSector C B) :=
    ⟨(sourceOrbitEquiv C hblocks htarget) o,hp⟩
  simpa only [pA,pB] using!
    (recordedOrbit_orbitImage_eq
      (residualSector C B) (residualSector C A) pB pA
      hrecord.symm (sourceOrbitEquiv_orbit C hblocks htarget o).symm)

/-- Two target orbits with the same literal point set give the same target
restriction image after transport to that common set. -/
private theorem targetOrbitImages_eq
    {G : Subgroup (Equiv.Perm (Fin (2 * N)))}
    {o p : Set (Fin (2 * N))}
    {q r : OrbitProfileFromOrbits.Orbit G}
    (hq : q.orbit = o) (hr : r.orbit = p) (hpo : p = o) :
    relabelSubgroup (Set.equivOfEq hpo)
        (relabelSubgroup (Set.equivOfEq hr)
          (OrbitProfileFromOrbits.orbitImage G r)) =
      relabelSubgroup (Set.equivOfEq hq)
        (OrbitProfileFromOrbits.orbitImage G q) := by
  have hqr : r = q :=
    MulAction.orbitRel.Quotient.orbit_injective
      (hr.trans (hpo.trans hq.symm))
  subst r
  have he : (Set.equivOfEq hr).trans (Set.equivOfEq hpo) =
      Set.equivOfEq hq := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  rw [relabelSubgroup_trans,he]

/-- Transport a complete target-orbit image across equality of the ambient
target subgroup.  Packaging the dependent orbit and its chart together
avoids rewriting through quotient types. -/
private theorem cast_targetOrbitImage
    {G K L : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hGK : G = K)
    (p : OrbitProfileFromOrbits.Orbit L)
    (r : OrbitProfileFromOrbits.Orbit K)
    (hr : r.orbit = p.orbit)
    (himage : relabelSubgroup (Set.equivOfEq hr)
        (OrbitProfileFromOrbits.orbitImage K r) =
      OrbitProfileFromOrbits.orbitImage L p) :
    ∃ r' : OrbitProfileFromOrbits.Orbit G,
      ∃ hr' : r'.orbit = p.orbit,
        relabelSubgroup (Set.equivOfEq hr')
            (OrbitProfileFromOrbits.orbitImage G r') =
          OrbitProfileFromOrbits.orbitImage L p := by
  cases hGK
  exact ⟨r,hr,himage⟩

/-- Replace an orbit index by an equal quotient-orbit value while retaining
the chosen literal point-set equality used for conjugation. -/
private theorem orbitImage_transport_index
    {G L : Subgroup (Equiv.Perm (Fin (2 * N)))}
    {p r : OrbitProfileFromOrbits.Orbit G}
    {o : OrbitProfileFromOrbits.Orbit L}
    (hpr : p = r) (hpo : p.orbit = o.orbit)
    (hro : r.orbit = o.orbit)
    (himage : relabelSubgroup (Set.equivOfEq hpo)
        (OrbitProfileFromOrbits.orbitImage G p) =
      OrbitProfileFromOrbits.orbitImage L o) :
    relabelSubgroup (Set.equivOfEq hro)
        (OrbitProfileFromOrbits.orbitImage G r) =
      OrbitProfileFromOrbits.orbitImage L o := by
  subst r
  simpa only using! himage

/-- The complete source restriction images on matched unrecorded orbits are
conjugate through their literal equality of ambient point sets. -/
theorem matched_unrecordedOrbitImage
    {A B : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C A =
      S16DirectPhysicalEncoding.blocks C B)
    (htarget : targetSubgroup C A = targetSubgroup C B)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A))
    (ho : recordAt (subgroup C A) (residualSector C A) o = none) :
    relabelSubgroup
        (Set.equivOfEq (sourceOrbitEquiv_orbit C hblocks htarget o))
        (OrbitProfileFromOrbits.orbitImage (subgroup C B)
          ((sourceOrbitEquiv C hblocks htarget) o)) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  let p := (sourceOrbitEquiv C hblocks htarget) o
  have hp : recordAt (subgroup C B) (residualSector C B) p = none :=
    sourceOrbitEquiv_unrecorded C hblocks htarget o ho
  obtain ⟨q,hq,himageA⟩ :=
    unrecorded_sourceOrbitImage_is_targetOrbitImage C A o ho
  obtain ⟨r,hr,himageB⟩ :=
    unrecorded_sourceOrbitImage_is_targetOrbitImage C B p hp
  obtain ⟨rA,hrA,himageBA⟩ := cast_targetOrbitImage
    htarget p r hr himageB
  calc
    relabelSubgroup
        (Set.equivOfEq (sourceOrbitEquiv_orbit C hblocks htarget o))
        (OrbitProfileFromOrbits.orbitImage (subgroup C B) p) =
        relabelSubgroup
          (Set.equivOfEq (sourceOrbitEquiv_orbit C hblocks htarget o))
          (relabelSubgroup (Set.equivOfEq hrA)
            (OrbitProfileFromOrbits.orbitImage (targetSubgroup C A) rA)) := by
          rw [himageBA]
    _ = relabelSubgroup (Set.equivOfEq hq)
          (OrbitProfileFromOrbits.orbitImage (targetSubgroup C A) q) :=
      targetOrbitImages_eq hq hrA
        (sourceOrbitEquiv_orbit C hblocks htarget o)
    _ = OrbitProfileFromOrbits.orbitImage (subgroup C A) o := himageA

/-- Uniform action-image alignment on every matched source orbit. -/
theorem matched_sourceOrbitImage
    {A B : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C A =
      S16DirectPhysicalEncoding.blocks C B)
    (htarget : targetSubgroup C A = targetSubgroup C B)
    (o : OrbitProfileFromOrbits.Orbit (subgroup C A)) :
    relabelSubgroup
        (Set.equivOfEq (sourceOrbitEquiv_orbit C hblocks htarget o))
        (OrbitProfileFromOrbits.orbitImage (subgroup C B)
          ((sourceOrbitEquiv C hblocks htarget) o)) =
      OrbitProfileFromOrbits.orbitImage (subgroup C A) o := by
  by_cases ho : (recordAt (subgroup C A) (residualSector C A) o).isSome
  · exact matched_recordedOrbitImage C hblocks htarget o ho
  · exact matched_unrecordedOrbitImage C hblocks htarget o
      (Option.not_isSome_iff_eq_none.mp ho)

/-- The exact local point equivalence used to reindex occurrences conjugates
the full local source action.  This statement includes all seven certificate
constructors and retains the complete action, not merely orbit size or point
set. -/
theorem occurrenceLocalPointEquiv_action
    {A B : Actual C}
    (hblocks : S16DirectPhysicalEncoding.blocks C A =
      S16DirectPhysicalEncoding.blocks C B)
    (htarget : targetSubgroup C A = targetSubgroup C B)
    (q : S16SourceOrbitReindex.Occurrence C A) :
    relabelSubgroup
        (occurrenceLocalPointEquiv C hblocks htarget q)
        (action (subgroup C A) (residualSector C A) q.1) =
      action (subgroup C B) (residualSector C B)
        (occurrenceEquiv C hblocks htarget q).1 := by
  let dataA := data (subgroup C A) (residualSector C A)
  let dataB := data (subgroup C B) (residualSector C B)
  let orbitE :
      (dataB.orbitIndex (occurrenceEquiv C hblocks htarget q)).orbit ≃
        (dataA.orbitIndex q).orbit :=
    Set.equivOfEq (occurrenceEquiv_orbit C hblocks htarget q)
  have himage := matched_sourceOrbitImage C hblocks htarget
    (dataA.orbitIndex q)
  have hindex :
      (sourceOrbitEquiv C hblocks htarget) (dataA.orbitIndex q) =
        dataB.orbitIndex (occurrenceEquiv C hblocks htarget q) := by
    exact (occurrenceEquiv_orbitIndex C hblocks htarget q).symm
  have himage' := orbitImage_transport_index hindex
    (sourceOrbitEquiv_orbit C hblocks htarget (dataA.orbitIndex q))
    (occurrenceEquiv_orbit C hblocks htarget q) himage
  have hinverse :
      relabelSubgroup orbitE.symm
          (OrbitProfileFromOrbits.orbitImage
            (subgroup C A) (dataA.orbitIndex q)) =
      OrbitProfileFromOrbits.orbitImage
          (subgroup C B)
          (dataB.orbitIndex (occurrenceEquiv C hblocks htarget q)) := by
    rw [← himage']
    exact relabelSubgroup_symm orbitE _
  change relabelSubgroup
      ((dataA.localChart q.1 q.2).trans
        ((Set.equivOfEq
          (occurrenceEquiv_orbit C hblocks htarget q).symm).trans
          (dataB.localChart
            (occurrenceEquiv C hblocks htarget q).1
            (occurrenceEquiv C hblocks htarget q).2).symm))
      (action (subgroup C A) (residualSector C A) q.1) = _
  have horbitEsymm :
      Set.equivOfEq (occurrenceEquiv_orbit C hblocks htarget q).symm =
        orbitE.symm := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  calc
    relabelSubgroup
        ((dataA.localChart q.1 q.2).trans
          ((Set.equivOfEq
            (occurrenceEquiv_orbit C hblocks htarget q).symm).trans
            (dataB.localChart
              (occurrenceEquiv C hblocks htarget q).1
              (occurrenceEquiv C hblocks htarget q).2).symm))
        (action (subgroup C A) (residualSector C A) q.1) =
      relabelSubgroup
        ((Set.equivOfEq
          (occurrenceEquiv_orbit C hblocks htarget q).symm).trans
          (dataB.localChart
            (occurrenceEquiv C hblocks htarget q).1
            (occurrenceEquiv C hblocks htarget q).2).symm)
        (relabelSubgroup (dataA.localChart q.1 q.2)
          (action (subgroup C A) (residualSector C A) q.1)) :=
      (relabelSubgroup_trans _ _ _).symm
    _ = relabelSubgroup
        ((Set.equivOfEq
          (occurrenceEquiv_orbit C hblocks htarget q).symm).trans
          (dataB.localChart
            (occurrenceEquiv C hblocks htarget q).1
            (occurrenceEquiv C hblocks htarget q).2).symm)
        (OrbitProfileFromOrbits.orbitImage
          (subgroup C A) (dataA.orbitIndex q)) := by
      rw [dataA.localChart_image]
    _ = relabelSubgroup
        (dataB.localChart
          (occurrenceEquiv C hblocks htarget q).1
          (occurrenceEquiv C hblocks htarget q).2).symm
        (relabelSubgroup
          (Set.equivOfEq
            (occurrenceEquiv_orbit C hblocks htarget q).symm)
          (OrbitProfileFromOrbits.orbitImage
            (subgroup C A) (dataA.orbitIndex q))) :=
      (relabelSubgroup_trans _ _ _).symm
    _ = relabelSubgroup
        (dataB.localChart
          (occurrenceEquiv C hblocks htarget q).1
          (occurrenceEquiv C hblocks htarget q).2).symm
        (OrbitProfileFromOrbits.orbitImage (subgroup C B)
          (dataB.orbitIndex (occurrenceEquiv C hblocks htarget q))) := by
      rw [horbitEsymm,hinverse]
    _ = action (subgroup C B) (residualSector C B)
        (occurrenceEquiv C hblocks htarget q).1 := by
      rw [← dataB.localChart_image]
      exact relabelSubgroup_symm
          (dataB.localChart
            (occurrenceEquiv C hblocks htarget q).1
            (occurrenceEquiv C hblocks htarget q).2)
          (action (subgroup C B) (residualSector C B)
            (occurrenceEquiv C hblocks htarget q).1)

end SymmetricSubgroupAsymptotics.OrderMoments.S16LocalActionAlignment

end
