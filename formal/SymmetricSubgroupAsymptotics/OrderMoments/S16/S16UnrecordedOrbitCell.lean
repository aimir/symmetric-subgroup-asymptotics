module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectPhysicalEncoding
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16RecordedBlockRecovery
public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16TargetOrbitAccessor
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedOrbitCell

@[expose] public section

/-!
# One-cell S16 source orbits inside the physical target

This is the carrier-sector copy of `BinaryS16UnrecordedOrbitCell`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedOrbitCell`.

The mixed table deliberately omits the one-cell routes: the four critical
actions and the regular cyclic-four action.  Those blocks are nevertheless
visible without a further mark.  The fusion-natural target is full on the
exact original-label chart, and a one-cell route occupies one complete orbit
of that target.

This file proves that statement at the literal point-set level.  The only
routes not covered by the one-cell argument are the degree-eight and
degree-sixteen carrier routes, and those are impossible under the hypothesis
that the orbit emitted no mixed-table record.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitCell

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitCell hiding Cell Occurrence RouteSlot assemble_block cellColor cellPointChart cellPointChart_apply routeSlot_eq_of_profile slotChart_fixedCell_surjective targetOrbit_eq_sourceOrbit_of_uniqueCell target_full_on_cellPointChart
export SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitCell (criticalAction_permutationTransitive cyclicFour_transitive fullOn_cast_source slot_color_eq_of_eq)

open SymmetricSubgroupAsymptotics
open BinaryCarrierCellProfile
open BinaryCarrierFusionNaturalPointChart
open BinaryCarrierProfileTransport
open BinaryCarrierWordClosure
open BinaryDegreeEightPhysicalDecoration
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
open SymmetricSubgroupAsymptotics.BinaryS16FusionNaturalPointChart hiding Occurrence assemble certificateSlotChart certificateSlotChartExact certificateSlotChartExact_c2 certificateSlotChartExact_carrier16 certificateSlotChartExact_carrier8 certificateSlotChartExact_cyclicFour certificateSlotChartExact_d8 certificateSlotChartExact_e8 certificateSlotChartExact_selected certificateSlotChartExact_v4 pointChart routeSlot routeSlot_eq_of_profile slotChart slotChart_trans_localChart_apply_c2 slotChart_trans_localChart_apply_cyclicFour slotChart_trans_localChart_apply_d8 slotChart_trans_localChart_apply_e8 slotChart_trans_localChart_apply_v4 slotChart_trans_localChart_eq_carrier16 slotChart_trans_localChart_eq_carrier8 slotChart_trans_localChart_eq_of_profile
open S16FusionNaturalPointChart
open SymmetricSubgroupAsymptotics.BinaryS16RecordedBlockRecovery hiding matching_recordedOrbit_of_table_eq recordOf_representedPointSet recordedOrbitLeast_injective representedPointSet_of_recordAt_eq_some
open S16RecordedBlockRecovery
open SymmetricSubgroupAsymptotics.BinaryS16TargetOrbitAccessor hiding rawTarget_full targetSubgroup_full
open S16TargetOrbitAccessor
/-! ## The cellwise form of the fusion-natural chart -/

variable {N : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin (2 * N))))
variable (hH : ResidualSector H)

abbrev Occurrence :=
  S16FusionNaturalPointChart.Occurrence H hH

abbrev RouteSlot (q : Occurrence H hH) :=
  S16FusionNaturalPointChart.routeSlot H hH q

abbrev Cell := Σ q : Occurrence H hH, (RouteSlot H hH q).Cells

def cellColor (c : Cell H hH) :
    BinaryCarrierProfileTransport.MixtureKind :=
  (RouteSlot H hH c.1).color c.2

/-- Replace the deterministically selected certificate by a propositionally
equal explicit certificate before reducing its routed slot.  The resulting
slot type is independent of the certificate witness, so equality induction
removes the otherwise troublesome dependent rewrite. -/
theorem routeSlot_eq_of_profile
    (q : Occurrence H hH) (D : OrbitCertificate H q.1)
    (hp : profile H hH q.1 = D) :
    RouteSlot H hH q =
      (S16JointAxisRouting.routeCertificate H hH q D hp).axisSlot.slot := by
  unfold RouteSlot S16FusionNaturalPointChart.routeSlot
  unfold S16JointAxisRouting.axisRouting
  cases hp
  rfl

/-- The fusion-natural point chart after rewriting its profile multiplicity
as the literal colour-fibre multiplicity of the routed cells.  Naming this
chart removes the harmless outer dependent cast from the cell calculation. -/
def cellPointChart :
    OrbitProfilePoints mixturePoints
      (multiplicity
        (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
        (cellColor H hH)) ≃ Fin (2 * N) :=
  (profilePointEquivOccurrencePoint mixturePoints
      (multiplicity
        (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
        (cellColor H hH))).trans
    ((occurrencePointEquivCellPoint
      (fun q : Occurrence H hH ↦ RouteSlot H hH q)).trans
    ((Equiv.sigmaAssoc (fun q c ↦
      mixturePoints ((RouteSlot H hH q).color c))).trans
    ((Equiv.sigmaCongrRight
      (S16FusionNaturalPointChart.slotChart H hH)).trans
      (S16FusionNaturalPointChart.assemble H hH))))

theorem target_full_on_cellPointChart
    {G : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hG : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH) G) :
    OrbitProfileFullOn mixtureAction (cellPointChart H hH) G := by
  apply fullOn_cast_source
    (BinaryCarrierCellProfile.indexed_multiplicity
      (cells (S16FusionNaturalPointChart.routeSlot H hH))
      (colors (S16FusionNaturalPointChart.routeSlot H hH)))
    (cellPointChart H hH)
  simpa only [S16FusionNaturalPointChart.pointChart,
    BinaryCarrierFusionNaturalPointChart.pointChart, cellPointChart] using! hG

/-- A point in a literal routed cell goes, under the cell chart, through the
retained local chart and then through the simultaneous original-orbit chart.
The cast is only the canonical equality between a cell's stored colour and
its colour-fibre occurrence. -/
theorem cellPointChart_apply
    (c : Cell H hH)
    (x : mixturePoints (cellColor H hH c)) :
    let a := cellToOccurrence
      (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
      (cellColor H hH) c
    cellPointChart H hH
        ⟨a.1,a.2,
          Equiv.cast (congrArg mixturePoints
            (cellToOccurrence_color
              (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
              (cellColor H hH) c).symm) x⟩ =
      S16FusionNaturalPointChart.assemble H hH
        ⟨c.1,
          S16FusionNaturalPointChart.slotChart H hH c.1 ⟨c.2,x⟩⟩ := by
  let a := cellToOccurrence
    (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
    (cellColor H hH) c
  let e := occurrencePointEquivCellPoint
    (fun q : Occurrence H hH ↦ RouteSlot H hH q)
  have he : e
      ⟨a,
        Equiv.cast (congrArg mixturePoints
          (cellToOccurrence_color
            (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
            (cellColor H hH) c).symm) x⟩ =
      ⟨c,x⟩ := by
    have ha :=
      (occurrenceToCell
        (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
        (cellColor H hH)).apply_symm_apply c
    dsimp [e,a,occurrencePointEquivCellPoint,Equiv.sigmaCongr,
      Equiv.sigmaCongrLeft,Equiv.sigmaCongrRight,cellToOccurrence]
    apply Sigma.ext ha
    exact cast_heq _ _
  change S16FusionNaturalPointChart.assemble H hH
      ((Equiv.sigmaCongrRight
        (S16FusionNaturalPointChart.slotChart H hH))
      ((Equiv.sigmaAssoc (fun q c ↦
        mixturePoints ((RouteSlot H hH q).color c)))
      (e ⟨a,
        Equiv.cast (congrArg mixturePoints
          (cellToOccurrence_color
            (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
            (cellColor H hH) c).symm) x⟩))) = _
  rw [he]
  rfl

/-- The final assembly chart sends the complete local point set of a routed
literal occurrence onto precisely its original source orbit. -/
theorem assemble_block (q : Occurrence H hH) :
    Set.range (fun x : S16JointOrbitData.Points H hH q.1 ↦
      S16FusionNaturalPointChart.assemble H hH ⟨q,x⟩) =
        q.1.orbit := by
  simpa only [S16FusionNaturalPointChart.assemble,
    profilePointEquivOccurrencePoint,
    S16JointOrbitData.orbitIndex_eq_fst] using!
      (S16JointOrbitData.data H hH).chart_block q.1 q.2

/-- One literal cell fills the complete local source model whenever it is
the only cell in its routed slot. -/
theorem slotChart_fixedCell_surjective
    (q : Occurrence H hH) (c : (RouteSlot H hH q).Cells)
    (hunique : ∀ d : (RouteSlot H hH q).Cells, d = c) :
    Function.Surjective (fun x : mixturePoints ((RouteSlot H hH q).color c) ↦
      S16FusionNaturalPointChart.slotChart H hH q ⟨c,x⟩) := by
  intro y
  obtain ⟨z,hz⟩ :=
    (S16FusionNaturalPointChart.slotChart H hH q).surjective y
  rcases z with ⟨d,x⟩
  have hd : d = c := hunique d
  subst d
  exact ⟨x,hz⟩

/-- A one-cell routed source occurrence is an orbit of every subgroup full
on the fusion-natural target chart. -/
theorem targetOrbit_eq_sourceOrbit_of_uniqueCell
    {G : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hG : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH) G)
    (q : Occurrence H hH) (c : (RouteSlot H hH q).Cells)
    (hunique : ∀ d : (RouteSlot H hH q).Cells, d = c)
    (htrans : PermutationSubgroupTransitive
      (mixtureAction ((RouteSlot H hH q).color c))) :
    ∃ z : Fin (2 * N), MulAction.orbit G z = q.1.orbit := by
  let d : Cell H hH := ⟨q,c⟩
  let a := cellToOccurrence
    (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
    (cellColor H hH) d
  let e : mixturePoints (cellColor H hH d) ≃ mixturePoints a.1 :=
    Equiv.cast (congrArg mixturePoints
      (cellToOccurrence_color
        (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
        (cellColor H hH) d).symm)
  have htrans' : PermutationSubgroupTransitive (mixtureAction a.1) := by
    rw [cellToOccurrence_color
      (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
      (cellColor H hH) d]
    exact htrans
  have htransSubtype : ∀ x y : mixturePoints a.1,
      ∃ u : mixtureAction a.1,
        (u : Equiv.Perm (mixturePoints a.1)) x = y := by
    intro x y
    obtain ⟨u,hu,hxy⟩ := htrans' x y
    exact ⟨⟨u,hu⟩,hxy⟩
  let x : mixturePoints (cellColor H hH d) := Classical.choice inferInstance
  let z : Fin (2 * N) :=
    S16FusionNaturalPointChart.assemble H hH
      ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,x⟩⟩
  refine ⟨z,?_⟩
  have horbit := orbit_eq_block_of_transitive
    (target_full_on_cellPointChart H hH hG) htransSubtype a.2 (e x)
  have hbase : cellPointChart H hH ⟨a.1,a.2,e x⟩ = z := by
    simpa only [d,a,e,z,cellColor] using! cellPointChart_apply H hH d x
  rw [hbase] at horbit
  rw [horbit]
  calc
    Set.range (fun y : mixturePoints a.1 ↦
        cellPointChart H hH ⟨a.1,a.2,y⟩) =
        Set.range (fun y : mixturePoints (cellColor H hH d) ↦
          S16FusionNaturalPointChart.assemble H hH
            ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩⟩) := by
      ext w
      constructor
      · rintro ⟨y,rfl⟩
        obtain ⟨y,rfl⟩ := e.surjective y
        refine ⟨y,?_⟩
        simpa only [d,a,e,cellColor] using!
          (cellPointChart_apply H hH d y).symm
      · rintro ⟨y,rfl⟩
        refine ⟨e y,?_⟩
        simpa only [d,a,e,cellColor] using! cellPointChart_apply H hH d y
    _ = Set.range (fun y : S16JointOrbitData.Points H hH q.1 ↦
          S16FusionNaturalPointChart.assemble H hH ⟨q,y⟩) := by
      ext w
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        obtain ⟨x,hx⟩ := slotChart_fixedCell_surjective H hH q c hunique y
        exact ⟨x,congrArg
          (fun z ↦ S16FusionNaturalPointChart.assemble H hH ⟨q,z⟩)
          hx⟩
    _ = q.1.orbit := assemble_block H hH q

/-! ## The five unrecorded certificate cases -/

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitCell

end
