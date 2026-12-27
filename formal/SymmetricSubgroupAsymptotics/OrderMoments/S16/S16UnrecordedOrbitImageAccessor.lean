module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16UnrecordedOrbitCell
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16UnrecordedOrbitImageAccessor

@[expose] public section

/-!
# Exact target restriction images on unrecorded S16 cells

This is the carrier-sector copy of `BinaryS16UnrecordedOrbitImageAccessor`: the residual sector asks only that
every orbit of size eight or sixteen carries a carrier owner, so it contains both the
original residual and the order-weighted residual. Declarations that do not involve the
sector are used from `BinaryS16UnrecordedOrbitImageAccessor`.

The unrecorded-orbit argument already shows that a one-cell routed source
block is an orbit of the fusion-natural target.  For reconstruction one also
needs the action on that orbit.  This file retains the canonical block chart
and identifies the complete target restriction image with the displayed
mixture action on that chart.

The result is deliberately independent of the five omitted certificate
constructors.  Their only remaining obligation is local: compute the
one-cell chart and compare it with the exact source-orbit chart stored by the
same certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitImageAccessor

open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitImageAccessor hiding assemble_apply_localModelChart targetOrbitImage_eq_sourceBlockAction_of_uniqueCell
export SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitImageAccessor (blockOrbitEquiv blockOrbitEquiv_image blockOrbitEquiv_val relabelSubgroup_cast_index)

open SymmetricSubgroupAsymptotics
open BinaryCarrierCellProfile
open BinaryCarrierProfileTransport
open SymmetricSubgroupAsymptotics.BinaryS16UnrecordedOrbitCell hiding Cell Occurrence RouteSlot assemble_block cellColor cellPointChart cellPointChart_apply routeSlot_eq_of_profile slotChart_fixedCell_surjective targetOrbit_eq_sourceOrbit_of_uniqueCell target_full_on_cellPointChart
open S16UnrecordedOrbitCell
/-! ## Exact image of a prescribed full-profile block -/

/-! ## The exact action on an S16 one-cell source block -/

variable {N : ℕ}
variable (H : Subgroup (Equiv.Perm (Fin (2 * N))))
variable (hH : S16CanonicalCarrierProfile.ResidualSector H)

/-- The final S16 assembly map is, on one literal occurrence, the exact
orbit chart stored by that occurrence's selected local model. -/
@[simp] theorem assemble_apply_localModelChart
    (q : Occurrence H hH)
    (x : S16JointOrbitData.Points H hH q.1) :
    S16FusionNaturalPointChart.assemble H hH ⟨q,x⟩ =
      (((S16JointOrbitData.localModel H hH q.1).chart.pointEquiv x :
        q.1.orbit) : Fin (2 * N)) := by
  change
    ((((S16JointOrbitData.data H hH).localChart q.1 q.2 x :
        ((S16JointOrbitData.data H hH).orbitIndex q).orbit) :
      Fin (2 * N))) = _
  rw [S16JointAxisRouting.localChart_eq_transportedModelChart H hH q]
  exact BinaryS16JointAxisRouting.exactOrbitChart_transport_point_coe
    H (S16JointOrbitData.orbitIndex_eq_fst H hH q).symm
      (S16JointOrbitData.localModel H hH q.1).chart x

/-- A one-cell routed source occurrence carries not only a target orbit with
the same point set, but the complete restriction image of the target.  After
transport to the literal source block, that image is exactly the mixture
action in the cell chart used by the fusion-natural construction.

This is the action-level strengthening of
`targetOrbit_eq_sourceOrbit_of_uniqueCell`. -/
theorem targetOrbitImage_eq_sourceBlockAction_of_uniqueCell
    {G : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hG : OrbitProfileFullOn mixtureAction
      (S16FusionNaturalPointChart.pointChart H hH) G)
    (q : Occurrence H hH) (c : (RouteSlot H hH q).Cells)
    (hunique : ∀ d : (RouteSlot H hH q).Cells, d = c)
    (htrans : PermutationSubgroupTransitive
      (mixtureAction ((RouteSlot H hH q).color c))) :
    ∃ z : Fin (2 * N), ∃ hz :
        MulAction.orbit G z = q.1.orbit,
      ∃ chart : mixturePoints ((RouteSlot H hH q).color c) ≃ q.1.orbit,
        relabelSubgroup (Set.equivOfEq hz)
            (OrbitProfileFromOrbits.orbitImage G (Quotient.mk'' z)) =
          relabelSubgroup chart
            (mixtureAction ((RouteSlot H hH q).color c)) ∧
        ∀ y,
          ((chart y : q.1.orbit) : Fin (2 * N)) =
            S16FusionNaturalPointChart.assemble H hH
              ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩⟩ := by
  let d : Cell H hH := ⟨q,c⟩
  let a := cellToOccurrence
    (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
    (cellColor H hH) d
  let castPoint : mixturePoints (cellColor H hH d) ≃ mixturePoints a.1 :=
    Equiv.cast (congrArg mixturePoints
      (cellToOccurrence_color
        (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
        (cellColor H hH) d).symm)
  let x : mixturePoints (cellColor H hH d) := Classical.choice inferInstance
  let z : Fin (2 * N) :=
    cellPointChart H hH ⟨a.1,a.2,castPoint x⟩
  have hfull := target_full_on_cellPointChart H hH hG
  have htrans' : PermutationSubgroupTransitive (mixtureAction a.1) := by
    rw [cellToOccurrence_color
      (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
      (cellColor H hH) d]
    exact htrans
  have htransSubtype : ∀ u v : mixturePoints a.1,
      ∃ g : mixtureAction a.1,
        (g : Equiv.Perm (mixturePoints a.1)) u = v := by
    intro u v
    obtain ⟨g,hg,huv⟩ := htrans' u v
    exact ⟨⟨g,hg⟩,huv⟩
  let p : OrbitProfileFromOrbits.Orbit G := Quotient.mk'' z
  have hpblock : p.orbit =
      Set.range (fun y : mixturePoints a.1 ↦
        cellPointChart H hH ⟨a.1,a.2,y⟩) := by
    exact BinaryS16RecordedBlockRecovery.orbit_eq_block_of_transitive
      hfull htransSubtype
      a.2 (castPoint x)
  have hblockSource :
      Set.range (fun y : mixturePoints a.1 ↦
        cellPointChart H hH ⟨a.1,a.2,y⟩) = q.1.orbit := by
    calc
      Set.range (fun y : mixturePoints a.1 ↦
          cellPointChart H hH ⟨a.1,a.2,y⟩) =
          Set.range (fun y : mixturePoints (cellColor H hH d) ↦
            S16FusionNaturalPointChart.assemble H hH
              ⟨q,S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩⟩) := by
        ext w
        constructor
        · rintro ⟨y,rfl⟩
          obtain ⟨y,rfl⟩ := castPoint.surjective y
          refine ⟨y,?_⟩
          simpa only [d,a,castPoint,cellColor] using!
            (cellPointChart_apply H hH d y).symm
        · rintro ⟨y,rfl⟩
          refine ⟨castPoint y,?_⟩
          simpa only [d,a,castPoint,cellColor] using!
            cellPointChart_apply H hH d y
      _ = Set.range (fun y : S16JointOrbitData.Points H hH q.1 ↦
            S16FusionNaturalPointChart.assemble H hH ⟨q,y⟩) := by
        ext w
        constructor
        · rintro ⟨y,rfl⟩
          exact ⟨S16FusionNaturalPointChart.slotChart H hH q ⟨c,y⟩,rfl⟩
        · rintro ⟨y,rfl⟩
          obtain ⟨x,hx⟩ := slotChart_fixedCell_surjective H hH q c hunique y
          exact ⟨x,congrArg
            (fun t ↦ S16FusionNaturalPointChart.assemble H hH ⟨q,t⟩)
            hx⟩
      _ = q.1.orbit := assemble_block H hH q
  have hz : MulAction.orbit G z = q.1.orbit := hpblock.trans hblockSource
  let targetChart : mixturePoints a.1 ≃ p.orbit :=
    blockOrbitEquiv hfull htransSubtype a.2 (castPoint x)
  let sourceChartA : mixturePoints a.1 ≃ q.1.orbit :=
    targetChart.trans (Set.equivOfEq hz)
  let sourceChart : mixturePoints ((RouteSlot H hH q).color c) ≃ q.1.orbit :=
    castPoint.trans sourceChartA
  have hcastAction :
      relabelSubgroup castPoint
          (mixtureAction ((RouteSlot H hH q).color c)) =
        mixtureAction a.1 := by
    exact relabelSubgroup_cast_index mixturePoints mixtureAction
      (cellToOccurrence_color
        (fun q : Occurrence H hH ↦ (RouteSlot H hH q).Cells)
        (cellColor H hH) d).symm
  refine ⟨z,hz,sourceChart,?_,?_⟩
  · calc
      relabelSubgroup (Set.equivOfEq hz)
          (OrbitProfileFromOrbits.orbitImage G p) =
          relabelSubgroup (Set.equivOfEq hz)
            (relabelSubgroup targetChart (mixtureAction a.1)) := by
              rw [blockOrbitEquiv_image hfull htransSubtype
                a.2 (castPoint x)]
      _ = relabelSubgroup sourceChartA (mixtureAction a.1) := by
            exact relabelSubgroup_trans targetChart (Set.equivOfEq hz)
              (mixtureAction a.1)
      _ = relabelSubgroup sourceChart
          (mixtureAction ((RouteSlot H hH q).color c)) := by
            rw [← hcastAction]
            exact relabelSubgroup_trans castPoint sourceChartA
              (mixtureAction ((RouteSlot H hH q).color c))
  · intro y
    change ((sourceChartA (castPoint y) : q.1.orbit) : Fin (2 * N)) = _
    change ((targetChart (castPoint y) : p.orbit) : Fin (2 * N)) = _
    rw [blockOrbitEquiv_val]
    simpa only [d,a,castPoint,cellColor] using! cellPointChart_apply H hH d y

end SymmetricSubgroupAsymptotics.OrderMoments.S16UnrecordedOrbitImageAccessor

end
