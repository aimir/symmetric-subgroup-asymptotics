import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinalCarrierExhaustion
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiLiteralDispatchAfterFi23AndB
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassificationTransport
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-! A catalogue classification, from TauCeti's classification statement, whose witnesses never
use the old Thompson index `.sporadic .th`.

The endpoint's classification `AxiomCFSGConditional.classification` already sends TauCeti's Th
to AxiomMath's native model, but it builds its witnesses through `Nonempty`, so which index it
uses cannot be read off. Here every TauCeti index gets an explicit witness: the literal old
models of `TauCetiFinishedLiteralBridgeDispatch`, `TauCetiLiteralDispatchAfterFi23` and
`TauCetiLiteralDispatchAfterFi23AndB` (restated with their index, since those files only state
`Hit`), and the witness definitions of the `CFSGAxiomNativeCatalogueAfter*` layers and
`NativeFinalCarrierExhaustion`, which carry their index already. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ThAvoidingClassification
open TauCeti CFSGCatalogueWithNativeGTwoFFour CFSG.Models.Chevalley

/-- The catalogue index `k` is not the old Thompson index. -/
def AvoidsTh (k : CFSGCatalogueWithNativeGTwoFFour.Index) : Prop :=
  ∀ i : CFSGCatalogueWithAxiomMonster.OldIndex, k = .inl (.inl i) → i.val ≠ .sporadic .th

/-- Closes `AvoidsTh W.index` when `W` is a witness defined with an explicit index. -/
macro "avoid_th" : tactic =>
  `(tactic| (intro i hi; cases hi; try (intro he; cases he)))

theorem avoids_old {j : CFSG.Index} (hj : j ≠ .sporadic .monster) (hth : j ≠ .sporadic .th) :
    AvoidsTh (.inl (.inl ⟨j,hj⟩)) := by
  intro i hi
  cases hi
  exact hth

theorem avoids_monster : AvoidsTh (.inl (.inr ())) := by
  intro i hi
  cases hi

theorem avoids_native (j : NativeIndex) : AvoidsTh (.inr j) := by
  intro i hi
  cases hi

/-- A witness at an explicit old index other than the Monster and Th. -/
theorem of_old {G : Type} [Group G] (j : CFSG.Index) (hj : j ≠ .sporadic .monster)
    (hth : j ≠ .sporadic .th) (e : G ≃* j.Model) : ∃ W : ModelWitness G, AvoidsTh W.index :=
  ⟨⟨.inl (.inl ⟨j,hj⟩), e⟩, avoids_old hj hth⟩

/-- Every TauCeti carrier that is simple and not commutative has a catalogue witness avoiding
the old Thompson index. -/
theorem witness (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group]
    (hn : ¬IsMulCommutative i.Group) : ∃ W : ModelWitness i.Group, AvoidsTh W.index := by
  cases i with
  | cyclic p hp =>
    exact of_old (.cyclic p hp) (by intro he; cases he) (by intro he; cases he)
      (TauCetiCyclicAlternatingOldIndex.cyclicEquiv p hp)
  | alternating n hn5 =>
    exact of_old (.alternating n hn5) (by intro he; cases he) (by intro he; cases he)
      (TauCetiCyclicAlternatingOldIndex.alternatingEquiv n hn5)
  | lie d =>
    rcases d with ⟨dt,hv⟩
    cases dt with
    | A r q =>
      let pp := TauCetiUntwistedAOldModel.oldPrimePower q
      have hrange : 1 ≤ r ∧ (r = 1 → 4 ≤ pp.order) := by
        simpa only [LieTypeIndex.InStandardRange,pp,TauCetiUntwistedAOldModel.oldPrimePower,
          CFSG.PrimePower.order, TauCeti.PrimePower.card_def] using hv.1
      refine of_old (.A r pp hrange.1 hrange.2) (by intro he; cases he) (by intro he; cases he) ?_
      change ValidLieTypeIndex.Group (⟨.A r q,hv⟩ : ValidLieTypeIndex) ≃*
        Matrix.ProjectiveSpecialLinearGroup (Fin (r+1)) pp.Field
      exact TauCetiUntwistedAClassificationBranch.canonicalEquiv r q hv
    | C r q =>
      let pp := TauCetiUntwistedCOldModel.oldPrimePower q
      refine of_old (.C r pp (TauCetiUntwistedCOldModel.old_rank r q hv)
        (TauCetiUntwistedCOldModel.old_small r q hv)) (by intro he; cases he)
        (by intro he; cases he) ?_
      change ValidLieTypeIndex.Group (⟨.C r q,hv⟩ : ValidLieTypeIndex) ≃*
        Projective (CartanMatrix.C r).transpose pp.Field
      exact TauCetiUntwistedCOldModel.equiv r q hv
    | D r q =>
      refine of_old (.D r (TauCetiUntwistedDOldModel.oldPrimePower q) hv.1)
        (by intro he; cases he) (by intro he; cases he) ?_
      change ValidLieTypeIndex.Group (⟨.D r q,hv⟩ : ValidLieTypeIndex) ≃*
        Projective (CartanMatrix.D r) (TauCetiUntwistedDOldModel.oldPrimePower q).Field
      exact TauCetiUntwistedDOldModel.equiv r q hv
    | B r q =>
      by_cases hb : r = 2 ∨ q.p = 2
      · let pp := TauCetiUntwistedCOldModel.oldPrimePower q
        refine of_old (.C r pp (TauCetiUntwistedBSymplecticOldC.old_rank r q hv)
          (TauCetiUntwistedBSymplecticOldC.old_small r q hv)) (by intro he; cases he)
          (by intro he; cases he) ?_
        change ValidLieTypeIndex.Group (⟨.B r q,hv⟩ : ValidLieTypeIndex) ≃*
          Projective (CartanMatrix.C r).transpose pp.Field
        by_cases hr : r = 2
        · subst r
          exact TauCetiUntwistedBSymplecticOldC.rankTwoEquiv q hv
        · exact TauCetiUntwistedBSymplecticOldC.characteristicTwoEquiv r q hv
            (hb.resolve_left hr)
            (by have h := TauCetiUntwistedBSymplecticOldC.old_rank r q hv; omega)
      · have hr2 : r ≠ 2 := fun h => hb (Or.inl h)
        have hp2 : q.p ≠ 2 := fun h => hb (Or.inr h)
        have hrange : 2 ≤ r := hv.1.1
        have hr : 3 ≤ r := by omega
        let pp := TauCetiUntwistedAOldModel.oldPrimePower q
        refine of_old (.B r pp hr) (by intro he; cases he) (by intro he; cases he) ?_
        change ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
          CFSG.Models.Chevalley.Projective (CartanMatrix.B r).transpose pp.Field
        exact TauCetiUntwistedBOddOldModel.toOriginalProjective r q hv hp2 hr
    | twistedA r q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterTwistedA.twistedAWitness ⟨.twistedA r q,hv⟩ r q rfl,
        by avoid_th⟩
    | twistedD r q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.twistedDWitness
        ⟨.twistedD r q,hv⟩ r q rfl, by avoid_th⟩
    | G2 q => exact ⟨nativeWitness (.g2 q hv), by avoid_th⟩
    | F4 q => exact ⟨nativeWitness (.f4 q hv), by avoid_th⟩
    | suzuki m =>
      exact ⟨CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.suzukiWitness m hv,
        by avoid_th⟩
    | E6 q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterUntwistedE.exceptionalWitness .e6 ⟨.E6 q,hv⟩ q rfl,
        by avoid_th⟩
    | E7 q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterUntwistedE.exceptionalWitness .e7 ⟨.E7 q,hv⟩ q rfl,
        by avoid_th⟩
    | E8 q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterUntwistedE.exceptionalWitness .e8 ⟨.E8 q,hv⟩ q rfl,
        by avoid_th⟩
    | twistedE6 q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.exceptionalWitness
        .twistedE6 ⟨.twistedE6 q,hv⟩ q rfl, by avoid_th⟩
    | trialityD4 q =>
      exact ⟨CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.exceptionalWitness
        .trialityD4 ⟨.trialityD4 q,hv⟩ q rfl, by avoid_th⟩
    | reeG2 m =>
      exact ⟨NativeCatalogueReeAndTitsWitnesses.reeGTwo m hv,
        by avoid_th⟩
    | reeF4 m =>
      exact ⟨NativeCatalogueReeAndTitsWitnesses.reeFFour m hv,
        by avoid_th⟩
    | tits =>
      exact ⟨NativeCatalogueReeAndTitsWitnesses.tits hv, by avoid_th⟩
  | sporadic a =>
    cases a with
    | M11 =>
      exact ⟨CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndMathieuEleven.mathieuElevenWitness,
        by avoid_th⟩
    | M12 =>
      exact ⟨CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve.mathieuTwelveWitness,
        by avoid_th⟩
    | M22 =>
      exact ⟨CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.mathieuTwentyTwoWitness,
        by avoid_th⟩
    | M23 =>
      refine of_old (.sporadic .m23) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.m23Presentation.Group ≃* CFSG.Index.Model (.sporadic .m23)
      exact CFSGMathieuTwentyThreeTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | M24 =>
      refine of_old (.sporadic .m24) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.m24Presentation.Group ≃* CFSG.Index.Model (.sporadic .m24)
      exact CFSGMathieuTwentyFourTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | J1 =>
      refine of_old (.sporadic .j1) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.j1Presentation.Group ≃* CFSG.Index.Model (.sporadic .j1)
      exact CFSGJankoOneTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | J2 =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.finiteWitness .j2,
        by avoid_th⟩
    | J3 =>
      refine of_old (.sporadic .j3) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.j3Presentation.Group ≃* CFSG.Index.Model (.sporadic .j3)
      exact CFSGJankoThreeTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | J4 =>
      refine of_old (.sporadic .j4) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.j4Presentation.Group ≃* CFSG.Index.Model (.sporadic .j4)
      exact CFSGJankoFourTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | Co1 =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.co1Witness,
        by avoid_th⟩
    | Co2 =>
      refine of_old (.sporadic .co2) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.co2Presentation.Group ≃* CFSG.Index.Model (.sporadic .co2)
      exact CFSGCoTwoTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | Co3 =>
      exact ⟨CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.coThreeWitness,
        by avoid_th⟩
    | Fi22 =>
      exact ⟨NativeFinalCarrierExhaustion.fi22Witness, by avoid_th⟩
    | Fi23 =>
      let e : (TauCeti.CFSGIndex.sporadic .Fi23).Group ≃*
          (TauCeti.CFSGIndex.sporadic .Fi23).Group := MulEquiv.refl _
      change (TauCeti.CFSGIndex.sporadic .Fi23).Group ≃*
        TauCeti.Sporadic.fi23Presentation.Group at e
      letI : IsSimpleGroup TauCeti.Sporadic.fi23Presentation.Group := e.symm.isSimpleGroup
      have hp : ¬IsMulCommutative TauCeti.Sporadic.fi23Presentation.Group := by
        intro hc
        apply hn
        apply IsMulCommutative.of_comm
        intro x y
        apply e.injective
        simpa only [map_mul] using hc.is_comm.comm (e x) (e y)
      exact of_old (.sporadic .fi23) (by intro he; cases he) (by intro he; cases he)
        (e.trans (CFSGFischerTwentyThreeTauCetiOldYEquiv.actualEquivOld hp))
    | Fi24Prime =>
      exact ⟨NativeFinalCarrierExhaustion.fi24PrimeWitness, by avoid_th⟩
    | HS =>
      refine of_old (.sporadic .hs) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.hsPresentation.Group ≃* CFSG.Index.Model (.sporadic .hs)
      exact CFSGHigmanSimsTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | McL =>
      refine of_old (.sporadic .mcl) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.mclPresentation.Group ≃* CFSG.Index.Model (.sporadic .mcl)
      exact CFSGMcLaughlinTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | He =>
      refine of_old (.sporadic .he) (by intro he; cases he) (by intro he; cases he) ?_
      change TauCeti.Sporadic.hePresentation.Group ≃* CFSG.Index.Model (.sporadic .he)
      exact CFSGHeldTauCetiPresentationEquiv.oldEquivTauCeti.symm
    | Ru =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.finiteWitness .ru,
        by avoid_th⟩
    | Suz =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz.sporadicSuzWitness,
        by avoid_th⟩
    | ONan =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.onanWitness,
        by avoid_th⟩
    | HN =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.hnWitness,
        by avoid_th⟩
    | Ly =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.lyWitness,
        by avoid_th⟩
    | Th =>
      exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.finiteWitness .th,
        by avoid_th⟩
    | B =>
      exact ⟨NativeFinalCarrierExhaustion.babyMonsterWitness, by avoid_th⟩
    | M =>
      exact ⟨⟨.inl (.inr ()), CFSGAxiomTauCetiMonsterCarrier.rawMulEquiv.symm⟩, avoids_monster⟩

/-- TauCeti's classification statement gives, for every finite simple non-commutative group, a
catalogue witness avoiding the old Thompson index. -/
theorem classify (hCFSG : TauCeti.ClassificationStatement.{0})
    (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G) :
    ∃ W : ModelWitness G, AvoidsTh W.index := by
  obtain ⟨i, ⟨e⟩⟩ := hCFSG G
  letI : Finite i.Group := Finite.of_equiv G e.toEquiv
  letI : IsSimpleGroup i.Group := e.symm.isSimpleGroup
  have hc : ¬IsMulCommutative i.Group :=
    fun hh => hn ((CFSGReduction.isMulCommutative_congr e).mpr hh)
  obtain ⟨W, hW⟩ := witness i hc
  exact ⟨⟨W.index, e.trans W.equiv⟩, hW⟩

end SymmetricSubgroupAsymptotics.ThAvoidingClassification
