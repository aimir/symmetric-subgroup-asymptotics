import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh
import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics
import SymmetricSubgroupAsymptotics.Fi22ActualOldOfSourceSimple
import SymmetricSubgroupAsymptotics.FischerTwentyFourPrimeActualOldEquivalence
import SymmetricSubgroupAsymptotics.BabyMonsterActualSimpleOldModel
import SymmetricSubgroupAsymptotics.NativeCatalogueReeAndTitsWitnesses

/-! SOURCE ONLY, UNCHECKED. Explicit constructor exhaustion from the actual
finite/simple/noncommutative source. All endpoint declarations are cited
literally; pending row-terminal modules are prerequisites, never assumptions.
No upstream classification theorem or public T1 consumer is invoked here. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFinalCarrierExhaustion
open TauCeti CFSGCatalogueWithNativeGTwoFFour

def fi22Witness [IsSimpleGroup TauCeti.SporadicName.Fi22.Group] : ModelWitness TauCeti.SporadicName.Fi22.Group := by
  let j : CFSG.Index := .sporadic .fi22
  have hj : j ≠ .sporadic .monster := by dsimp only [j]; intro he; cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.Fi22.Group ≃* CFSG.Models.Fischer22
  exact Fi22ActualOldOfSourceSimple.actualEquivOld

def fi24PrimeWitness : ModelWitness TauCeti.SporadicName.Fi24Prime.Group := by
  let j : CFSG.Index := .sporadic .fi24Prime
  have hj : j ≠ .sporadic .monster := by dsimp only [j]; intro he; cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.Fi24Prime.Group ≃* CFSG.Models.Fischer24Prime
  exact FischerTwentyFourPrimeActualOldEquivalence.actualEquivOld

def babyMonsterWitness [IsSimpleGroup TauCeti.SporadicName.B.Group] : ModelWitness TauCeti.SporadicName.B.Group := by
  let j : CFSG.Index := .sporadic .babyMonster
  have hj : j ≠ .sporadic .monster := by dsimp only [j]; intro he; cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.B.Group ≃* CFSG.Models.BabyMonster
  exact BabyMonsterActualSimpleOldModel.actualEquivOld

/-- No remaining-carrier parameter is supplied: every constructor is
handled below by a concrete endpoint or a predecessor exclusion. -/
def remainingCarrierBridges : CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.RemainingCarrierBridges := by
  intro i _ _ hn h
  have hFive := h.1
  have hUntwisted := hFive.1
  have hM12 := hUntwisted.1
  have hM11 := hM12.1
  have hTwistedD := hM11.1
  have hM22 := hTwistedD.1
  have hCo3 := hM22.1
  have hSuzukiLie := hCo3.1
  have hTwistedA := hSuzukiLie.1
  have hCatalogue := hTwistedA.1
  have hFi23AndB := hCatalogue.1
  have hFi23 := hFi23AndB.1
  have hBase := hFi23.1
  cases i with
  | cyclic p hp => exact False.elim hBase
  | alternating n hn => exact False.elim hBase
  | lie d =>
    rcases d with ⟨dt,hv⟩
    cases dt with
    | A r q => exact False.elim hBase
    | C r q => exact False.elim hBase
    | D r q => exact False.elim hBase
    | B r q => exact False.elim (hFi23AndB.2 ⟨r,q,hv,rfl⟩)
    | twistedA r q => exact False.elim (hTwistedA.2 ⟨r,q,hv,rfl⟩)
    | twistedD r q => exact False.elim (hTwistedD.2 ⟨r,q,hv,rfl⟩)
    | G2 q => exact False.elim (hCatalogue.2 ⟨.g2 q hv,rfl⟩)
    | F4 q => exact False.elim (hCatalogue.2 ⟨.f4 q hv,rfl⟩)
    | suzuki m => exact False.elim (hSuzukiLie.2 ⟨m,hv,rfl⟩)
    | E6 q => exact False.elim (hUntwisted.2 ⟨⟨.E6 q,hv⟩,.e6,q,rfl,rfl⟩)
    | E7 q => exact False.elim (hUntwisted.2 ⟨⟨.E7 q,hv⟩,.e7,q,rfl,rfl⟩)
    | E8 q => exact False.elim (hUntwisted.2 ⟨⟨.E8 q,hv⟩,.e8,q,rfl,rfl⟩)
    | twistedE6 q =>
      exact False.elim (hFive.2 ⟨⟨.twistedE6 q,hv⟩,.twistedE6,q,rfl,rfl⟩)
    | trialityD4 q =>
      exact False.elim (hFive.2 ⟨⟨.trialityD4 q,hv⟩,.trialityD4,q,rfl,rfl⟩)
    | reeG2 m => exact ⟨NativeCatalogueReeAndTitsWitnesses.reeGTwo m hv⟩
    | reeF4 m => exact ⟨NativeCatalogueReeAndTitsWitnesses.reeFFour m hv⟩
    | tits => exact ⟨NativeCatalogueReeAndTitsWitnesses.tits hv⟩
  | sporadic a =>
    cases a with
    | M23 => exact False.elim hBase
    | M24 => exact False.elim hBase
    | J1 => exact False.elim hBase
    | J3 => exact False.elim hBase
    | J4 => exact False.elim hBase
    | HS => exact False.elim hBase
    | McL => exact False.elim hBase
    | He => exact False.elim hBase
    | Co2 => exact False.elim hBase
    | M => exact False.elim hBase
    | M11 => exact False.elim (hM11.2 rfl)
    | M12 => exact False.elim (hM12.2 rfl)
    | M22 => exact False.elim (hM22.2 rfl)
    | Co3 => exact False.elim (hCo3.2 rfl)
    | Fi23 => exact False.elim (hFi23.2 rfl)
    | J2 => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.finiteWitness .j2⟩
    | Ru => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.finiteWitness .ru⟩
    | Th => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.finiteWitness .th⟩
    | Suz => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz.sporadicSuzWitness⟩
    | Co1 => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.co1Witness⟩
    | ONan => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.onanWitness⟩
    | HN => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.hnWitness⟩
    | Ly => exact ⟨CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics.lyWitness⟩
    | Fi22 => exact ⟨fi22Witness⟩
    | Fi24Prime => exact ⟨fi24PrimeWitness⟩
    | B => exact ⟨babyMonsterWitness⟩

/-- Push the concrete proof back through the already installed predecessor
chain. This is still a carrier theorem, not a classification/T1 theorem. -/
def initialCarrierBridges : CFSGAxiomNativeCatalogueCarrierData.RemainingCarrierBridges := by
  let bFive := CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh.toPrevious remainingCarrierBridges
  let bUntwisted := CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.toPrevious bFive
  let bM12 := CFSGAxiomNativeCatalogueAfterUntwistedE.toPrevious bUntwisted
  let bM11 := CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve.toPrevious bM12
  let bTwistedD := CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven.toPrevious bM11
  let bM22 := CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.toPrevious bTwistedD
  let bCo3 := CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.toPrevious bM22
  let bSuzukiLie := CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.toPrevious bCo3
  let bTwistedA := CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.toPrevious bSuzukiLie
  exact CFSGAxiomNativeCatalogueAfterTwistedA.toPrevious bTwistedA

/-- Retain the actual source G and the actual classified index/equivalence.
The upstream classification theorem itself remains a separate obligation. -/
theorem of_actual_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬IsMulCommutative G) (i : TauCeti.CFSGIndex) (e : G ≃* i.Group) :
    Nonempty (ModelWitness G) :=
  CFSGCatalogueWithNativeGTwoFFour.of_remaining initialCarrierBridges hn i e
end SymmetricSubgroupAsymptotics.NativeFinalCarrierExhaustion
