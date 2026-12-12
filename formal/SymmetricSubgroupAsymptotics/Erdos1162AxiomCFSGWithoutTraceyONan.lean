import SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSGAfterCoTwo
import SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSGExceptionalLists
import SymmetricSubgroupAsymptotics.TraceyExceptionalThreeSylow
import SymmetricSubgroupAsymptotics.TraceyExceptionalSmallProved
import SymmetricSubgroupAsymptotics.SporadicFactBabyMonsterIndex
import SymmetricSubgroupAsymptotics.SporadicFactCoOneIndex
import SymmetricSubgroupAsymptotics.SporadicFactCoOneNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactCoThreeIndex
import SymmetricSubgroupAsymptotics.SporadicFactCoThreeNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactCoTwoIndex
import SymmetricSubgroupAsymptotics.SporadicFactFiTwentyFourIndex
import SymmetricSubgroupAsymptotics.SporadicFactFiTwentyThreeIndex
import SymmetricSubgroupAsymptotics.SporadicFactFiTwentyTwoIndex
import SymmetricSubgroupAsymptotics.SporadicFactHNIndex
import SymmetricSubgroupAsymptotics.SporadicFactHNNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactHSIndex
import SymmetricSubgroupAsymptotics.SporadicFactHSNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactHeIndex
import SymmetricSubgroupAsymptotics.SporadicFactHeNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactJFourIndex
import SymmetricSubgroupAsymptotics.SporadicFactJFourMcLNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactJOneIndex
import SymmetricSubgroupAsymptotics.SporadicFactJThreeIndex
import SymmetricSubgroupAsymptotics.SporadicFactJThreeNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactJTwoIndex
import SymmetricSubgroupAsymptotics.SporadicFactLyIndex
import SymmetricSubgroupAsymptotics.SporadicFactLyNormalizer
import SymmetricSubgroupAsymptotics.SporadicFactMcLIndex
import SymmetricSubgroupAsymptotics.SporadicFactONanIndex
import SymmetricSubgroupAsymptotics.SporadicFactRuIndex
import SymmetricSubgroupAsymptotics.SporadicFactSuzIndex
import SymmetricSubgroupAsymptotics.SporadicMonsterThFromOthers

/-! The Erdős 1162 corollary after proving the normalizer-pair hypothesis for Co2, He, Co1, Co3, HN, Ly, J3, HS, J4, McL and the
least-index hypothesis for HS, Ru, Co2, He, J1, McL, J3, Co1, Co3, J2, B, Ly, Fi23, Suz, HN, J4, Fi22, Fi24', O'N.
The Th and Monster entries of both lists follow from the other entries of the same list and the
classification (`SporadicMonsterThFromOthers`). The normalizer-pair list has 0 groups left
and the least-index list 0.

Tracey's Corollary 3.12 is no longer assumed: the head bound that was deduced from it is proved in
`TraceyExceptionalThreeSylow` (degree at least 96) and `TraceyExceptionalSmallProved` (24 and 48). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_without_traceyo_nan
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_exceptional_and_sporadic_lists hCFSG lit
    traceyBinaryExceptionalThree_proved
    (normalizerPairs_with_monster_th hCFSG
      (forall_mem_of_split (A := [.co2, .he, .co1, .co3, .hn, .ly, .j3, .hs, .j4, .mcl]) (L' := []) (by decide)
      (forall_mem_cons_of normalizerPair_co2
        (forall_mem_cons_of normalizerPair_he
        (forall_mem_cons_of normalizerPair_co1
        (forall_mem_cons_of normalizerPair_co3
        (forall_mem_cons_of normalizerPair_hn
        (forall_mem_cons_of normalizerPair_ly
        (forall_mem_cons_of normalizerPair_j3
        (forall_mem_cons_of normalizerPair_hs
        (forall_mem_cons_of normalizerPair_j4
        (forall_mem_cons_of normalizerPair_mcl
        (forall_mem_nil _))))))))))) (forall_mem_nil _)))
    (indexBounds_with_monster_th hCFSG
      (forall_mem_of_split (A := [.hs, .ru, .co2, .he, .j1, .mcl, .j3, .co1, .co3, .j2, .babyMonster, .ly, .fi23, .suz, .hn, .j4, .fi22, .fi24Prime, .onan]) (L' := []) (by decide)
      (forall_mem_cons_of indexBounds_hs
        (forall_mem_cons_of indexBounds_ru
        (forall_mem_cons_of indexBounds_co2
        (forall_mem_cons_of indexBounds_he
        (forall_mem_cons_of indexBounds_j1
        (forall_mem_cons_of indexBounds_mcl
        (forall_mem_cons_of indexBounds_j3
        (forall_mem_cons_of indexBounds_co1
        (forall_mem_cons_of indexBounds_co3
        (forall_mem_cons_of indexBounds_j2
        (forall_mem_cons_of indexBounds_babyMonster
        (forall_mem_cons_of indexBounds_ly
        (forall_mem_cons_of indexBounds_fi23
        (forall_mem_cons_of indexBounds_suz
        (forall_mem_cons_of indexBounds_hn
        (forall_mem_cons_of indexBounds_j4
        (forall_mem_cons_of indexBounds_fi22
        (forall_mem_cons_of indexBounds_fi24Prime
        (forall_mem_cons_of indexBounds_onan
        (forall_mem_nil _)))))))))))))))))))) (forall_mem_nil _)))

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
