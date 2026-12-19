import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientT1FromActualConsumersDirect
import SymmetricSubgroupAsymptotics.Assembly.SemisimpleOuterFactorAutSquare
import SymmetricSubgroupAsymptotics.Binary.S8TransitiveCanonicalCoverage
import SymmetricSubgroupAsymptotics.Capacity.CharacterLiteratureProvedBinary
import SymmetricSubgroupAsymptotics.Markers.CFSGConstructedContainersGlobal
import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinarySubgroupUpperFromSoluble
import SymmetricSubgroupAsymptotics.Markers.DegreeSixThreeByTwoClassificationProof
import SymmetricSubgroupAsymptotics.Markers.DegreeSixThreePairClassificationProof
import SymmetricSubgroupAsymptotics.Nonbinary.ZmudFaithfulCharacterProof
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassicalSufficientSimpleIndexReduction
import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientAffineConsumerOrderAssembly
import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientPrimitiveWeightsOrder
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryGoodSylowReductionCurrent
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalSufficientSimpleIndexReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitarySquareSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryRankTwoSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDGoodSylowModelReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDSquareSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityGoodSylowReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourGoodSylowReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityIndexSquareSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6GoodSylowReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourTwistedE6IndexSquaresSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6CompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoIndexSquareSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoGoodSylowReduction
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoIndexSquareSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeG2.CFSGReeGTwoCompleteSufficientSimpleIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyPublished2018PermutationBundle
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.ReeF4.CFSGReeFFourOriginalGoodSylow

/-! The original ReeF4 family is removed from the good-Sylow callback.
The simple-index callback and the four published inputs are unchanged;
this is not a CFSG-only T1 theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGReduction

def RemainingGoodSylowIndexAfterReeFFour (i : CFSG.Index) : Prop :=
  RemainingGoodSylowIndexAfterReeGTwo i ∧
    ∀ (m : ℕ) (hm : 1 ≤ m), i ≠ .reeF4 m hm

theorem goodSylow_callback_after_ReeFFour
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterReeFFour i →
        ∃ p, GoodSylowPrime i.Model p)
    (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model]
    (hn : ¬IsMulCommutative i.Model) (hi : RemainingGoodSylowIndexAfterReeGTwo i) :
    ∃ p, GoodSylowPrime i.Model p := by
  by_cases hree : ∃ (m : ℕ) (hm : 1 ≤ m), i = .reeF4 m hm
  · obtain ⟨m,hm,rfl⟩ := hree
    exact ⟨2,CFSGReeFFourOriginalGoodSylow.original_goodSylowPrime m (by omega)⟩
  · apply remaining i hn
    exact ⟨hi,fun m hm he => hree ⟨m,hm,he⟩⟩

end SymmetricSubgroupAsymptotics.CFSGReduction
