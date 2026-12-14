import CFSG.FeitThompson.OddOrderTheorem
import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomMonsterY443BinaryFacts

/-! Intended ONLY for the common Axiom69/Lean4.35 environment after the local
generic modules have been transported there. This does not assert a4.30
kernel result or introduce a second classification hypothesis. The upstream
closed Feit--Thompson theorem fills the generic adapter internally. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomOddOrderBridge
open CFSGAxiomMonsterY443ElevenGenerators

theorem oddOrderSolvability :
    SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability := by
  intro G _ _ hG
  exact CFSG.FeitThompson.isSolvable_of_odd_natCard G hG

theorem rawDerived_goodSylowPrime [Finite MonsterY443Derived] :
    CFSGReduction.GoodSylowPrime MonsterY443Derived 2 :=
  CFSGAxiomMonsterY443BinaryFacts.goodSylowPrime oddOrderSolvability

theorem quotient_goodSylowPrime {G : Type} [Group G] [Finite G]
    (q : MonsterY443Derived →* G) (hq : Function.Surjective q) :
    CFSGReduction.GoodSylowPrime G 2 :=
  CFSGAxiomMonsterY443BinaryFacts.quotient_goodSylowPrime oddOrderSolvability q hq

end SymmetricSubgroupAsymptotics.CFSGAxiomOddOrderBridge
