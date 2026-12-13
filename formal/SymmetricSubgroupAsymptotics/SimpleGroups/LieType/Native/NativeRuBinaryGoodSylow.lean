import CFSG.Sporadic.Ru
import CFSG.FeitThompson.OddOrderTheorem
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FiniteTwoPowerGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.SmallBinarySeedGeneratorPowers

/-! Actual Ru certificate powers 2 and 4 give binary Sylow generation.
No old Ru model, simplicity, recognition or classification premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeRuBinaryGoodSylow
open CFSG.Sporadic.SmallF2 CFSGReduction
abbrev D := CFSG.Sporadic.Ru.Native.ruData
abbrev Seed := J D
abbrev M := CFSG.Blueprint.NativeSporadic.Ru

def nativeEquivSeed : M ≃* Seed := seedEquiv CFSG.Sporadic.Ru.ruFacts.toBaseFacts

def rho : Seed →* Matrix (Fin D.d) (Fin D.d) (ZMod 2) :=
  SmallBinarySeedGeneratorPowers.rho D

theorem rho_injective : Function.Injective rho :=
  SmallBinarySeedGeneratorPowers.rho_injective D

theorem first_square : (a D) ^ 2 = 1 :=
  SmallBinarySeedGeneratorPowers.a_pow D CFSG.Sporadic.Ru.ruFacts.toBaseFacts

theorem second_fourth : (b D) ^ 4 = 1 :=
  SmallBinarySeedGeneratorPowers.b_pow D CFSG.Sporadic.Ru.ruFacts.toBaseFacts

private theorem oddOrderSolvability :
    SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability := by
  intro G _ _ hG
  exact CFSG.FeitThompson.isSolvable_of_odd_natCard G hG

theorem seed_goodSylowPrime : GoodSylowPrime Seed 2 :=
  SmallBinarySeedGeneratorPowers.seed_goodSylowTwo D CFSG.Sporadic.Ru.ruFacts.toBaseFacts
    oddOrderSolvability 1 2 rfl rfl

theorem goodSylowPrime : GoodSylowPrime M 2 :=
  SmallBinarySeedGeneratorPowers.native_seed_goodSylowTwo D
    CFSG.Sporadic.Ru.ruFacts.toBaseFacts oddOrderSolvability 1 2 rfl rfl

theorem solubleNormalizerPair :
    SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime M 2 :=
  SolubleSylowNormalizerGeneration.of_goodSylowPrime goodSylowPrime
end SymmetricSubgroupAsymptotics.NativeRuBinaryGoodSylow
