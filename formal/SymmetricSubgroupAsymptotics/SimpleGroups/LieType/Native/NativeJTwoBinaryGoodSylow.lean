import SymmetricSubgroupAsymptotics.Binary.BinaryRecoverySylowPair
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedMatrixIdentities
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoBinaryRecoveryMatrixEquality
import CFSG.Sporadic.J2.Setup
import CFSG.FeitThompson.OddOrderTheorem
import SymmetricSubgroupAsymptotics.GroupTheory.SylowTwoNormalizerOfOddOrderSolvability
import SymmetricSubgroupAsymptotics.GroupTheory.InvertingBinaryCyclicJoin
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime

/-! Binary Sylow-pair generation on the literal native J2 matrix subgroup.
Matrix inclusion replaces old-presentation simplicity. Feit--Thompson supplies
odd-order solvability internally; no classification or old-J2 premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeJTwoBinaryGoodSylow
open CFSGReduction CFSGJankoTwoBinaryRecoveryWords
open CFSGJankoTwoSelectedMatrixIdentities
abbrev G := CFSG.Sporadic.J2.J
private abbrev a : G := CFSG.Sporadic.J2.a
private abbrev b : G := CFSG.Sporadic.J2.b
private def rho : G →* Image := CFSG.Sporadic.J2.J.subtype
private theorem rho_injective : Function.Injective rho := by
  intro x y h
  exact Subtype.ext h
private theorem image_a : rho a = unitA := by
  apply Units.ext
  rfl
private theorem image_b : rho b = unitB := by
  apply Units.ext
  rfl
private theorem oddOrderSolvability :
    SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability := by
  intro H _ _ hH
  exact CFSG.FeitThompson.isSolvable_of_odd_natCard H hH

theorem seed_goodSylowPrime : GoodSylowPrime G 2 := by
  have ha : a ^ 2 = 1 := by
    apply rho_injective
    rw [map_pow, map_one, image_a]
    exact unitA_square
  have hb : b ^ 3 = 1 := by
    apply rho_injective
    rw [map_pow, map_one, image_b]
    exact unitB_cube
  have hAi : unitA⁻¹ = unitA :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using unitA_square)
  have hrotation : (a * (b⁻¹ * a * b)) ^ 12 = 1 := by
    apply rho_injective
    simp only [map_pow, map_mul, map_inv, map_one, image_a, image_b]
    simpa only [CFSG.Models.commWord, hAi, mul_assoc] using commutator_twelfth
  have hrecovery : node034 a b = b := by
    apply rho_injective
    rw [map_node034, image_a, image_b]
    apply Units.ext
    exact (map_node034 (Units.coeHom M) unitA unitB).trans
      CFSGJankoTwoBinaryRecoveryMatrixEquality.recovery_matrix
  exact BinaryRecoverySylowPair.goodSylowPrime oddOrderSolvability a b ha hb
    hrotation hrecovery CFSG.Sporadic.J2.closure_ab

-- Cache the exact existing parent structures before transporting to the
-- native units carrier; this avoids repeated instance normalization.
local instance nativeGroup : Group CFSG.Blueprint.NativeSporadic.J2 := inferInstance
local instance nativeMonoid : Monoid CFSG.Blueprint.NativeSporadic.J2 :=
  nativeGroup.toDivInvMonoid.toMonoid
local instance nativeMulOneClass : MulOneClass CFSG.Blueprint.NativeSporadic.J2 :=
  nativeGroup.toDivInvMonoid.toMonoid.toMulOneClass
local instance nativeMulOne : MulOne CFSG.Blueprint.NativeSporadic.J2 :=
  nativeMulOneClass.toMulOne

set_option maxHeartbeats 1000000 in
set_option diagnostics true in
theorem goodSylowPrime : GoodSylowPrime CFSG.Blueprint.NativeSporadic.J2 2 :=
  CFSGReduction.goodSylowPrime_map (G := G) (H := CFSG.Blueprint.NativeSporadic.J2)
    CFSG.Sporadic.J2.nativeEquiv.symm seed_goodSylowPrime

theorem solubleNormalizerPair :
    SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime
      CFSG.Blueprint.NativeSporadic.J2 2 :=
  SolubleSylowNormalizerGeneration.of_goodSylowPrime goodSylowPrime

end SymmetricSubgroupAsymptotics.NativeJTwoBinaryGoodSylow
