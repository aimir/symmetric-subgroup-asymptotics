import CFSG.Sporadic.HS.Group
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FiniteTwoPowerGoodSylow

/-! Generator powers and binary Sylow generation with abstract certificate data.
The matrix inclusions and native seed equivalence are specialized only after
the proofs have been elaborated with symbolic VecData and BaseFacts. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SmallBinarySeedGeneratorPowers

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CFSGReduction

def rho (D : VecData) : J D →* Matrix (Fin D.d) (Fin D.d) (ZMod 2) :=
  (Units.coeHom _).comp (J D).subtype

theorem rho_injective (D : VecData) : Function.Injective (rho D) := by
  intro x y h
  exact Subtype.ext (Units.ext h)

theorem a_pow (D : VecData) (hfacts : BaseFacts D) : (a D) ^ D.expA = 1 := by
  apply rho_injective D
  rw [map_pow, map_one]
  change (((a D : J D) : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) ^ D.expA = 1
  rw [a_val hfacts]
  exact mA_pow hfacts

theorem b_pow (D : VecData) (hfacts : BaseFacts D) : (b D) ^ D.expB = 1 := by
  apply rho_injective D
  rw [map_pow, map_one]
  change (((b D : J D) : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) ^ D.expB = 1
  rw [b_val hfacts]
  exact mB_pow hfacts

theorem seed_goodSylowTwo (D : VecData) (hfacts : BaseFacts D)
    (hodd : SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability)
    (k l : ℕ) (hA : D.expA = 2 ^ k) (hB : D.expB = 2 ^ l) :
    GoodSylowPrime (J D) 2 := by
  have ha : (a D) ^ (2 ^ k) = 1 := by
    simpa only [hA] using a_pow D hfacts
  have hb : (b D) ^ (2 ^ l) = 1 := by
    simpa only [hB] using b_pow D hfacts
  exact FiniteTwoPowerGoodSylow.goodSylowTwo_of_two_power_generators
    hodd (a D) (b D) k l ha hb (closure_ab D)

theorem native_seed_goodSylowTwo (D : VecData) (hfacts : BaseFacts D)
    (hodd : SylowTwoNormalizerOfOddOrderSolvability.OddOrderSolvability)
    (k l : ℕ) (hA : D.expA = 2 ^ k) (hB : D.expB = 2 ^ l) :
    GoodSylowPrime
      (CFSG.Blueprint.NativeSporadic.seedMonoid 2 D.d 1 D.seedA D.seedB)ˣ 2 :=
  CFSGReduction.goodSylowPrime_map (seedEquiv hfacts).symm
    (seed_goodSylowTwo D hfacts hodd k l hA hB)

end SymmetricSubgroupAsymptotics.SmallBinarySeedGeneratorPowers
