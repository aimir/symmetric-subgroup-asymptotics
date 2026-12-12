module

public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic

/-! Expose only the two actual Co1 seed strings and their native carrier
view. The literals below are the pinned native include_str contents, not
new guessed generators or a reconstruction of the native group definition.
The equalities are proved against the actual owning upstream module. -/
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
open CFSG.Blueprint.NativeSporadic

@[expose] def firstSeed : String := " 1     2    24    24\n011001001011001001111011\n010010011110110010100001\n010111101000000010101111\n110001101110100101110100\n010101101100110001110110\n101111010000001000001101\n101110001011101001111010\n001010000011101010000001\n010100111100000101110101\n110000000100010111111001\n101001011001101001010110\n101001111110110010101011\n110001100111010000101000\n100101111011101111010111\n100101110110001000101000\n110111110100000111010011\n000111100010000111011001\n100010011110100111101100\n010010101110011101010111\n000010110000001010010001\n001101111000000100101001\n110111111100000110100110\n010101110011101101011101\n010001000000110111111101\n"

@[expose] def secondSeed : String := " 1     2    24    24\n111101000111000010000110\n110110010011011100000111\n000101100001000000101101\n111110010110010010000110\n110000100010010111001110\n100100101010001001100011\n001011001101011010011111\n000110011001110111010111\n000011100110110111110110\n001011110010011110010100\n001000000101010001101001\n110110000101001111001000\n001000110000100001000110\n101011011000110001010100\n010110011111100111011101\n110111100001001101000010\n101101100110011110000011\n111100000110011101001010\n110100111010000010000111\n101100101101010000111111\n010010101010000001000100\n011100100100001110010100\n100110101100010110101000\n101001000010101000100011\n"

theorem firstSeed_eq : Co1Seed1 = firstSeed := by rfl
theorem secondSeed_eq : Co1Seed2 = secondSeed := by rfl

/-- Abstract equality transport keeps the large seed strings out of the
value-preservation proof's definitional equality problem. -/
private def seedTransport (p d mode : ℕ) {a b a' b' : String}
    (ha : a = a') (hb : b = b') :
    (seedMonoid p d mode a b)ˣ ≃* (seedMonoid p d mode a' b')ˣ := by
  subst a'
  subst b'
  exact MulEquiv.refl _

private theorem seedTransport_value (p d mode : ℕ) {a b a' b' : String}
    (ha : a = a') (hb : b = b') (x : (seedMonoid p d mode a b)ˣ) :
    (((seedTransport p d mode ha hb) x : seedMonoid p d mode a' b') :
      Matrix (Fin d) (Fin d) (ZMod p)) =
    ((x : seedMonoid p d mode a b) : Matrix (Fin d) (Fin d) (ZMod p)) := by
  subst a'
  subst b'
  rfl

/-- This identity view uses the ACTUAL native carrier. No group order,
simplicity, recognition or seed invertibility premise occurs. -/
def toLiteral : Co1 ≃* (seedMonoid 2 24 1 firstSeed secondSeed)ˣ :=
  seedTransport 2 24 1 firstSeed_eq secondSeed_eq

theorem toLiteral_value (x : Co1) :
    ((toLiteral x : seedMonoid 2 24 1 firstSeed secondSeed) :
      Matrix (Fin 24) (Fin 24) (ZMod 2)) =
    ((x : seedMonoid 2 24 1 Co1Seed1 Co1Seed2) :
      Matrix (Fin 24) (Fin 24) (ZMod 2)) :=
  seedTransport_value 2 24 1 firstSeed_eq secondSeed_eq x

end SymmetricSubgroupAsymptotics.UpstreamCoOneMatrixSeeds
