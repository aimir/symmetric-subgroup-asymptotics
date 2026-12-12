module

public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic

/-! Expose only the two actual Co3 seed strings and their native carrier
view. The literals below are the pinned native include_str contents, not
new guessed generators or a reconstruction of the native group definition.
The equalities are proved against the actual owning upstream module. -/
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamCoThreeMatrixSeeds
open CFSG.Blueprint.NativeSporadic

@[expose] def firstSeed : String := " 1     2    22    22\n1000100110100111011011\n0010011000111110101011\n0001000111000101100010\n0001111110111010101101\n1010000011011011010100\n1100000010001111111001\n1001001101101101001000\n1110000000001000010001\n1010000000011110010011\n1000001010001101111000\n0110110111101010100001\n1001110000111001010011\n0111110010010110000000\n1010001010011100001000\n0110100100101011011011\n0101110111010101100101\n1101100110001000100110\n1000100100110010001011\n1000100010100001101011\n0100011010011011011100\n1100101000100101111110\n0101100100100001100011\n"

@[expose] def secondSeed : String := " 1     2    22    22\n0101010100000001000001\n1101100010000010100110\n1110100000110010100100\n1100011100010110011000\n1110101101110111111110\n1111011011000111001000\n1100001110001111101101\n1110100001110010100110\n1100000100111111101101\n1011100011110000000100\n1000001010010000110100\n1011110000110011110110\n1111100011010010100100\n0111111011111011010011\n1010011000111001110000\n0001110010000011101000\n1100100101011110100001\n0001110111000010111000\n1111100110110100101001\n1011100100011011011001\n0000100000111110100110\n1110010100011100011100\n"

theorem firstSeed_eq : Co3Seed1 = firstSeed := by rfl
theorem secondSeed_eq : Co3Seed2 = secondSeed := by rfl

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
def toLiteral : Co3 ≃* (seedMonoid 2 22 1 firstSeed secondSeed)ˣ :=
  seedTransport 2 22 1 firstSeed_eq secondSeed_eq

theorem toLiteral_value (x : Co3) :
    ((toLiteral x : seedMonoid 2 22 1 firstSeed secondSeed) :
      Matrix (Fin 22) (Fin 22) (ZMod 2)) =
    ((x : seedMonoid 2 22 1 Co3Seed1 Co3Seed2) :
      Matrix (Fin 22) (Fin 22) (ZMod 2)) :=
  seedTransport_value 2 22 1 firstSeed_eq secondSeed_eq x

end SymmetricSubgroupAsymptotics.UpstreamCoThreeMatrixSeeds
