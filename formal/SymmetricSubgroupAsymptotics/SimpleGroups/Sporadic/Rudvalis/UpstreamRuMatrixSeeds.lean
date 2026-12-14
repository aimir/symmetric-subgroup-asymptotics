module

public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic

/-! Expose only the two actual Ru seed strings and their native carrier
view. The literals below are the pinned native include_str contents, not
new guessed generators or a reconstruction of the native group definition.
The equalities are proved against the actual owning upstream module. -/
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamRuMatrixSeeds
open CFSG.Blueprint.NativeSporadic

@[expose] def firstSeed : String := " 1     2    28    28                                                            \n1100000110001000000010001010                                                    \n0001100001000011100110001010                                                    \n1011000000111001101111110101                                                    \n1110001101111000000100001010                                                    \n1111011010101000001011001100                                                    \n1100100110001111111001100100                                                    \n1000010000000011111110000011                                                    \n1101010010000111110010101111                                                    \n0001011011100101101001111110                                                    \n1111101111000101111101100000                                                    \n0100000100101111100001010100                                                    \n0110010010100010100111101011                                                    \n0011011001000111011100101010                                                    \n1100110111111100110000111010                                                    \n1100110010101011110110000001                                                    \n0110001010101011110101100010                                                    \n0111010100111110011111000110                                                    \n0010101101100101000110100100                                                    \n0000100100110001101001001000                                                    \n1101100011000101001101111000                                                    \n1011010001010010001110101111                                                    \n1000010011101111001001101010                                                    \n0110010111010001101101100001                                                    \n0010001101001111000011100001                                                    \n1001110111101001111101011010                                                    \n0000101011101110001111001111                                                    \n1000010001010101010000001110                                                    \n0001101110101111011011111110                                                    \n"

@[expose] def secondSeed : String := " 1     2    28    28                                                            \n1100110111110001010100100101                                                    \n0100011010110111101010110000                                                    \n0001001111010100100011001100                                                    \n0001010100101110111100110110                                                    \n1000110000100001011110010010                                                    \n0000010010010100111001110001                                                    \n1100011110000010100001100010                                                    \n1000010010000010100101011001                                                    \n1000010111111100001011000011                                                    \n0011001100110001011010010110                                                    \n0001010111100011001101101000                                                    \n1110001101111110100010001111                                                    \n1110110011111011000000011110                                                    \n1001001111100010100010100101                                                    \n1001100010100010011000001011                                                    \n1101101101110001100100101000                                                    \n0111011110011010011001000100                                                    \n0101001010001100011100000110                                                    \n0000001100000000101110100011                                                    \n0001111011010110101111010111                                                    \n1000010011101111001110110000                                                    \n1000111100110000000101000011                                                    \n1000111101111101010110010011                                                    \n0110010001000111010000101001                                                    \n1010111010110000111001111110                                                    \n0101101110000110010110010000                                                    \n0011001010001101001010110001                                                    \n0011011111110110000001101110                                                    \n"

theorem firstSeed_eq : RuSeed1 = firstSeed := by rfl
theorem secondSeed_eq : RuSeed2 = secondSeed := by rfl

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
def toLiteral : Ru ≃* (seedMonoid 2 28 1 firstSeed secondSeed)ˣ :=
  seedTransport 2 28 1 firstSeed_eq secondSeed_eq

theorem toLiteral_value (x : Ru) :
    ((toLiteral x : seedMonoid 2 28 1 firstSeed secondSeed) :
      Matrix (Fin 28) (Fin 28) (ZMod 2)) =
    ((x : seedMonoid 2 28 1 RuSeed1 RuSeed2) :
      Matrix (Fin 28) (Fin 28) (ZMod 2)) :=
  seedTransport_value 2 28 1 firstSeed_eq secondSeed_eq x

end SymmetricSubgroupAsymptotics.UpstreamRuMatrixSeeds
