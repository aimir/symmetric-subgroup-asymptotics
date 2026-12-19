import SymmetricSubgroupAsymptotics.GroupTheory.ComponentOrderCubeWreathNumerics

/-! Scalar budgets for the orthogonal point-radical route. These statements
do not assert the separate natural-orbit or proper-index theorems. There
is no extra characteristic-prime multiplier in either index budget.
One exponent dominates the current B, D and twisted-D component bounds.
The binary rank-four orthogonal cases remain excluded explicitly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SymmetricSubgroupAsymptotics.OrthogonalPointRadicalOrderCubeNumerics

def componentExponent (r : ℕ) : ℕ := 2*r^2+3*r+6
def oddIndex (q r : ℕ) : ℕ := (q^(r-1)-1)*q^(r-1)
def minusIndex (q r : ℕ) : ℕ := (q^(r-2)-1)*q^(r-1)

private theorem exponent_double (r : ℕ) (hr : 3 ≤ r) :
    componentExponent (r+1) ≤ 2*componentExponent r := by
  unfold componentExponent
  nlinarith

private theorem star_le_product (q r a : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) (ha : 2 ≤ a) :
    q^r ≤ (q^a-1)*q^(r-1) := by
  have hqa : q^2 ≤ q^a := Nat.pow_le_pow_right (by omega) ha
  have hq2 : q+1 ≤ q^2 := by nlinarith
  have hlo : q ≤ q^a-1 := by omega
  calc
    q^r = q*q^(r-1) := by rw [← pow_succ']; congr 1; omega
    _ ≤ (q^a-1)*q^(r-1) := Nat.mul_le_mul_right _ hlo

/-- The split even-dimensional slice is at least the smaller minus-type
slice, without any extra characteristic-prime factor. -/
theorem minusIndex_le_split (q r : ℕ) (hq : 2 ≤ q) (hr : 4 ≤ r) :
    minusIndex q r ≤ (q^(r-1)-1)*q^(r-2) := by
  have ha : 1 ≤ q^(r-2) := Nat.one_le_pow _ _ (by omega)
  have hp : q^(r-1) = q^(r-2)*q := by
    rw [← pow_succ]
    congr 1
    omega
  have hb : 1 ≤ q^(r-1) := Nat.one_le_pow _ _ (by omega)
  have hmul : q^(r-2) ≤ q^(r-1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  unfold minusIndex
  have hsuba : q^(r-2)-1+1 = q^(r-2) := by omega
  have hsubb : q^(r-1)-1+1 = q^(r-1) := by omega
  nlinarith

theorem minusIndex_ge_thirtyTwo (q r : ℕ) (hq : 2 ≤ q) (hr : 4 ≤ r)
    (hwindow : 3 ≤ q ∨ 5 ≤ r) : 32 ≤ minusIndex q r := by
  have hstar : q^r ≤ minusIndex q r :=
    star_le_product q r (r-2) hq (by omega) (by omega)
  rcases hwindow with hq3 | hr5
  · exact ((by decide : 32 ≤ (3 : ℕ)^4).trans
      ((Nat.pow_le_pow_left hq3 4).trans
        (Nat.pow_le_pow_right (by omega) hr))).trans hstar
  · exact ((by decide : 32 ≤ (2 : ℕ)^5).trans
      ((Nat.pow_le_pow_left hq 5).trans
        (Nat.pow_le_pow_right (by omega) hr5))).trans hstar

end SymmetricSubgroupAsymptotics.OrthogonalPointRadicalOrderCubeNumerics
