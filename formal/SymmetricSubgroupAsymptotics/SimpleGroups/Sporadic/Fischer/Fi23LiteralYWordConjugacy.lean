import CFSG.YGroups.Defs
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.ThreeArmCoxeterWordConjugacy
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Conj
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23LiteralYWordConjugacy
open CFSG.YGroups CFSG.Certificates.CosetEnumeration
local notation "y" => yGen 4 3 2

private theorem commute_of_pair (i j : ℕ)
    (h : [i,j,i,j] ∈ yRels 4 3 2) : Commute (y i) (y j) := by
  have hp : (y i*y j)*(y i*y j) = 1 := by
    have hh := evalWord_yGen_of_mem h
    simpa only [evalWord_cons, evalWord_nil, mul_one, mul_assoc] using hh
  have hi : (y i*y j)⁻¹ = y i*y j := inv_eq_of_mul_eq_one_right hp
  show y i*y j = y j*y i
  calc
    y i*y j = (y i*y j)⁻¹ := hi.symm
    _ = y j*y i := by rw [mul_inv_rev, yGen_inv, yGen_inv]

def conjugator : YGroup 4 3 2 := y 7*y 6*y 7*y 5*y 6*y 7

theorem word_conjugacy :
    conjugator⁻¹*(y 7*y 6*y 5*y 0*y 1*y 2*y 8)*conjugator =
      y 0*y 5*y 6*y 7*y 1*y 2*y 8 := by
  have hR (j : ℕ) (h1 : Commute (y 1) (y j))
      (h2 : Commute (y 2) (y j)) (h8 : Commute (y 8) (y j)) :
      Commute (y 1*y 2*y 8) (y j) := (h1.mul_left h2).mul_left h8
  have h05 := commute_of_pair 0 6 (by decide +kernel)
  have h07 := commute_of_pair 0 7 (by decide +kernel)
  have h57 := commute_of_pair 5 7 (by decide +kernel)
  have h15 := commute_of_pair 1 5 (by decide +kernel)
  have h25 := commute_of_pair 2 5 (by decide +kernel)
  have h58 := commute_of_pair 5 8 (by decide +kernel)
  have h16 := commute_of_pair 1 6 (by decide +kernel)
  have h26 := commute_of_pair 2 6 (by decide +kernel)
  have h68 := commute_of_pair 6 8 (by decide +kernel)
  have h17 := commute_of_pair 1 7 (by decide +kernel)
  have h27 := commute_of_pair 2 7 (by decide +kernel)
  have h78 := commute_of_pair 7 8 (by decide +kernel)
  simpa only [conjugator, mul_assoc] using
    ThreeArmCoxeterWordConjugacy.conjugacy (y 0) (y 5) (y 6) (y 7) (y 1*y 2*y 8)
      h05 h07 h57 (hR 5 h15 h25 h58.symm) (hR 6 h16 h26 h68.symm)
      (hR 7 h17 h27 h78.symm)

theorem ninth_relation_iff :
    (y 7*y 6*y 5*y 0*y 1*y 2*y 8)^9 = 1 ↔
      (y 0*y 5*y 6*y 7*y 1*y 2*y 8)^9 = 1 := by
  have he := congrArg (fun g : YGroup 4 3 2 => g^9) word_conjugacy
  have hp (w : YGroup 4 3 2) :
      (conjugator⁻¹*w*conjugator)^9 = conjugator⁻¹*w^9*conjugator := by
    simpa only [inv_inv] using (conj_pow (a := conjugator⁻¹) (b := w) (i := 9))
  rw [hp] at he
  constructor
  · intro h
    rw [h] at he
    simpa using he.symm
  · intro h
    rw [h] at he
    apply (MulAut.conj conjugator⁻¹).injective
    simpa only [MulAut.conj_apply, inv_inv, map_one] using he
end SymmetricSubgroupAsymptotics.Fi23LiteralYWordConjugacy
