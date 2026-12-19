import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleSixToTenSharpCFSGReduction
import SymmetricSubgroupAsymptotics.Primitive.NaturalDegreeFiveSocleOrdinaryGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineNineOrdinaryGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeEightSubnormalOrdinaryGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.SmallFourPointOrdinaryGenerators

/-! The ORIGINAL primitive sharp ordinary-generator reduction throughout
4..21. Every actual affine profile is paid except degree16, using its
literal prime-power degree and actual complement/translation generators.
Every nonaffine Lie factor is paid by the checked small-index/head/outer
arguments. The only residuals are an actual affine profile at16 or actual
Tits/sporadic factor data. No induction, current-degree Tracey/MN bound,
primitive action catalogue, or new model callback is assumed. The
imprimitive affine sharp problem is separate from this theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PrimitiveBoundedSharpCFSGReduction
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
open PrimitiveSocleLargeOneFactorOrdinaryCFSGReduction

theorem two_le_sharpFloor_four : 2 ≤ sharpFloor 4 :=
  TinyPrimeTopSharpFloorNumerics.le_sharpFloor_of_square 4 2 2 (by decide)
    (TinyPrimeTopSharpFloorNumerics.log_le_of_pow 4 2 (by decide) (by decide)) (by decide)

/-- Pure prime-power arithmetic, not a classification of group actions. -/
theorem prime_power_band (p d n : ℕ) (hp : p.Prime) (heq : n = p^d)
    (hlo : 4 ≤ n) (hhi : n ≤ 21) :
    n.Prime ∨ n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 16 := by
  have hdpos : 1 ≤ d := by
    by_contra hh
    have hd0 : d = 0 := by omega
    rw [hd0,pow_zero] at heq
    omega
  by_cases hd1 : d = 1
  · exact Or.inl (by simpa only [heq,hd1,pow_one] using! hp)
  have hd2 : 2 ≤ d := by omega
  have hp5 : p < 5 := by
    by_contra hh
    have hb := (Nat.pow_le_pow_left (show 5 ≤ p by omega) 2).trans
      (Nat.pow_le_pow_right hp.pos hd2)
    rw [← heq] at hb
    norm_num at hb
    omega
  have hcases : p = 2 ∨ p = 3 := by
    have hp2 := hp.two_le
    have hp4 : p ≠ 4 := by intro h; rw [h] at hp; norm_num at hp
    omega
  rcases hcases with rfl | rfl
  · have hdle : d ≤ 4 := by
      by_contra hh
      have hb : 32 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ d)
      rw [← heq] at hb
      omega
    have hc : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hc with h | h | h
    · exact Or.inr (Or.inl (by simpa only [h] using! heq))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [h] using! heq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [h] using! heq))))
  · have hdle : d ≤ 2 := by
      by_contra hh
      have hb : 27 ≤ 3^d := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ d)
      rw [← heq] at hb
      omega
    have hd : d = 2 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [hd] using! heq))))

private theorem two_le_sharpFloor_of_band (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 21) :
    2 ≤ sharpFloor n := by
  by_cases h4 : n = 4
  · subst n
    exact two_le_sharpFloor_four
  by_cases h5 : n = 5
  · subst n
    exact NaturalDegreeFiveSocleOrdinaryGenerators.two_le_sharpFloor_five
  by_cases hsmall : n ≤ 10
  · have hh := PrimitiveSocleSixToTenSharpCFSGReduction.smallRank_le_sharpFloor
      n (by omega) hsmall
    have htwo : 2 ≤ if n ≤ 7 then 3 else 4 := by split_ifs <;> decide
    exact htwo.trans hh
  · exact (by decide : 2 ≤ 5).trans
      (PrimitiveBoundedSharpElevenToTwentyOneCFSGReduction.five_le_sharpFloor_of_band
        n (by omega) hhi)

end SymmetricSubgroupAsymptotics.PrimitiveBoundedSharpCFSGReduction
