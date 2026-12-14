import SymmetricSubgroupAsymptotics.Primitive.OriginalNonaffineBlockSocleOrdinaryCost
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteModelPrimitiveOrdinaryBudget
import SymmetricSubgroupAsymptotics.Assembly.EightHeadBinaryOuterBlockScaling
import SymmetricSubgroupAsymptotics.Primitive.NonaffineLocalLargeDegreeOrdinaryAggregate

/-! The original imprimitive source is retained; only its genuinely smaller
transitive top uses induction. The concrete native F4(2) consumer supplies
rank eight, outer order at most two, and its actual least-index packet.
No global permutation bound or model recognition is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OriginalEightHeadBinaryOuterOrdinaryStep
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions
open OriginalBlockOrdinaryCompressionState ActualWreathChiefUnitMinimumRate
open ActualWreathPrimitiveSocleOuterOrdinaryCost

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]

local instance fibreNontrivial : Nontrivial block.Fibre :=
  Finite.one_lt_card_iff_nontrivial.mp (by have h := block.degrees_ge_two.1; omega)
local instance stateComponentAction : MulAction (initialState J block).D block.Fibre :=
  inferInstanceAs (MulAction block.Component block.Fibre)
local instance stateComponentFaithful : FaithfulSMul (initialState J block).D block.Fibre :=
  inferInstanceAs (FaithfulSMul block.Component block.Fibre)
local instance stateComponentPrimitive : MulAction.IsPreprimitive (initialState J block).D block.Fibre :=
  block.component_preprimitive

variable (D : NonaffineData block.Component block.Fibre)

private theorem power_le_degree (ell : ℕ) (hell : LeastProperIndex D.Simple ell)
    (hl : 28 ≤ ell) (horder : ell^2 < Nat.card D.Simple) :
    28^D.factorCount ≤ Nat.card block.Fibre := by
  rcases D.indexForm with ⟨H,hH,he⟩ | ⟨a,hka,he⟩
  · rw [he]
    exact Nat.pow_le_pow_left (hl.trans (hell.2 H hH)) _
  · rw [he]
    calc
      _ ≤ 28^(2*a) := Nat.pow_le_pow_right (by decide) hka
      _ = (28^2)^a := pow_mul _ _ _
      _ ≤ (Nat.card D.Simple)^a := Nat.pow_le_pow_left
        ((Nat.pow_le_pow_left hl 2).trans horder.le) _

/-- Structural local facts concern the selected SAME factor. No fitted
inequality is supplied; the uniform scalar bounds are proved below. -/
theorem genRank_le_ceiling (i : block.Points)
    (hhead : MarkedC4.genRank D.Simple ≤ 8)
    (houter : Nat.card (Outer D.Simple) ≤ 2)
    (ell : ℕ) (hell : LeastProperIndex D.Simple ell) (hl : 28 ≤ ell)
    (horder : ell^2 < Nat.card D.Simple)
    (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  let r := Nat.card block.Fibre
  let t := Nat.card block.Points
  let H : ℕ := if D.factorCount=1 then 8 else 16
  let B := outerMultiplicity (initialState J block) D
  have ht : 2 ≤ t := block.degrees_ge_two.2
  have hr : 2 ≤ r := block.degrees_ge_two.1
  have hr28 : 28 ≤ r := hl.trans
    (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)
  have hm : ∀ i : Fin 3, ArithmeticFunction.cardFactors i.val ≤ 1 := by decide +kernel
  have hmult := hm ⟨Nat.card (Outer D.Simple),by omega⟩
  have hB : B ≤ D.factorCount+ArithmeticFunction.cardFactors D.factorCount.factorial := by
    have hh := Nat.mul_le_mul_left D.factorCount hmult
    simpa only [B,outerMultiplicity,mul_one] using!
      Nat.add_le_add_right hh (ArithmeticFunction.cardFactors D.factorCount.factorial)
  have htop : (MarkedC4.genRank block.Top : ℝ) ≤ traceyPermutationGeneratorCeiling t := by
    letI : MulAction.IsPretransitive block.Top block.Points := block.top_pretransitive
    exact_mod_cast rank_of_faithful_transitive_action n hbelow block.Top block.Points
      block.degrees_ge_two.2 (by simpa only [Nat.card_fin] using! block.degrees_lt.2)
  have hsource : (MarkedC4.genRank J : ℝ) ≤ (H : ℝ)+(B : ℝ)*rate t+
      traceyPermutationGeneratorCeiling t := by
    have hheadR : (MarkedC4.genRank D.Simple : ℝ) ≤ 8 := by exact_mod_cast hhead
    by_cases hk : D.factorCount=1
    · have hI : 2 ≤ Fintype.card block.Points := by
        simpa only [Fintype.card_eq_nat_card] using! ht
      have hs := genRank_le_simple_add_outer_rate_of_one_factor
        (initialState J block) D i hI hk
      simp only [Fintype.card_eq_nat_card] at hs
      change (MarkedC4.genRank J : ℝ) ≤ (MarkedC4.genRank D.Simple : ℝ)+
        (B : ℝ)*rate t+MarkedC4.genRank block.Top at hs
      have hH : H=8 := if_pos hk
      rw [hH]
      norm_num only [Nat.cast_ofNat]
      linarith only [hs,hheadR,htop]
    · have hs := OriginalNonaffineBlockSocleOrdinaryCost.source_genRank_le_socle_cost J block D i
      change (MarkedC4.genRank J : ℝ) ≤ 2*(MarkedC4.genRank D.Simple : ℝ)+
        (B : ℝ)*rate t+MarkedC4.genRank block.Top at hs
      have hH : H=16 := if_neg hk
      rw [hH]
      norm_num only [Nat.cast_ofNat]
      linarith only [hs,hheadR,htop]
  have hH16 : H ≤ 16 := by dsimp only [H]; split_ifs <;> omega
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hreal : (MarkedC4.genRank J : ℝ) ≤
      (r : ℝ)*(t : ℝ)/Real.sqrt (Real.logb 2 ((r : ℝ)*(t : ℝ))) := by
    by_cases hlarge : 1024 ≤ r
    · have hp := FiniteModelPrimitiveOrdinaryBudget.two_pow_factorCount_le_degree D
      have hklog : (D.factorCount : ℝ) ≤ Real.logb 2 (r : ℝ) := by
        have hh := IntegerLogSquareRootCeilingCertificate.log_lower r 1 D.factorCount
          (by omega) (by decide) (by simpa only [pow_one] using! hp)
        simpa only [Nat.cast_one,div_one] using! hh
      have hbNat : B ≤ D.factorCount+D.factorCount^2 :=
        hB.trans (Nat.add_le_add_left
          (FiniteModelPrimitiveOrdinaryBudget.factorial_cardFactors_le_square _) _)
      have hbR : (B : ℝ) ≤ (D.factorCount : ℝ)+(D.factorCount : ℝ)^2 := by exact_mod_cast hbNat
      have hL : 0 ≤ Real.logb 2 (r : ℝ) := (Nat.cast_nonneg D.factorCount).trans hklog
      have hb : (B : ℝ) ≤ (Real.logb 2 (r : ℝ))^2+5*Real.logb 2 (r : ℝ) := by
        have hh := (sq_le_sq₀ (Nat.cast_nonneg D.factorCount) hL).mpr hklog
        nlinarith only [hbR,hh,hL,hklog]
      have hroot : (8 : ℝ) ≤ Real.sqrt (r : ℝ) := by
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        have hrR : (1024 : ℝ) ≤ r := by exact_mod_cast hlarge
        nlinarith only [hrR]
      have hH : (H : ℝ) ≤ 2*Real.sqrt (r : ℝ) := by
        have hh : (H : ℝ) ≤ 16 := by exact_mod_cast hH16
        linarith only [hh,hroot]
      have hc := NonaffineLocalLargeDegreeOrdinaryAggregate.square_root_cost_le r t hlarge ht
        (B : ℝ) hB0 hb
      have hh : (MarkedC4.genRank J : ℝ) ≤ 2*Real.sqrt (r : ℝ)+
          (B : ℝ)*rate t+traceyPermutationGeneratorCeiling t := by
        linarith only [hsource,hH]
      exact hh.trans hc
    · have hsmall : r < 1024 := by omega
      have hp := power_le_degree J block D ell hell hl horder
      have hband : (28 ≤ r ∧ (H : ℝ) ≤ 8 ∧ (B : ℝ) ≤ 1) ∨
          (60 ≤ r ∧ (H : ℝ) ≤ 16 ∧ (B : ℝ) ≤ 3) := by
        by_cases hk : D.factorCount=1
        · have hH : H=8 := if_pos hk
          have hB1 : B ≤ 1 := by
            have hh := hB
            rw [hk] at hh
            norm_num at hh
            exact hh
          exact Or.inl ⟨hr28,by rw [hH]; norm_num,by exact_mod_cast hB1⟩
        · have hk2 : 2 ≤ D.factorCount := by have hh := D.factorCount_pos; omega
          have hk3 : D.factorCount < 3 := by
            by_contra hh
            have hh3 : 28^3 ≤ 28^D.factorCount := Nat.pow_le_pow_right (by decide) (by omega)
            have hbad := hh3.trans hp
            change 21952 ≤ r at hbad
            omega
          have hkEq : D.factorCount=2 := by omega
          have hB3 : B ≤ 3 := by
            have hh := hB
            rw [hkEq] at hh
            norm_num at hh
            exact hh
          have hr60 : 60 ≤ r := by
            have hh := hp
            rw [hkEq] at hh
            norm_num at hh
            omega
          exact Or.inr ⟨hr60,by exact_mod_cast hH16,by exact_mod_cast hB3⟩
      exact hsource.trans (EightHeadBinaryOuterBlockScaling.small_local_cost_le
        r t hr hsmall ht (H : ℝ) (B : ℝ) (by positivity) hB0 hband)
  have hproduct : r*t=n := by simpa only [Nat.card_fin] using! block.degree_product
  have hproductR : (r : ℝ)*(t : ℝ)=(n : ℝ) := by exact_mod_cast hproduct
  rw [hproductR] at hreal
  have hh := hreal.trans (Nat.le_ceil ((n : ℝ)/Real.sqrt (Real.logb 2 (n : ℝ))))
  change (MarkedC4.genRank J : ℝ) ≤ (traceyPermutationGeneratorCeiling n : ℝ) at hh
  exact_mod_cast hh

end SymmetricSubgroupAsymptotics.OriginalEightHeadBinaryOuterOrdinaryStep
