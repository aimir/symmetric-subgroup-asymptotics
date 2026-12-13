module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourFieldTwoOrdinaryCoarse
public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteModelPrimitiveOrdinaryBudget
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.PolynomialRankExponentialDegreeCeiling

@[expose] public section

/-! Every factor count for the SAME actual native F4(2) simple factor.
This replaces its coarse consumer directly, without asserting rank two. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFFourFieldTwoAllFactorCoarse
open PrimitiveSocleRawStructure CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X) (K : Type) [Field K] [Finite K]

theorem exponential_degree (hK : Nat.card K = 2)
    (e : D.Simple ≃* adjointGroup .F4 K) : 28^D.factorCount ≤ Nat.card X := by
  letI : IsSimpleGroup (adjointGroup .F4 K) := e.symm.isSimpleGroup
  obtain ⟨ell, hell⟩ := exists_leastProperIndex D.Simple
  have he := TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell
  have h28 := NativeFFourFieldTwoOrdinaryCoarse.least_index_ge_twenty_eight K hK ell he
  have hs : 28^2 ≤ Nat.card D.Simple := by
    have hh := NativeGTwoFFourLeastIndexSquare.f4_square K ell he
    rw [← Nat.card_congr e.toEquiv] at hh
    exact (Nat.pow_le_pow_left h28 2).trans hh.le
  rcases D.indexForm with ⟨H,hH,hdegree⟩ | ⟨a,hka,hdegree⟩
  · rw [hdegree]
    exact Nat.pow_le_pow_left (h28.trans (hell.2 H hH)) _
  · rw [hdegree]
    calc
      28^D.factorCount ≤ 28^(2*a) := Nat.pow_le_pow_right (by decide) hka
      _ = (28^2)^a := pow_mul _ _ _
      _ ≤ (Nat.card D.Simple)^a := Nat.pow_le_pow_left hs _

theorem polynomial_rank (hK : Nat.card K = 2)
    (e : D.Simple ≃* adjointGroup .F4 K) :
    MarkedC4.genRank G ≤ 16+D.factorCount+D.factorCount^2 := by
  have hs : MarkedC4.genRank D.Simple ≤ 8 := by
    rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
    exact NativeFFourFieldTwoOrdinaryCoarse.genRank_le_eight K hK
  have ho : Nat.card (Outer D.Simple) ≤ 2 := by
    rw [CFSGReduction.outer_card_congr e]
    exact NativeFFourFieldTwoOrdinaryCoarse.outer_card_le_two K hK
  have hm : ∀ i : Fin 3, ArithmeticFunction.cardFactors i.val ≤ 1 := by decide +kernel
  have hf := hm ⟨Nat.card (Outer D.Simple), by omega⟩
  have hfact := FiniteModelPrimitiveOrdinaryBudget.factorial_cardFactors_le_square D.factorCount
  have hbase := PrimitiveSocleIsotypicOrdinaryCompression.genRank_le_twice_simple_add_quotient D
  have hquot := PrimitiveSocleStrictOuterOrdinaryRecurrence.quotient_genRank_le_outer_multiplicity D
  have hmul := Nat.mul_le_mul_left D.factorCount hf
  simp only [mul_one] at hmul
  omega

theorem genRank_le_ceiling (hK : Nat.card K = 2)
    (e : D.Simple ≃* adjointGroup .F4 K) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  by_cases hk : D.factorCount = 1
  · exact NativeFFourFieldTwoOrdinaryCoarse.one_factor_genRank_le_ceiling K D hK e hk
  · have hk2 : 2 ≤ D.factorCount := by have hh := D.factorCount_pos; omega
    exact PolynomialRankExponentialDegreeCeiling.rank_le_ceiling D.factorCount (Nat.card X)
      (MarkedC4.genRank G) hk2 (exponential_degree D K hK e) (polynomial_rank D K hK e)

end SymmetricSubgroupAsymptotics.NativeFFourFieldTwoAllFactorCoarse
