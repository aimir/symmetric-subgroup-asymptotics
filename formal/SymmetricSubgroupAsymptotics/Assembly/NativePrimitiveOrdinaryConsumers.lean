module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeFiniteSporadicData
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeJTwoSufficientIndex
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeRuNumerical
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeThompsonNumerical
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTwoGenerationBasic
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairOrdinary
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoTwoGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeFFourTwoGenerationExceptTwo
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoFFourLeastIndexSquare
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeFFourFieldTwoAllFactorCoarse
public import CFSG.Sporadic.Ru
public import CFSG.Sporadic.Th.KernelSimple

@[expose] public section

/-! Primitive ordinary consumers using only the required generation and
index proofs. The broader native payload also supplies Sylow-normalizer
and bounded-degree data; those are not inputs to this primitive estimate.
Every model, equivalence, and strictly-smaller induction premise is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativePrimitiveOrdinaryConsumers
open PrimitiveSocleRawStructure TraceyStrictlySmallerTransitiveActions

set_option maxHeartbeats 800000 in
private theorem j2_pair : CFSGGeneration.TwoGenerated CFSG.Blueprint.NativeSporadic.J2 :=
  CFSGGeneration.of_mulEquiv CFSG.Sporadic.J2.nativeEquiv.symm
    (CFSGGeneration.closure_pair CFSG.Sporadic.Bridge.J2.uA CFSG.Sporadic.Bridge.J2.uB)

private theorem ru_pair : CFSGGeneration.TwoGenerated CFSG.Blueprint.NativeSporadic.Ru :=
  @CFSGGeneration.of_mulEquiv
    (CFSG.Sporadic.SmallF2.J CFSG.Sporadic.Ru.Native.ruData)
    (inferInstance : Group (CFSG.Sporadic.SmallF2.J CFSG.Sporadic.Ru.Native.ruData))
    CFSG.Blueprint.NativeSporadic.Ru (inferInstance : Group CFSG.Blueprint.NativeSporadic.Ru)
    CFSG.Sporadic.RuSchreier.ruSeedEquiv.symm
    (CFSGGeneration.closure_pair
      (CFSG.Sporadic.SmallF2.gA CFSG.Sporadic.Ru.Native.ruData)
      (CFSG.Sporadic.SmallF2.gB CFSG.Sporadic.Ru.Native.ruData))

private theorem th_pair : CFSGGeneration.TwoGenerated CFSG.Blueprint.NativeSporadic.Th :=
  @CFSGGeneration.of_mulEquiv CFSG.Sporadic.Th.J
    (inferInstance : Group CFSG.Sporadic.Th.J) CFSG.Blueprint.NativeSporadic.Th
    (inferInstance : Group CFSG.Blueprint.NativeSporadic.Th)
    CFSG.Sporadic.Th.thEquivJ.symm
    (CFSGGeneration.closure_pair CFSG.Sporadic.Th.gA CFSG.Sporadic.Th.gB)

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X)

theorem finite_genRank_le_ceiling (j : CFSGNativeFiniteSporadicData.Index)
    (e : D.Simple ≃* CFSGNativeFiniteSporadicData.Model j)
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  cases j with
  | j2 =>
    exact NativeFinitePairOrdinary.primitive_from_pair D e j2_pair
      NativeJTwoSufficientIndex.sufficient_index hbelow
  | ru =>
    exact NativeFinitePairOrdinary.primitive_from_pair D e ru_pair
      NativeRuNumerical.sufficient_index hbelow
  | th =>
    exact NativeFinitePairOrdinary.primitive_from_pair D e th_pair
      NativeThompsonNumerical.sufficient_index hbelow

theorem g2_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := e.symm.isSimpleGroup
  exact NativeFinitePairOrdinary.primitive_from_pair D e (TauCetiNativeGTwoTwoGeneration.twoGenerated q hv)
    (TauCetiNativeGTwoFFourLeastIndexSquare.g2_sufficient_index q hv) hbelow

theorem f4_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  by_cases hq : q.card = 2
  · exact TauCetiNativeFFourFieldTwoAllFactorCoarse.genRank_le_ceiling D q hv hq e
  · let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
    have hK : Nat.card d.fixedField = q.card :=
      d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
    letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
      rw [hK, TauCeti.PrimePower.card_def]
      exact pow_ne_zero _ q.prime_p.ne_zero)
    have h3 : 3 ≤ q.card := by
      have hh := Finite.one_lt_card (α := d.fixedField)
      omega
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := e.symm.isSimpleGroup
    exact NativeFinitePairOrdinary.primitive_from_pair D e (TauCetiNativeFFourTwoGenerationExceptTwo.twoGenerated q hv h3)
      (TauCetiNativeGTwoFFourLeastIndexSquare.f4_sufficient_index q hv) hbelow


end SymmetricSubgroupAsymptotics.NativePrimitiveOrdinaryConsumers
