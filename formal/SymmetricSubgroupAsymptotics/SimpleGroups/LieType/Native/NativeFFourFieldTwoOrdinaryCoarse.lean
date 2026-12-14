module

public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleOneFactorRootStarOrdinaryTail
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeChevalleyRootOrdinaryGenerators
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoFFourLeastIndexSquare
public import SymmetricSubgroupAsymptotics.SimpleGroups.NativeGTwoFFourOuterOrder
public import SymmetricSubgroupAsymptotics.GroupTheory.SimpleLeastIndexStrictOrdinaryGenerators
public import SymmetricSubgroupAsymptotics.GroupTheory.IntegerLogSquareRootCeilingCertificate
public import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyCoarseCeilingMonotonicity

@[expose] public section

/-! Field-two F4 coarse ordinary generation, separately from two-generation.
The actual order's 2-part forces least proper index at least 28. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFFourFieldTwoOrdinaryCoarse
open CFSG.Timmesfeld.ExceptionalOrders
open PrimitiveSocleRawStructure CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
variable (K : Type) [Field K] [Finite K]

theorem genRank_le_eight (hK : Nat.card K = 2) :
    MarkedC4.genRank (adjointGroup .F4 K) ≤ 8 := by
  have hh := NativeChevalleyRootOrdinaryGenerators.genRank_le_twice_rank_log .F4 K
  rw [hK] at hh
  norm_num [Tag.rank] at hh ⊢
  exact hh

theorem outer_card_le_two (hK : Nat.card K = 2) :
    Nat.card (Outer (adjointGroup .F4 K)) ≤ 2 := by
  simpa only [mul_one] using! NativeGTwoFFourOuterOrder.f4_card_le 2 1
    (by decide) (by decide) K (by simpa using! hK)

theorem least_index_ge_twenty_eight [IsSimpleGroup (adjointGroup .F4 K)]
    (hK : Nat.card K = 2) (ell : ℕ)
    (hell : LeastProperIndex (adjointGroup .F4 K) ell) : 28 ≤ ell := by
  letI := finite_modGL (τ := Tag.F4) (K := K)
  have horder : 2^24 ∣ Nat.card (adjointGroup .F4 K) := by
    rw [card_adjointGroup_F4, hK]
    norm_num [CFSG.Open.ordF4]
  have hd := horder.trans
    (SimpleLeastIndexStrictOrdinaryGenerators.card_dvd_factorial (adjointGroup .F4 K) ell hell)
  have hsmall : ∀ i : Fin 28, ¬ (2^24 ∣ i.val.factorial) := by decide +kernel
  by_contra hh
  exact hsmall ⟨ell, by omega⟩ hd

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

theorem one_factor_genRank_le_nine (hK : Nat.card K = 2)
    (e : D.Simple ≃* adjointGroup .F4 K) (hk : D.factorCount = 1) :
    MarkedC4.genRank G ≤ 9 := by
  have hs : MarkedC4.genRank D.Simple ≤ 8 := by
    rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
    exact genRank_le_eight K hK
  have ho : Nat.card (Outer D.Simple) ≤ 2 := by
    rw [CFSGReduction.outer_card_congr e]
    exact outer_card_le_two K hK
  have hm : ∀ i : Fin 3, ArithmeticFunction.cardFactors i.val ≤ 1 := by decide +kernel
  have hf : ArithmeticFunction.cardFactors (Nat.card (Outer D.Simple)) ≤ 1 :=
    hm ⟨Nat.card (Outer D.Simple), by omega⟩
  have hr := PrimitiveSocleOneFactorOrdinaryRecurrence.genRank_le_simple_add_outer_multiplicity D hk
  omega

theorem one_factor_genRank_le_ceiling (hK : Nat.card K = 2)
    (e : D.Simple ≃* adjointGroup .F4 K) (hk : D.factorCount = 1) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  letI : IsSimpleGroup (adjointGroup .F4 K) := e.symm.isSimpleGroup
  obtain ⟨ell, hell⟩ := exists_leastProperIndex D.Simple
  have hn : 28 ≤ Nat.card X :=
    (least_index_ge_twenty_eight K hK ell
      (TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell)).trans
      (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)
  have h28 : 9 ≤ traceyPermutationGeneratorCeiling 28 := by
    exact IntegerLogSquareRootCeilingCertificate.le_ceil_of_square 28 1 5 9
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (one_factor_genRank_le_nine K D hK e hk).trans
    (h28.trans (TraceyCoarseCeilingMonotonicity.ceiling_mono (by decide) hn))

end SymmetricSubgroupAsymptotics.NativeFFourFieldTwoOrdinaryCoarse
