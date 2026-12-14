import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeJTwoSufficientIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeJTwoHeisenbergFrame
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairOrdinary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeJTwoOrdinaryConsumers
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions
abbrev M := CFSG.Blueprint.NativeSporadic.J2
local instance : Finite M := CFSG.Sporadic.J2.fam_j2_simplicity.1
local instance : IsSimpleGroup M := CFSG.Sporadic.J2.fam_j2_simplicity.2.2

set_option maxHeartbeats 800000 in
theorem twoGenerated : CFSGGeneration.TwoGenerated M :=
  CFSGGeneration.of_mulEquiv CFSG.Sporadic.J2.nativeEquiv.symm
    (CFSGGeneration.closure_pair CFSG.Sporadic.Bridge.J2.uA CFSG.Sporadic.Bridge.J2.uB)

set_option maxHeartbeats 800000 in
theorem least_index_ge_twentySeven (ell : ℕ) (hell : LeastProperIndex M ell) : 27 ≤ ell := by
  haveI : IsSimpleGroup CFSG.Sporadic.J2.J := CFSG.Sporadic.J2.isSimpleGroup_J
  exact NativeJTwoHeisenbergFrame.seed_least_index_ge_twentySeven ell
    (leastProperIndex_of_mulEquiv CFSG.Sporadic.J2.nativeEquiv ell hell)

theorem primitive {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X) (e : D.Simple ≃* M)
    (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) :=
  NativeFinitePairOrdinary.primitive_from_pair D e twoGenerated
    NativeJTwoSufficientIndex.sufficient_index hbelow

theorem block {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (B : OriginalMinimalBlock (A := J) x₀) [Fintype B.Points]
    (D : NonaffineData B.Component B.Fibre) (e : D.Simple ≃* M)
    (i : B.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n :=
  NativeFinitePairOrdinary.block_from_pair J B D e twoGenerated
    NativeJTwoSufficientIndex.sufficient_index
    (fun ell hell => (by decide : 13 ≤ 27).trans (least_index_ge_twentySeven ell hell)) i hbelow
end SymmetricSubgroupAsymptotics.NativeJTwoOrdinaryConsumers
