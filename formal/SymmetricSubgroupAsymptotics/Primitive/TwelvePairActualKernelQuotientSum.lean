import SymmetricSubgroupAsymptotics.GroupTheory.FiniteTopBinaryDualKernelGeneratorColdCount
import SymmetricSubgroupAsymptotics.GroupTheory.ScalarFourCentralRawSummedCountOfCold
import SymmetricSubgroupAsymptotics.Binary.BinaryKernelRankTailNumerics
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveTwelveActualQuotientEpimorphisms
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairActualKernelDualSections
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationFunctionSelfDual
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairKernelCard
import SymmetricSubgroupAsymptotics.Capacity.FusionEpimorphismTransport

/-! Exact original-axis bounds for a twelve-pair target. An original
normal subgroup need not lie in the binary kernel; its residual top is
identified with the corresponding quotient of the SAME actual top. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.TwelvePairActualKernelQuotientSum
open Non2UnipotentPrefixFiniteMenu OriginalKernelModuleChart
variable {U : Subgroup (Equiv.Perm (Fin 24))} (F : BinaryPairFrame U (Fin 12))

include F in
theorem original_order_le (ht : Nat.card F.top.range ≤ 2^29) : Nat.card U ≤ 2^41 := by
  have hk : Nat.card F.kernelSpace ≤ 2^12 := by
    have hh := Nat.card_le_card_of_injective
      (Subtype.val : F.kernelSpace → (Fin 12 → ZMod 2)) Subtype.val_injective
    have hf : Nat.card (Fin 12 → ZMod 2)=2^12 := by
      rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]
    rwa [hf] at hh
  rw [←F.kernelSpace_card_mul_top]
  exact (Nat.mul_le_mul hk ht).trans_eq (by rw [←pow_add])

end SymmetricSubgroupAsymptotics.TwelvePairActualKernelQuotientSum
