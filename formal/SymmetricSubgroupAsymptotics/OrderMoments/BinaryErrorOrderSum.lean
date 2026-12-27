module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark
public import SymmetricSubgroupAsymptotics.Binary.BinaryFamilies

@[expose] public section

/-!
# The order sum of the binary error family

The weighted form of `binaryErrorRatio`: the noncritical fixed-point-free binary subgroups of
`S_{2N}`, each weighted by `|H|^s`, divided by `B_s(2N)`.
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The order sum of the noncritical fixed-point-free binary subgroups of `S_{2N}`. -/
def binaryErrorOrderSum (s N : ℕ) : ℝ :=
  ∑ᶠ H : NoncriticalBinarySubgroups N, (Nat.card H.1 : ℝ) ^ s

def binaryErrorOrderRatio (s N : ℕ) : ℝ :=
  binaryErrorOrderSum s N / weightedBenchmark s (2 * N)

theorem binaryErrorOrderSum_nonneg (s N : ℕ) : 0 ≤ binaryErrorOrderSum s N :=
  finsum_nonneg fun _ ↦ by positivity

theorem binaryErrorOrderRatio_nonneg (s N : ℕ) : 0 ≤ binaryErrorOrderRatio s N :=
  div_nonneg (binaryErrorOrderSum_nonneg s N) (weightedBenchmark_pos s _).le

end SymmetricSubgroupAsymptotics.OrderMoments

end
