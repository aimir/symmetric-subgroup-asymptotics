import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3ResidualForwardEstimate
import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3ActualResidualClosure

/-! The exact existing residual kernel closes after excluding both owner
sectors. Its deleted degree and original complement stay unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics
open Filter
open scoped BigOperators

/-- Ambient-degree form of the complete final residual C3 family. -/
def c3ActualFinalResidualRatio (n : ℕ) : ℝ :=
  if 3 ≤ n then
    (Nat.card (FusionOrbitFamily ternaryRegularAction
      (FusionAcceptedOrbitPredicate ternaryRegularAction
        (C3ActualFinalResidualPredicate (n-3)))) : ℝ) / exactBenchmark n
  else 0

end SymmetricSubgroupAsymptotics

end
