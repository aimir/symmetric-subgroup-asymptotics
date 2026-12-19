module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3ResidualClosure
public import SymmetricSubgroupAsymptotics.Capacity.FusionWidthContinuation
public import SymmetricSubgroupAsymptotics.GroupTheory.ForwardEstimateAlgebra

@[expose] public section

/-!
# A complete forward estimate for the residual C3 row

The closed c=1 residual family is placed at its literal complement degree.
The sum of the direct and low kernels has uniform exponential decay, giving
the complete forward-estimate object used by final frontier assembly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

def c3FinalResidualKernelFactor (b : ℕ) : ℝ :=
  c3DirectAxisKernel b + c3TrivialLowKernel b

theorem c3FinalResidualKernelFactor_nonneg (b : ℕ) :
    0 ≤ c3FinalResidualKernelFactor b :=
  add_nonneg (c3DirectAxisKernel_nonneg b) (c3TrivialLowKernel_nonneg b)

theorem c3FinalResidualKernelFactor_eventually :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ b : ℕ in atTop,
      c3FinalResidualKernelFactor b ≤ C * (2 : ℝ) ^ (-κ * (b : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := c3DirectAxisKernel_eventually
  obtain ⟨C₂, hC₂, h₂⟩ := c3TrivialLowKernel_eventually
  refine ⟨C₁ + C₂, 1 / 200, add_pos hC₁ hC₂, by norm_num, ?_⟩
  filter_upwards [h₁, h₂] with b hb₁ hb₂
  have hp : (2 : ℝ) ^ (-(1 / 8 : ℝ) * (b : ℝ)) ≤
      (2 : ℝ) ^ (-(1 / 200 : ℝ) * (b : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  calc
    c3FinalResidualKernelFactor b ≤
        C₁ * (2 : ℝ) ^ (-(1 / 8 : ℝ) * (b : ℝ)) +
          C₂ * (2 : ℝ) ^ (-(1 / 200 : ℝ) * (b : ℝ)) :=
      add_le_add hb₁ hb₂
    _ ≤ C₁ * (2 : ℝ) ^ (-(1 / 200 : ℝ) * (b : ℝ)) +
          C₂ * (2 : ℝ) ^ (-(1 / 200 : ℝ) * (b : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp hC₁.le) le_rfl
    _ = (C₁ + C₂) * (2 : ℝ) ^ (-(1 / 200 : ℝ) * (b : ℝ)) := by ring

/-- One width-three row, supported at the literal complete complement. -/
def c3FinalResidualForwardKernel (n b : ℕ) : ℝ :=
  fusionForwardRow (fun _ : Unit => 3)
    (fun _ => c3FinalResidualKernelFactor) n b

theorem c3FinalResidualForwardKernel_nonneg (n b : ℕ) :
    0 ≤ c3FinalResidualForwardKernel n b :=
  fusionForwardRow_nonneg (fun _ : Unit => 3)
    (fun _ => c3FinalResidualKernelFactor)
    (fun _ => c3FinalResidualKernelFactor_nonneg) n b

theorem c3FinalResidualForwardKernel_decay :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      (∑ b ∈ Finset.range n, c3FinalResidualForwardKernel n b) ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  fusionForwardRow_decay (fun _ : Unit => 3)
    (fun _ => c3FinalResidualKernelFactor) (fun _ => by norm_num)
    (fun _ => c3FinalResidualKernelFactor_eventually)

/-- Ambient-degree form of the complete final residual C3 family. -/
def c3FinalResidualRatio (n : ℕ) : ℝ :=
  if 3 ≤ n then
    (Nat.card (FusionOrbitFamily ternaryRegularAction
      (FusionAcceptedOrbitPredicate ternaryRegularAction
        (C3FinalResidualPredicate (n-3)))) : ℝ) / exactBenchmark n
  else 0

end SymmetricSubgroupAsymptotics

end
