import SymmetricSubgroupAsymptotics.GroupTheory.ScalarFourHeadCount
import SymmetricSubgroupAsymptotics.GroupTheory.NaturalFourNormalChains
import SymmetricSubgroupAsymptotics.GroupTheory.NormalGeneratorTypeSharing
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteTopKernelRankHotTail

/-! The complete source sum for an actual central-repeat target. The hot
term keeps every epimorphism, and the cold term counts every finite top map. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.ScalarFourCentralTopCoordinates
open Non2UnipotentPrefixFiniteMenu
variable {Q T : Type} [Group Q] [Group T] [Finite Q] [Finite T] {c d : ℕ}

theorem raw_summed_count_of_cold
    (A theta : ℝ) (hA : 0≤A)
    (hCold : ∀ (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))),
      ¬FiniteTopKernelRankHot T (51/200) J →
      (Nat.card (GroupEpimorphism J Q) : ℝ)≤A*(2 : ℝ)^(theta*b))
    (m : ℕ) (hQ : Nat.card Q≤2^m) (b : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card (GroupEpimorphism J Q) : ℝ)) ≤
      (Nat.factorial b : ℝ)^(m+Nat.card T) *
        ((2 : ℝ)^(-((rankTail51Tilt b : ℝ)*(51/200)*b))*
          (subgroupCount (b+2*rankTail51Tilt b) : ℝ)) +
      (subgroupCount b : ℝ)*(A*(2 : ℝ)^(theta*b)) := by
  classical
  let hot : Subgroup (Equiv.Perm (Fin b)) → Prop :=
    FiniteTopKernelRankHot T (51/200)
  have hh := finiteTopKernelRankHot51_epi_sum_le T Q m hQ b
  have hcold :
      (∑ J ∈ Finset.univ.filter (fun J => ¬hot J),
        (Nat.card (GroupEpimorphism J Q) : ℝ)) ≤
      (subgroupCount b : ℝ)*(A*(2 : ℝ)^(theta*b)) := by
    calc
      _ ≤ ∑ _J ∈ Finset.univ.filter (fun J => ¬hot J),
          A*(2 : ℝ)^(theta*b) := by
        apply Finset.sum_le_sum
        intro J hJ
        exact hCold b J (Finset.mem_filter.mp hJ).2
      _ ≤ ∑ _J : Subgroup (Equiv.Perm (Fin b)),
          A*(2 : ℝ)^(theta*b) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro J _ _
        positivity
      _ = _ := by simp [subgroupCount]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ hot]
  exact add_le_add hh hcold

end SymmetricSubgroupAsymptotics.ScalarFourCentralTopCoordinates
