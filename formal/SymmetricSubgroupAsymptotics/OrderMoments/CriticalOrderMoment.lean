module

public import SymmetricSubgroupAsymptotics.OrderMoments.OddCriticalOrderSum

@[expose] public section

/-!
# The critical order moment

For every degree `n ≥ 2` the critical subgroups of `S_n`, weighted by `|H|^s`, sum to the
weighted benchmark up to a factor `1 + O(2^{-3n/32})`. This is the critical input of
`orderMoment_asymptotic_of_recurrence`.
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics.OrderMoments

theorem criticalOrderMoment_relative_error (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |criticalOrderMomentRatio s n - 1| ≤ A * (2 : ℝ) ^ (-(3 / 32 : ℝ) * (n : ℝ)) := by
  obtain ⟨Ae, hAe, heven⟩ := evenCriticalOrderMoment_relative_error s
  obtain ⟨Ao, hAo, hodd⟩ := oddCriticalOrderMoment_relative_error s
  refine ⟨Ae + 2 * Ao, by positivity, ?_⟩
  intro n hn
  obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hR : 1 ≤ R := by omega
    have hexp : -(3 * (R : ℝ)) / 16 = -(3 / 32 : ℝ) * ((2 * R : ℕ) : ℝ) := by
      push_cast
      ring
    calc
      _ ≤ Ae * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := heven R hR
      _ ≤ (Ae + 2 * Ao) * (2 : ℝ) ^ (-(3 / 32 : ℝ) * ((2 * R : ℕ) : ℝ)) := by
        rw [hexp]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
  · have hR : 1 ≤ R := by omega
    have hshift : (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) ≤
        2 * (2 : ℝ) ^ (-(3 / 32 : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := by
      calc
        _ ≤ (2 : ℝ) ^ (1 + -(3 / 32 : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
        _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    calc
      _ ≤ Ao * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) := hodd R hR
      _ ≤ Ao * (2 * (2 : ℝ) ^ (-(3 / 32 : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hshift hAo.le
      _ ≤ (Ae + 2 * Ao) * (2 : ℝ) ^ (-(3 / 32 : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := by
        have : 0 ≤ (2 : ℝ) ^ (-(3 / 32 : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := by positivity
        nlinarith

end SymmetricSubgroupAsymptotics.OrderMoments

end
