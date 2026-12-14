module

public import SymmetricSubgroupAsymptotics.Analysis.ElementaryBenchmarkEstimates

/-!
# Erdős Problem 1162 in the form of formal-conjectures

The statement `erdos_1162` in google-deepmind/formal-conjectures, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file
`FormalConjectures/ErdosProblems/1162.lean`, asks for an explicit function
`erdos_1162.answer : ℕ → ℝ` with

    (fun n : ℕ ↦ (f n : ℝ)) ~[atTop] erdos_1162.answer,

where `f n = Nat.card (Subgroup (Equiv.Perm (Fin n)))` counts all subgroups of
the symmetric group, not conjugacy classes.

The definition of `f` below is copied from that file. The answer is the
elementary benchmark `M_n` of `SPEC.md`, Section 3. The equivalence follows
from T3, and hence from T1.
-/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics Topology

namespace Erdos1162

open SymmetricSubgroupAsymptotics

/-- `f n` is the number of subgroups of the symmetric group $S_n$, realised as
`Equiv.Perm (Fin n)`. All subgroups are counted, not only conjugacy classes.
This is the definition of formal-conjectures, unchanged. -/
noncomputable def f (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- The two definitions of the subgroup count agree by definition. -/
theorem f_eq_subgroupCount (n : ℕ) : f n = subgroupCount n := rfl

/-- The explicit answer: the elementary benchmark `M_n`, with `M_0 = 1`. -/
noncomputable def erdos_1162.answer : ℕ → ℝ := elementaryBenchmark

/-- The explicit first correction of T3 tends to zero. -/
theorem tendsto_firstCorrection : Tendsto firstCorrection atTop (𝓝 0) := by
  have h48 : Tendsto (fun n : ℕ ↦ (48 * (n : ℝ)) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hbound : Tendsto (fun n : ℕ ↦ 4 / (48 * (n : ℝ)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h48
  refine squeeze_zero_norm (fun n ↦ ?_) hbound
  have hpos : 0 ≤ (48 * (n : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [firstCorrection, norm_div, Real.norm_of_nonneg hpos]
  refine div_le_div_of_nonneg_right ?_ hpos
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    norm_num [parity, h, Real.norm_eq_abs, abs_of_nonneg]

/-- T3 implies the statement of formal-conjectures. -/
theorem erdos_1162_of_T3 (h3 : T3) :
    (fun n : ℕ ↦ (f n : ℝ)) ~[atTop] erdos_1162.answer := by
  obtain ⟨K, -, N₀, -, hK⟩ := h3
  have hsqrt : Tendsto (fun n : ℕ ↦ K / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hrem : Tendsto (fun n : ℕ ↦ (subgroupCount n : ℝ) / elementaryBenchmark n - 1 -
      firstCorrection n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsqrt
    filter_upwards [eventually_ge_atTop N₀] with n hn
    rw [Real.norm_eq_abs]
    exact hK n hn
  have hratio := (hrem.add tendsto_firstCorrection).add_const 1
  rw [zero_add, zero_add] at hratio
  refine isEquivalent_of_tendsto_one (hratio.congr fun n ↦ ?_)
  simp only [Pi.div_apply, erdos_1162.answer, f_eq_subgroupCount]
  ring

/-- T1 implies the statement of formal-conjectures. -/
theorem erdos_1162_of_T1 (h1 : T1) :
    (fun n : ℕ ↦ (f n : ℝ)) ~[atTop] erdos_1162.answer :=
  erdos_1162_of_T3 (T3_of_T1 h1)

end Erdos1162
