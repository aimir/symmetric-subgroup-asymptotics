module

public import SymmetricSubgroupAsymptotics.Binary.BinaryTargetOrderFusion
public import SymmetricSubgroupAsymptotics.Binary.BinaryCharacterEnvelope
public import SymmetricSubgroupAsymptotics.Capacity.FusionWidthPhysical
public import SymmetricSubgroupAsymptotics.Capacity.FusionDirectPhysicalUnion
public import SymmetricSubgroupAsymptotics.Capacity.FusionDirectDecay

@[expose] public section

/-!
# Direct contractive fusion for complete order/character selections

Every selected prefix is even and strictly shorter than its original
positive width. The first moment therefore gives an actual forward row,
and its original weighted aggregate decays without a coarse subgroup-count
input. The character class-count input remains explicit in the physical
counting theorem. No global physical cover is manufactured here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

/-- Exponential aggregate decay for the exact direct row, once its
markers are even and strictly shorter than the original widths. -/
theorem fusionFiniteDirectRow_decay {ι : Type*} [Fintype ι]
    (h v r : ι → ℕ) (D a e : ι → ℝ)
    (hv : ∀ i, v i < 2*h i) (hvr : ∀ i, v i = 2*r i)
    (hD : ∀ i, 0≤D i) (ha : ∀ i, 0<a i) (he : ∀ i, 0<e i) :
    ∃ C κ : ℝ, 0<C ∧ 0<κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, fusionFiniteDirectRow h v D a e n m ≤
        C*(2:ℝ)^(-κ*(n:ℝ)) := by
  have hr : ∀ i, r i≤h i := by
    intro i
    have := hv i
    have := hvr i
    omega
  obtain ⟨C,κ,hC,hκ,hbound⟩ :=
    fusionDirectKernel_shifted_finite_sum h r D a e hr hD ha he
  refine ⟨C,κ,hC,hκ,?_⟩
  filter_upwards [hbound,
    Filter.eventually_all.mpr (fun i => eventually_ge_atTop (2*h i))] with n hn hw
  have hid := fusionFiniteDirectRow_weighted_sum h v D a e hv (fun _ => 1) n hw
  have hb : (∑ i, fusionDirectKernel (n-2*h i) (h i) (v i) (D i) (a i) (e i)) ≤
      C*(2:ℝ)^(-κ*(n:ℝ)) := by simpa only [hvr] using hn
  simpa only [mul_one] using hid.le.trans (by simpa only [mul_one] using hb)

/-- In particular the complete original direct row is eventually
contractive before any bound on the unknown total subgroup sequence. -/
theorem fusionFiniteDirectRow_contractive {ι : Type*} [Fintype ι]
    (h v r : ι → ℕ) (D a e : ι → ℝ)
    (hv : ∀ i, v i < 2*h i) (hvr : ∀ i, v i = 2*r i)
    (hD : ∀ i, 0≤D i) (ha : ∀ i, 0<a i) (he : ∀ i, 0<e i) :
    ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, fusionFiniteDirectRow h v D a e n m ≤ 1/2 := by
  obtain ⟨C,κ,hC,hκ,hbound⟩ := fusionFiniteDirectRow_decay h v r D a e hv hvr hD ha he
  filter_upwards [hbound, eventually_exponential_le_inv_rpow hκ 1,
    eventually_ge_atTop (max 1 ⌈2*C⌉₊)] with n hn hexp hlarge
  have hn1 : 1≤n := (le_max_left _ _).trans hlarge
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hnC : 2*C≤(n:ℝ) := (Nat.le_ceil (2*C)).trans
    (by exact_mod_cast (le_max_right _ _).trans hlarge)
  rw [Real.rpow_one] at hexp
  apply hn.trans ((mul_le_mul_of_nonneg_left hexp hC.le).trans ?_)
  rw [mul_one_div]
  exact (div_le_iff₀ hnpos).mpr (by linarith)

end SymmetricSubgroupAsymptotics

end
