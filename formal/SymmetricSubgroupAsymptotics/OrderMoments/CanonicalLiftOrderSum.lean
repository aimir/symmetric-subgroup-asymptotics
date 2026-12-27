module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedBenchmark
public import SymmetricSubgroupAsymptotics.Counting.ProductCanonicalLifts
public import SymmetricSubgroupAsymptotics.Binary.BinaryRankSums
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums

@[expose] public section

/-!
# Canonical lifts weighted by their order

A canonical lift of a binary subspace `U` under a surjection `π` is its preimage, of order
`|ker π| 2^{dim U}`. The sum of `2^{s dim U}` over all subspaces of `𝔽₂^r` is the weighted
Gaussian sum `G_r(s)` (`subspace_orderSum`). Subspaces that miss a full projection lie in a
hyperplane, which gives the deficit `15 r G_{r-1}(s)` (`full_projection_orderSum_deficit`).
Together with the ratio `G_{r-1}(s)/G_r(s) = O(r 2^{-r/2})`, the full canonical lifts in a
product have `∑ |H|^s = |ker π|^s G_r(s) (1 + O(r² 2^{-r/2}))`
(`productCanonical_orderSum_relative_error`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

attribute [local instance] Fintype.ofFinite

private instance binaryDual_finite (d : ℕ) :
    Finite ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
  Finite.of_injective (fun l : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 =>
    (l : (Fin d → ZMod 2) → ZMod 2)) DFunLike.coe_injective

/-- The preimage of `U` under a surjection has order `|ker π| |U|`. -/
theorem card_comap_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G]
    {π : G →* Q} (hπ : Function.Surjective π) (U : Subgroup Q) :
    Nat.card (U.comap π) = Nat.card π.ker * Nat.card U := by
  haveI : Finite Q := Finite.of_surjective π hπ
  have h1 := Subgroup.card_mul_index (U.comap π)
  rw [Subgroup.index_comap_of_surjective U hπ] at h1
  have h2 := Subgroup.card_mul_index U
  have h3 := Subgroup.card_ker_mul_card_of_surjective hπ
  have hi : 0 < U.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right hi
  rw [h1, mul_assoc, h2, h3]

/-- A binary subspace, as a multiplicative subgroup, has order `2^{dim U}`. -/
theorem card_binarySubgroup {r : ℕ} (U : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    Nat.card U.toAddSubgroup.toSubgroup = 2 ^ Module.finrank (ZMod 2) U := by
  have h : Nat.card U.toAddSubgroup.toSubgroup = Nat.card U :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd (fun _ => Iff.rfl))
  rw [h, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- `∑_U 2^{s dim U} = G_r(s)` over all subspaces of `𝔽₂^r`. -/
theorem subspace_orderSum (s r : ℕ) :
    ∑ U : Submodule (ZMod 2) (Fin r → ZMod 2), (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) =
      (weightedGaussianSum s r : ℝ) := by
  rw [binary_subspace_sum_by_rank]
  simp only [Module.finrank_pi, Fintype.card_fin]
  unfold weightedGaussianSum
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    _ = ∑ _U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // Module.finrank (ZMod 2) U = k},
        (2 : ℝ) ^ (s * k) := by
      apply Finset.sum_congr rfl
      intro U _
      rw [U.2]
    _ = (Nat.card {U : Submodule (ZMod 2) (Fin r → ZMod 2) //
        Module.finrank (ZMod 2) U = k} : ℝ) * (2 : ℝ) ^ (s * k) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by
      rw [binary_subspace_rank_card k (by simpa using hkr)]
      simp only [Module.finrank_pi, Fintype.card_fin]

theorem subspace_orderFinsum (s r : ℕ) :
    ∑ᶠ U : Submodule (ZMod 2) (Fin r → ZMod 2), (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U) =
      (weightedGaussianSum s r : ℝ) := by
  rw [finsum_eq_sum_of_fintype]
  exact subspace_orderSum s r

/-- A sum over a subtype and its complement. -/
theorem finsum_subtype_add_finsum_subtype {α : Type*} [Finite α] (p : α → Prop) (f : α → ℝ) :
    ∑ᶠ x : {x // p x}, f x.1 + ∑ᶠ x : {x // ¬ p x}, f x.1 = ∑ᶠ x, f x := by
  letI := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  convert Fintype.sum_subtype_add_sum_subtype p f

/-- The subspaces inside a hyperplane give `G_{r-1}(s)`. -/
theorem hyperplane_orderSum (s : ℕ) {r : ℕ}
    (l : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // U ≤ LinearMap.ker l},
      (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) = (weightedGaussianSum s (r - 1) : ℝ) := by
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  have hdim' : Module.finrank (ZMod 2) (LinearMap.ker l) = r - 1 := by
    simp only [Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  let e := LinearEquiv.ofFinrankEq (R := ZMod 2) (LinearMap.ker l) (Fin (r - 1) → ZMod 2)
    (by simpa using hdim')
  let E : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // U ≤ LinearMap.ker l} ≃
      Submodule (ZMod 2) (Fin (r - 1) → ZMod 2) :=
    (Submodule.mapIic (LinearMap.ker l)).toEquiv.symm.trans (Submodule.orderIsoMapComap e).toEquiv
  have hE : ∀ U, Module.finrank (ZMod 2) (E U) = Module.finrank (ZMod 2) U.1 := by
    intro U
    have hq : ((Submodule.mapIic (LinearMap.ker l)).symm U).map (LinearMap.ker l).subtype =
        U.1 := by
      have h := congrArg Subtype.val ((Submodule.mapIic (LinearMap.ker l)).apply_symm_apply U)
      simpa only [Submodule.coe_mapIic_apply] using h
    change Module.finrank (ZMod 2)
      ((Submodule.orderIsoMapComap e) ((Submodule.mapIic (LinearMap.ker l)).symm U)) = _
    rw [Submodule.orderIsoMapComap_apply, LinearEquiv.finrank_map_eq, ← hq,
      Submodule.finrank_map_subtype_eq]
  rw [← subspace_orderSum s (r - 1), ← finsum_eq_sum_of_fintype,
    ← finsum_comp_equiv E (f := fun U : Submodule (ZMod 2) (Fin (r - 1) → ZMod 2) =>
      (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U))]
  exact finsum_congr fun U => by rw [hE]

/-- A weighted union bound. -/
theorem finsum_subtype_le_sum_of_cover {α ι : Type*} [Finite α] [Fintype ι]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → Prop) (Q : ι → α → Prop)
    (hcover : ∀ x, P x → ∃ i, Q i x) :
    ∑ᶠ x : {x // P x}, w x.1 ≤ ∑ i, ∑ᶠ x : {x // Q i x}, w x.1 := by
  let g : {x // P x} → Σ i, {x // Q i x} := fun x =>
    ⟨Classical.choose (hcover x.1 x.2), x.1, Classical.choose_spec (hcover x.1 x.2)⟩
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ i, {x // Q i x} => z.2.1) h)
  calc
    _ ≤ ∑ᶠ z : Σ i, {x // Q i x}, w z.2.1 :=
      finsum_le_of_injective hg (fun z => hw z.2.1) (fun x => le_rfl)
    _ = ∑ᶠ i, ∑ᶠ x : {x // Q i x}, w x.1 := finsum_sigma_eq _
    _ = _ := finsum_eq_sum_of_fintype _

private theorem comp_ne_zero_of_surjective {r d : ℕ}
    (f : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (hf : Function.Surjective f)
    (l : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) : l.comp f ≠ 0 := by
  intro h
  apply hl
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun g : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 => g x) h

/-- The subspaces missing a full projection weigh at most `(∑ (2^{d_i} - 1)) G_{r-1}(s)`. -/
theorem bad_projection_orderSum_le (s : ℕ) {r : ℕ} {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (f : ∀ i, (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hf : ∀ i, Function.Surjective (f i)) :
    ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // ¬ ∀ i, U.map (f i) = ⊤},
      (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) ≤
        ((∑ i, (2 ^ d i - 1) : ℕ) : ℝ) * weightedGaussianSum s (r - 1) := by
  let J := Σ i, {l : (Fin (d i) → ZMod 2) →ₗ[ZMod 2] ZMod 2 // l ≠ 0}
  have hc : ∀ U : Submodule (ZMod 2) (Fin r → ZMod 2),
      (¬ ∀ i, U.map (f i) = ⊤) → ∃ j : J, U ≤ LinearMap.ker (j.2.1.comp (f j.1)) := by
    intro U hU
    obtain ⟨i, hi⟩ := not_forall.mp hU
    obtain ⟨l, hl, hUl⟩ := (U.map (f i)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hi)
    refine ⟨⟨i, l, hl⟩, ?_⟩
    rw [LinearMap.ker_comp]
    exact Submodule.map_le_iff_le_comap.mp hUl
  have hJ : Nat.card J = ∑ i, (2 ^ d i - 1) := by
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl (fun i _ => binary_nonzero_dual_count (d i))
  calc
    _ ≤ ∑ j : J, ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) //
        U ≤ LinearMap.ker (j.2.1.comp (f j.1))}, (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) :=
      finsum_subtype_le_sum_of_cover
        (fun U : Submodule (ZMod 2) (Fin r → ZMod 2) => (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U))
        (fun _ => by positivity) _ _ hc
    _ = ∑ _j : J, (weightedGaussianSum s (r - 1) : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hyperplane_orderSum s _ (comp_ne_zero_of_surjective (f j.1) (hf j.1) j.2.1 j.2.2)
    _ = (Nat.card J : ℝ) * weightedGaussianSum s (r - 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by rw [hJ]

/-- The full subspaces miss at most `15 r G_{r-1}(s)` of `G_r(s)`. -/
theorem full_projection_orderSum_deficit (s : ℕ) {r : ℕ} {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (f : ∀ i, (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hf : ∀ i, Function.Surjective (f i)) (hd : ∀ i, d i ≤ 4) (hι : Fintype.card ι ≤ r) :
    (weightedGaussianSum s r : ℝ) -
        ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // ∀ i, U.map (f i) = ⊤},
          (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) ≤
      15 * r * weightedGaussianSum s (r - 1) := by
  have hsplit := finsum_subtype_add_finsum_subtype
    (fun U : Submodule (ZMod 2) (Fin r → ZMod 2) => ∀ i, U.map (f i) = ⊤)
    (fun U => (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U))
  rw [subspace_orderFinsum] at hsplit
  have hle := bad_projection_orderSum_le s d f hf
  have hcount : ((∑ i, (2 ^ d i - 1) : ℕ) : ℝ) ≤ 15 * r := by
    have h : ∑ i, (2 ^ d i - 1) ≤ 15 * r := by
      calc
        ∑ i, (2 ^ d i - 1) ≤ ∑ _i : ι, 15 := by
          apply Finset.sum_le_sum
          intro i _
          have hpow : 2 ^ d i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (hd i)
          omega
        _ = 15 * Fintype.card ι := by simp [Nat.mul_comm]
        _ ≤ 15 * r := Nat.mul_le_mul_left 15 hι
    exact_mod_cast h
  have hG : (0 : ℝ) ≤ weightedGaussianSum s (r - 1) := by
    exact_mod_cast (weightedGaussianSum_pos s (r - 1)).le
  have := mul_le_mul_of_nonneg_right hcount hG
  linarith

/-- The canonical lifts satisfying a condition, weighted by `|H|^s`. -/
theorem canonicalLift_orderSum {G : Type*} [Group G] [Finite G] {r : ℕ}
    (π : G →* Multiplicative (Fin r → ZMod 2)) (hπ : Function.Surjective π) (s : ℕ)
    (P : Subgroup G → Prop) :
    ∑ᶠ H : {H : Subgroup G // π.ker ≤ H ∧ P H}, (Nat.card H.1 : ℝ) ^ s =
      (Nat.card π.ker : ℝ) ^ s *
        ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // P (canonicalLift π U)},
          (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) := by
  rw [← finsum_comp_equiv (canonicalLiftFilterEquiv π hπ P)
    (f := fun H : {H : Subgroup G // π.ker ≤ H ∧ P H} => (Nat.card H.1 : ℝ) ^ s),
    ← smul_eq_mul, smul_finsum]
  apply finsum_congr
  intro U
  change (Nat.card (canonicalLift π U.1) : ℝ) ^ s = _
  rw [canonicalLift, card_comap_of_surjective hπ, card_binarySubgroup, smul_eq_mul]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm (Module.finrank (ZMod 2) U.1) s]

/-- The weighted Gaussian sums of adjacent ranks: `G_{r-1}(s)/G_r(s) ≤ φ⁻² 2^{1/2+s²/4} r 2^{-r/2}`. -/
theorem weightedGaussianSum_predecessor_ratio (s r : ℕ) (hr : 1 ≤ r) :
    (weightedGaussianSum s (r - 1) : ℝ) / weightedGaussianSum s r ≤
      eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2 + (s : ℝ) ^ 2 / 4) * r *
        (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  have h := weightedGaussianRatio_le s (r - 1) 1
  rw [Nat.sub_add_cancel hr] at h
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by push_cast [Nat.cast_sub hr]; ring
  rw [hcast] at h
  apply h.trans
  have hexp : (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * ((r : ℝ) - 1) / 2 - ((1 : ℕ) : ℝ) ^ 2 / 4 -
      (s : ℝ) * ((1 : ℕ) : ℝ) / 2 + (s : ℝ) ^ 2 / 4 + 1 / 4) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2 + (s : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (-(r : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hφ : 0 ≤ eulerProduct⁻¹ ^ 2 := by positivity
  calc
    _ = eulerProduct⁻¹ ^ 2 * (r : ℝ) * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * ((r : ℝ) - 1) / 2 -
        ((1 : ℕ) : ℝ) ^ 2 / 4 - (s : ℝ) * ((1 : ℕ) : ℝ) / 2 + (s : ℝ) ^ 2 / 4 + 1 / 4) := by
      ring_nf
    _ ≤ eulerProduct⁻¹ ^ 2 * (r : ℝ) *
        ((2 : ℝ) ^ ((1 : ℝ) / 2 + (s : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (-(r : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- The constant of the canonical relative error. -/
def canonicalOrderConstant (s : ℕ) : ℝ :=
  15 * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2 + (s : ℝ) ^ 2 / 4)

theorem canonicalOrderConstant_pos (s : ℕ) : 0 < canonicalOrderConstant s := by
  unfold canonicalOrderConstant
  have := euler_positive
  positivity

/-- The full subspaces have `∑ 2^{s dim U} = G_r(s)(1 + O(r² 2^{-r/2}))`. -/
theorem full_projection_orderSum_relative_error (s : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (f : ∀ i, (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hf : ∀ i, Function.Surjective (f i)) (hd : ∀ i, d i ≤ 4) (hι : Fintype.card ι ≤ r) :
    |(∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // ∀ i, U.map (f i) = ⊤},
        (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1)) / weightedGaussianSum s r - 1| ≤
      canonicalOrderConstant s * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  set A := ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // ∀ i, U.map (f i) = ⊤},
    (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1)
  have hG : (0 : ℝ) < weightedGaussianSum s r := by exact_mod_cast weightedGaussianSum_pos s r
  have hdef := full_projection_orderSum_deficit s d f hf hd hι
  have hA : A ≤ weightedGaussianSum s r := by
    have hsplit := finsum_subtype_add_finsum_subtype
      (fun U : Submodule (ZMod 2) (Fin r → ZMod 2) => ∀ i, U.map (f i) = ⊤)
      (fun U => (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U))
    rw [subspace_orderFinsum] at hsplit
    have hB : 0 ≤ ∑ᶠ U : {U : Submodule (ZMod 2) (Fin r → ZMod 2) // ¬ ∀ i, U.map (f i) = ⊤},
        (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1) :=
      finsum_nonneg fun _ => by positivity
    linarith
  have habs : |A / weightedGaussianSum s r - 1| =
      ((weightedGaussianSum s r : ℝ) - A) / weightedGaussianSum s r := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hG).mpr hA))]
    field_simp
    ring
  rw [habs]
  have hratio := weightedGaussianSum_predecessor_ratio s r hr
  calc
    _ ≤ (15 * r * (weightedGaussianSum s (r - 1) : ℝ)) / weightedGaussianSum s r :=
      div_le_div_of_nonneg_right hdef hG.le
    _ = (15 * r) * ((weightedGaussianSum s (r - 1) : ℝ) / weightedGaussianSum s r) := by ring
    _ ≤ (15 * r) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2 + (s : ℝ) ^ 2 / 4) * r *
        (2 : ℝ) ^ (-(r : ℝ) / 2)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by unfold canonicalOrderConstant; ring

/-- The full canonical lifts in a product of binary quotients, weighted by `|H|^s`:
`∑ |H|^s = |ker|^s G_R(s) (1 + O(R² 2^{-R/2}))`. -/
theorem productCanonical_orderSum_relative_error (s : ℕ) {R : ℕ} (hR : 1 ≤ R)
    {ι : Type*} [Fintype ι] (D : ι → Type*) [∀ i, Group (D i)] [∀ i, Finite (D i)]
    (d : ι → ℕ) (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (∀ i, Fin (d i) → ZMod 2))
    (q : ∀ i, D i →* Multiplicative (Fin (d i) → ZMod 2))
    (hq : ∀ i, Function.Surjective (q i)) (hd : ∀ i, d i ≤ 4) (hι : Fintype.card ι ≤ R) :
    |(∑ᶠ H : {H : Subgroup (∀ i, D i) // (productBinaryQuotient D d e q).ker ≤ H ∧
          ∀ i, H.map (Pi.evalMonoidHom D i) = ⊤}, (Nat.card H.1 : ℝ) ^ s) /
        ((Nat.card (productBinaryQuotient D d e q).ker : ℝ) ^ s * weightedGaussianSum s R) - 1| ≤
      canonicalOrderConstant s * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2) := by
  have hπ := productBinaryQuotient_surjective D d e q hq
  rw [canonicalLift_orderSum _ hπ s]
  have hK : (0 : ℝ) < (Nat.card (productBinaryQuotient D d e q).ker : ℝ) ^ s := by
    have : 0 < Nat.card (productBinaryQuotient D d e q).ker := Nat.card_pos
    positivity
  have hiff : ∀ U : Submodule (ZMod 2) (Fin R → ZMod 2),
      (∀ i, (canonicalLift (productBinaryQuotient D d e q) U).map (Pi.evalMonoidHom D i) = ⊤) ↔
        ∀ i, U.map (productBinaryCoordinate d e i) = ⊤ := fun U =>
    forall_congr' fun i =>
      (canonicalLift_full_projection_iff _ hπ (Pi.evalMonoidHom D i) (q i) (hq i)
        (AddMonoidHom.toMultiplicative (productBinaryCoordinate d e i).toAddMonoidHom)
        (productBinaryQuotient_comm D d e q i) (productBinaryQuotient_kernel_coverage D d e q i)
        U).trans (binaryLinearMap_full_projection_iff (productBinaryCoordinate d e i) U)
  rw [mul_div_mul_left _ _ hK.ne', ← finsum_comp_equiv (Equiv.subtypeEquivRight hiff).symm
    (f := fun U : {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
      ∀ i, (canonicalLift (productBinaryQuotient D d e q) U).map (Pi.evalMonoidHom D i) = ⊤} =>
        (2 : ℝ) ^ (s * Module.finrank (ZMod 2) U.1))]
  exact full_projection_orderSum_relative_error s hR d (productBinaryCoordinate d e)
    (productBinaryCoordinate_surjective d e) hd hι

end SymmetricSubgroupAsymptotics.OrderMoments

end
