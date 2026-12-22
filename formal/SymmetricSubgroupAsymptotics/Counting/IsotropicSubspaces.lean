module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import SymmetricSubgroupAsymptotics.Analysis.GaussianUniformLower

@[expose] public section

/-!
# Isotropic subspaces of a binary space

Let `β` be a nondegenerate alternating form on a binary space `E` of dimension `n`. The vectors
orthogonal to `k` independent vectors form a subspace of dimension `n - k`
(`card_orthogonal_mul_two_pow`). An isotropic frame of length `k` is a sequence of `k`
independent, pairwise orthogonal vectors. Choosing its vectors one at a time gives at most
`∏_{i<k} (2^{n-i} - 2^i)` isotropic frames (`card_isotropicFrame_le`), and each isotropic
subspace of dimension `k` is spanned by `∏_{i<k} (2^k - 2^i)` of them
(`card_isotropicSubspaces_mul`). Hence there is no isotropic subspace of dimension more than
`n/2`, and for `n = 2a` and `j ≤ a` there are at most `2^{2aj - 3j(j-1)/2}` of dimension `j`
(`card_isotropicSubspaces_le`).

If `q` maps `F_2^R` onto `E`, a subspace `U` of `F_2^R` with `β(qU, qU) = 0` lies in the preimage
of the isotropic subspace `qU`. So these subspaces number at most `∑_j i_j g_{R-n+j}`, where
`i_j` is the number of isotropic subspaces of dimension `j` and `g_r` the number of subspaces of
`F_2^r` (`card_isotropicPreimage_le`). Since `g_r` is `2^{r^2/4}` up to a factor `O(r)`, they are
a proportion `O(R a 2^{-a(R/10 - 6/5)})` of the `g_R` subspaces of `F_2^R`
(`card_isotropicPreimage_le_rpow`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Module

namespace SymmetricSubgroupAsymptotics

theorem natCard_binary_eq_two_pow (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Nat.card M = 2 ^ finrank (ZMod 2) M := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- An alternating binary form is symmetric. -/
theorem binaryForm_symm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (halt : ∀ u, β u u = 0) (u w : E) :
    β u w = β w u := by
  have h := halt (u + w)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact (hz _ _ h).symm

/-- The span of pairwise orthogonal vectors is isotropic. -/
theorem isotropic_span {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) {ι : Type*} (v : ι → E)
    (hv : ∀ i j, β (v i) (v j) = 0) :
    ∀ u ∈ Submodule.span (ZMod 2) (Set.range v), ∀ w ∈ Submodule.span (ZMod 2) (Set.range v),
      β u w = 0 := by
  have h1 : ∀ i, Submodule.span (ZMod 2) (Set.range v) ≤ LinearMap.ker (β (v i)) := fun i ↦
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hv i j)
  intro u hu w hw
  have h2 : Submodule.span (ZMod 2) (Set.range v) ≤ LinearMap.ker (β.flip w) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h1 i hw)
  simpa using LinearMap.mem_ker.mp (h2 hu)

theorem natCard_subtype_and_not {α : Type*} [Finite α] (P Q : α → Prop)
    (h : ∀ x, Q x → P x) :
    Nat.card {x // P x ∧ ¬ Q x} = Nat.card {x // P x} - Nat.card {x // Q x} := by
  classical
  have e : {x // P x} ≃ {x // Q x} ⊕ {x // P x ∧ ¬ Q x} :=
    (Equiv.sumCompl (fun x : {x // P x} ↦ Q x.1)).symm.trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtype (fun hq ↦ h _ hq))
        (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x ↦ ¬ Q x)))
  rw [Nat.card_congr e, Nat.card_sum]
  omega

section Isotropic

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]

/-- The vectors orthogonal to `k` independent vectors under a nondegenerate form form a
subspace of codimension `k`. -/
theorem card_orthogonal_mul_two_pow (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hnd : ∀ u, (∀ w, β u w = 0) → u = 0) {k : ℕ} (v : Fin k → E)
    (hv : LinearIndependent (ZMod 2) v) :
    Nat.card {w : E // ∀ i, β (v i) w = 0} * 2 ^ k = Nat.card E := by
  classical
  set φ : E →ₗ[ZMod 2] (Fin k → ZMod 2) := LinearMap.pi (fun i ↦ β (v i)) with hφ
  have hrange : LinearMap.range φ = ⊤ := by
    by_contra h
    obtain ⟨μ, hμ0, hμ⟩ :=
      (LinearMap.range φ).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    have hμy : ∀ y : Fin k → ZMod 2, μ y = ∑ i, y i * μ (Pi.single i 1) := by
      intro y
      have hy : y = ∑ i, y i • (Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul]
    have hw : ∀ w, β (∑ i, μ (Pi.single i 1) • v i) w = 0 := by
      intro w
      have h1 : μ (φ w) = 0 := LinearMap.mem_ker.mp (hμ (LinearMap.mem_range_self φ w))
      rw [hμy] at h1
      refine Eq.trans ?_ h1
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, hφ, LinearMap.pi_apply]
    have hc := Fintype.linearIndependent_iff.mp hv _ (hnd _ hw)
    apply hμ0
    apply LinearMap.ext
    intro y
    rw [hμy y, LinearMap.zero_apply]
    exact Finset.sum_eq_zero (fun i _ ↦ by rw [hc i, mul_zero])
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have hker : Nat.card {w : E // ∀ i, β (v i) w = 0} = Nat.card (LinearMap.ker φ) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun w ↦ by
      simp [hφ, LinearMap.mem_ker, funext_iff]))
  rw [hker, natCard_binary_eq_two_pow, natCard_binary_eq_two_pow E, ← pow_add]
  congr 1
  omega

/-- The isotropic frames of length `k`: `k` independent, pairwise orthogonal vectors. -/
abbrev IsotropicFrame (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (k : ℕ) :=
  {v : Fin k → E // LinearIndependent (ZMod 2) v ∧ ∀ i j, β (v i) (v j) = 0}

/-- An isotropic frame of length `k` extends by a vector orthogonal to it and not in its span,
and there are `2^{n-k} - 2^k` of these. -/
theorem card_isotropicFrame_succ_le (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ u, β u u = 0) (hnd : ∀ u, (∀ w, β u w = 0) → u = 0) (k : ℕ) :
    Nat.card (IsotropicFrame β (k + 1)) ≤
      Nat.card (IsotropicFrame β k) * (2 ^ (finrank (ZMod 2) E - k) - 2 ^ k) := by
  classical
  haveI : Fintype (IsotropicFrame β k) := Fintype.ofFinite _
  let P : IsotropicFrame β k → E → Prop := fun v w ↦
    (∀ i, β (v.1 i) w = 0) ∧ w ∉ Submodule.span (ZMod 2) (Set.range v.1)
  have hfib : ∀ v : IsotropicFrame β k,
      Nat.card {w // P v w} = 2 ^ (finrank (ZMod 2) E - k) - 2 ^ k := by
    intro v
    have hkn : k ≤ finrank (ZMod 2) E := by
      simpa using v.2.1.fintype_card_le_finrank
    have hspan : ∀ w ∈ Submodule.span (ZMod 2) (Set.range v.1), ∀ i, β (v.1 i) w = 0 := by
      intro w hw i
      exact isotropic_span β v.1 v.2.2 _ (Submodule.subset_span (Set.mem_range_self i)) w hw
    change Nat.card {w // (∀ i, β (v.1 i) w = 0) ∧
      ¬ (w ∈ Submodule.span (ZMod 2) (Set.range v.1))} = _
    rw [natCard_subtype_and_not (fun w ↦ ∀ i, β (v.1 i) w = 0)
      (fun w ↦ w ∈ Submodule.span (ZMod 2) (Set.range v.1)) hspan]
    have horth := card_orthogonal_mul_two_pow β hnd v.1 v.2.1
    rw [natCard_binary_eq_two_pow E] at horth
    have horth' : Nat.card {w : E // ∀ i, β (v.1 i) w = 0} =
        2 ^ (finrank (ZMod 2) E - k) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) k)
      rw [horth, ← pow_add, Nat.sub_add_cancel hkn]
    have hsp : Nat.card {w : E // w ∈ Submodule.span (ZMod 2) (Set.range v.1)} = 2 ^ k := by
      change Nat.card (Submodule.span (ZMod 2) (Set.range v.1)) = 2 ^ k
      rw [natCard_binary_eq_two_pow, finrank_span_eq_card v.2.1, Fintype.card_fin]
    rw [horth', hsp]
  let f : IsotropicFrame β (k + 1) → {c : IsotropicFrame β k × E // P c.1 c.2} := fun u ↦
    have hu : LinearIndependent (ZMod 2) (Fin.init u.1) ∧
        u.1 (Fin.last k) ∉ Submodule.span (ZMod 2) (Set.range (Fin.init u.1)) := by
      have h := u.2.1
      rw [← Fin.snoc_init_self u.1, linearIndependent_fin_snoc] at h
      exact h
    ⟨(⟨Fin.init u.1, hu.1, fun i j ↦ u.2.2 _ _⟩, u.1 (Fin.last k)),
      fun i ↦ u.2.2 _ _, hu.2⟩
  have hf : Function.Injective f := by
    intro u u' h
    have h1 : Fin.init u.1 = Fin.init u'.1 := congrArg (fun c ↦ c.1.1.1) h
    have h2 : u.1 (Fin.last k) = u'.1 (Fin.last k) := congrArg (fun c ↦ c.1.2) h
    apply Subtype.ext
    rw [← Fin.snoc_init_self u.1, ← Fin.snoc_init_self u'.1, h1, h2]
  calc Nat.card (IsotropicFrame β (k + 1))
      ≤ Nat.card {c : IsotropicFrame β k × E // P c.1 c.2} := Nat.card_le_card_of_injective f hf
    _ = Nat.card (Σ v : IsotropicFrame β k, {w // P v w}) :=
        Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P)
    _ = ∑ v : IsotropicFrame β k, Nat.card {w // P v w} := Nat.card_sigma
    _ = _ := by
        rw [Finset.sum_congr rfl (fun v _ ↦ hfib v), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, Nat.card_eq_fintype_card]

/-- There are at most `∏_{i<k} (2^{n-i} - 2^i)` isotropic frames of length `k`. -/
theorem card_isotropicFrame_le (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ u, β u u = 0) (hnd : ∀ u, (∀ w, β u w = 0) → u = 0) (k : ℕ) :
    Nat.card (IsotropicFrame β k) ≤
      ∏ i ∈ Finset.range k, (2 ^ (finrank (ZMod 2) E - i) - 2 ^ i) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    exact Finite.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact (card_isotropicFrame_succ_le β halt hnd k).trans (Nat.mul_le_mul ih le_rfl)

/-- The isotropic subspaces of dimension `k`. -/
abbrev IsotropicSubspaces (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (k : ℕ) :=
  {P : Submodule (ZMod 2) E // finrank (ZMod 2) P = k ∧ ∀ u ∈ P, ∀ w ∈ P, β u w = 0}

private theorem span_inside_eq {k : ℕ} (P : Submodule (ZMod 2) E)
    (hP : finrank (ZMod 2) P = k) (v : Fin k → P) (hv : LinearIndependent (ZMod 2) v) :
    Submodule.span (ZMod 2) (Set.range (fun i ↦ (v i : E))) = P := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (v i).2
  · rw [hP]
    have hli : LinearIndependent (ZMod 2) (fun i : Fin k ↦ (v i : E)) :=
      hv.map' P.subtype (by simp)
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin k)

/-- The isotropic frames spanning a given isotropic subspace are its ordered bases. -/
private def isotropicFrameFiberEquiv (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) {k : ℕ}
    (P : IsotropicSubspaces β k) :
    {v : IsotropicFrame β k // Submodule.span (ZMod 2) (Set.range v.1) = P.1} ≃
      {v : Fin k → P.1 // LinearIndependent (ZMod 2) v} where
  toFun v := ⟨fun i ↦ ⟨v.1.1 i, (le_of_eq v.2) (Submodule.subset_span (Set.mem_range_self i))⟩,
    LinearIndependent.of_comp P.1.subtype v.1.2.1⟩
  invFun v := ⟨⟨fun i ↦ (v.1 i : E), v.2.map' P.1.subtype (by simp),
      fun i j ↦ P.2.2 _ (v.1 i).2 _ (v.1 j).2⟩,
    span_inside_eq P.1 P.2.1 v.1 v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each isotropic subspace of dimension `k` is spanned by `∏_{i<k} (2^k - 2^i)` isotropic
frames. -/
theorem card_isotropicSubspaces_mul (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (k : ℕ) :
    Nat.card (IsotropicSubspaces β k) * ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) =
      Nat.card (IsotropicFrame β k) := by
  classical
  haveI : Fintype (IsotropicSubspaces β k) := Fintype.ofFinite _
  let span : IsotropicFrame β k → Submodule (ZMod 2) E :=
    fun v ↦ Submodule.span (ZMod 2) (Set.range v.1)
  have hspan : ∀ v, finrank (ZMod 2) (span v) = k ∧ ∀ u ∈ span v, ∀ w ∈ span v, β u w = 0 :=
    fun v ↦ ⟨(finrank_span_eq_card v.2.1).trans (Fintype.card_fin k),
      isotropic_span β v.1 v.2.2⟩
  have e := Equiv.sigmaSubtypeFiberEquiv span
    (fun P ↦ finrank (ZMod 2) P = k ∧ ∀ u ∈ P, ∀ w ∈ P, β u w = 0) hspan
  have h := Nat.card_congr e
  rw [Nat.card_sigma] at h
  have hc : ∀ P : IsotropicSubspaces β k, Nat.card {v // span v = P.1} =
      ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := by
    intro P
    refine (Nat.card_congr (isotropicFrameFiberEquiv β P)).trans ?_
    rw [card_linearIndependent]
    · simp [P.2.1]
    · exact P.2.1.ge
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at h
  exact h

private theorem sum_range_sub_cast (c : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, (c - i) = c * j - j * (j - 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- An isotropic subspace of dimension `j`, in a space of dimension `2a`, has `j ≤ a`, and there
are at most `2^{2aj - 3j(j-1)/2}` of them. -/
theorem card_isotropicSubspaces_le (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ u, β u u = 0) (hnd : ∀ u, (∀ w, β u w = 0) → u = 0) {a : ℕ}
    (ha : finrank (ZMod 2) E = 2 * a) (j : ℕ) :
    (Nat.card (IsotropicSubspaces β j) : ℝ) ≤
      if j ≤ a then (2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2) else 0 := by
  have hmul := card_isotropicSubspaces_mul β j
  have hfr := card_isotropicFrame_le β halt hnd j
  rw [ha, ← hmul] at hfr
  have hden : ∀ i : Fin j, 2 ^ (j - 1) ≤ 2 ^ j - 2 ^ (i : ℕ) := by
    intro i
    have hij := i.isLt
    have hi : (i : ℕ) ≤ j - 1 := by omega
    have h1 : 2 ^ (i : ℕ) ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 2 ^ j = 2 ^ (j - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    apply Nat.le_sub_of_add_le
    calc 2 ^ (j - 1) + 2 ^ (i : ℕ) ≤ 2 ^ (j - 1) + 2 ^ (j - 1) := Nat.add_le_add_left h1 _
      _ = 2 ^ j := by rw [h2]; ring
  have hden_pos : 0 < ∏ i : Fin j, (2 ^ j - 2 ^ (i : ℕ)) :=
    Finset.prod_pos (fun i _ ↦ lt_of_lt_of_le (by positivity) (hden i))
  split_ifs with hj
  · -- the numerator is at most `2^{Σ (2a - i)}`
    have hnum : ∏ i ∈ Finset.range j, (2 ^ (2 * a - i) - 2 ^ i) ≤
        ∏ i ∈ Finset.range j, 2 ^ (2 * a - i) :=
      Finset.prod_le_prod (fun i _ ↦ Nat.sub_le _ _)
    have hden' : ∏ _i : Fin j, 2 ^ (j - 1) ≤ ∏ i : Fin j, (2 ^ j - 2 ^ (i : ℕ)) :=
      Finset.prod_le_prod (fun i _ ↦ hden i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hden'
    rw [Finset.prod_pow_eq_pow_sum] at hnum
    have hN : Nat.card (IsotropicSubspaces β j) * 2 ^ ((j - 1) * j) ≤
        2 ^ (∑ i ∈ Finset.range j, (2 * a - i)) :=
      (Nat.mul_le_mul le_rfl hden').trans (hfr.trans hnum)
    have hNr : (Nat.card (IsotropicSubspaces β j) : ℝ) * (2 : ℝ) ^ ((j - 1) * j) ≤
        (2 : ℝ) ^ (∑ i ∈ Finset.range j, (2 * a - i)) := by exact_mod_cast hN
    have hsum : ((∑ i ∈ Finset.range j, (2 * a - i) : ℕ) : ℝ) =
        2 * a * j - j * (j - 1) / 2 := by
      have hcast : ∀ i ∈ Finset.range j, ((2 * a - i : ℕ) : ℝ) = 2 * a - i := by
        intro i hi
        have : i ≤ 2 * a := by have := Finset.mem_range.mp hi; omega
        rw [Nat.cast_sub this]
        push_cast
        ring
      rw [Nat.cast_sum, Finset.sum_congr rfl hcast, sum_range_sub_cast]
    have hpow : (((j - 1) * j : ℕ) : ℝ) = (j : ℝ) * (j - 1) := by
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel]
        push_cast
        ring
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, hsum, hpow] at hNr
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * (j - 1)) := by positivity
    calc (Nat.card (IsotropicSubspaces β j) : ℝ)
        ≤ (2 : ℝ) ^ (2 * a * j - j * (j - 1) / 2 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * (j - 1)) :=
          (le_div_iff₀ hpos).mpr hNr
      _ = _ := by
          rw [← Real.rpow_sub (by norm_num)]
          congr 1
          ring
  · -- the factor `i = a` of the numerator vanishes
    have hzero : ∏ i ∈ Finset.range j, (2 ^ (2 * a - i) - 2 ^ i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show a < j by omega))
      rw [show 2 * a - a = a by omega, Nat.sub_self]
    rw [hzero, Nat.le_zero, mul_eq_zero] at hfr
    rcases hfr with h | h
    · rw [h]
      simp
    · exact absurd h hden_pos.ne'

end Isotropic

/-! ### Subspaces of a binary space with isotropic image -/

/-- The subspaces of `F_2^R` inside a subspace `W` are the subspaces of `W`. -/
theorem card_submodule_le_eq {R : ℕ} (W : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) // U ≤ W} =
      binarySubspaceCount (finrank (ZMod 2) W) := by
  unfold binarySubspaceCount
  change Nat.card (Set.Iic W) = _
  rw [← Nat.card_congr W.mapIic.toEquiv]
  exact Nat.card_congr (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq W
    (Fin (finrank (ZMod 2) W) → ZMod 2) (by simp))).toEquiv

theorem finrank_comap_of_surjective {V E : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (q : V →ₗ[ZMod 2] E) (hq : Function.Surjective q) (P : Submodule (ZMod 2) E) :
    finrank (ZMod 2) (P.comap q) =
      finrank (ZMod 2) P + (finrank (ZMod 2) V - finrank (ZMod 2) E) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hq, finrank_top] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (q.domRestrict (P.comap q))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hq,
    LinearMap.ker_domRestrict] at h2
  have hle : LinearMap.ker q ≤ P.comap q := fun x hx ↦ by
    simp [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h2
  omega

/-- The subspaces `U` of `F_2^R` with `β(qU, qU) = 0`, grouped by the dimension of `qU`. -/
theorem card_isotropicPreimage_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    {R : ℕ} (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (q : (Fin R → ZMod 2) →ₗ[ZMod 2] E)
    (hq : Function.Surjective q) :
    Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) // ∀ u ∈ U, ∀ w ∈ U, β (q u) (q w) = 0} ≤
      ∑ j ∈ Finset.range (finrank (ZMod 2) E + 1),
        Nat.card (IsotropicSubspaces β j) *
          binarySubspaceCount (R - finrank (ZMod 2) E + j) := by
  classical
  set n := finrank (ZMod 2) E
  let X := Σ j : Fin (n + 1), Σ P : IsotropicSubspaces β j,
    {U : Submodule (ZMod 2) (Fin R → ZMod 2) // U ≤ P.1.comap q}
  let f : {U : Submodule (ZMod 2) (Fin R → ZMod 2) // ∀ u ∈ U, ∀ w ∈ U, β (q u) (q w) = 0} →
      X := fun U ↦
    ⟨⟨finrank (ZMod 2) (U.1.map q), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩,
      ⟨U.1.map q, rfl, by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
        exact U.2 u hu w hw⟩,
      ⟨U.1, Submodule.le_comap_map q U.1⟩⟩
  have hf : Function.Injective f := by
    intro U U' h
    exact Subtype.ext (congrArg (fun x : X ↦ x.2.2.1) h)
  haveI : ∀ j, Fintype (IsotropicSubspaces β j) := fun j ↦ Fintype.ofFinite _
  have hX : Nat.card X = ∑ j ∈ Finset.range (n + 1),
      Nat.card (IsotropicSubspaces β j) * binarySubspaceCount (R - n + j) := by
    rw [Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.card_sigma]
    have hc : ∀ P : IsotropicSubspaces β j,
        Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) // U ≤ P.1.comap q} =
          binarySubspaceCount (R - n + j) := by
      intro P
      rw [card_submodule_le_eq, finrank_comap_of_surjective q hq, P.2.1,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      congr 1
      omega
    rw [Finset.sum_congr rfl (fun P _ ↦ hc P), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective f hf).trans hX.le

/-! ### The proportion of these subspaces -/

/-- A binary space of dimension `s` has at most `(s+1) 2^{s^2/4}/∏(1 - 2^{-i})` subspaces. -/
theorem binarySubspaceCount_le_rpow (s : ℕ) :
    (binarySubspaceCount s : ℝ) ≤ (s + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) := by
  have hG : (binarySubspaceCount s : ℝ) = binaryGaussianSum s := by
    exact_mod_cast binarySubspaceCount_eq_gaussianSum s
  rw [hG]
  unfold binaryGaussianSum
  push_cast
  calc ∑ k ∈ Finset.range (s + 1), (binaryGaussianCoefficient s k : ℝ)
      ≤ ∑ _k ∈ Finset.range (s + 1), eulerProduct⁻¹ * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro k hk
        have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine (binaryGaussianCoefficient_le_quadratic s k hks).trans ?_
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr euler_positive.le)
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_mul, Nat.cast_sub hks]
        nlinarith [sq_nonneg ((s : ℝ) - 2 * k)]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem binarySubspaceCount_ge_rpow (R : ℕ) :
    eulerProduct * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - 1 / 4) ≤ (binarySubspaceCount R : ℝ) := by
  have hG : (binarySubspaceCount R : ℝ) = binaryGaussianSum R := by
    exact_mod_cast binarySubspaceCount_eq_gaussianSum R
  rw [hG]
  exact binaryGaussianSum_quadratic_lower R

/-- The exponent of one dimension in `card_isotropicPreimage_le_rpow`. -/
private theorem isotropic_exponent_le {a j R : ℝ} (hj0 : 0 ≤ j) (hja : j ≤ a) (haR : 2 * a ≤ R) :
    2 * a * j - 3 * j * (j - 1) / 2 + ((R - 2 * a + j) ^ 2 / 4 - (R ^ 2 / 4 - 1 / 4)) ≤
      -(a * R / 10) + 6 * a / 5 + 3 / 4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr haR) (sub_nonneg.mpr hja),
    mul_nonneg (sub_nonneg.mpr haR) (hj0.trans hja), sq_nonneg (j - 4 * a / 5 - 3 / 5)]

/-- The subspaces `U` of `F_2^R` with `β(qU, qU) = 0`, for a nondegenerate alternating form `β`
on a space of dimension `2a`, are a proportion at most
`(a+1)(R+1) 2^{3/4} 2^{-a(R/10 - 6/5)}/∏(1 - 2^{-i})^2` of all subspaces. -/
theorem card_isotropicPreimage_le_rpow {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] {R a : ℕ} (β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (halt : ∀ u, β u u = 0)
    (hnd : ∀ u, (∀ w, β u w = 0) → u = 0) (ha : finrank (ZMod 2) E = 2 * a)
    (q : (Fin R → ZMod 2) →ₗ[ZMod 2] E) (hq : Function.Surjective q) :
    (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
        ∀ u ∈ U, ∀ w ∈ U, β (q u) (q w) = 0} : ℝ) ≤
      (a + 1) * (R + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        (2 : ℝ) ^ (-(a * R / 10 : ℝ) + 6 * a / 5) * binarySubspaceCount R := by
  have haR : 2 * a ≤ R := by
    have h := LinearMap.finrank_range_le q
    rw [LinearMap.range_eq_top.mpr hq, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    omega
  have haR' : (2 * a : ℝ) ≤ R := by exact_mod_cast haR
  have hE := euler_positive
  have hGR := binarySubspaceCount_ge_rpow R
  have hGRpos : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hcount := card_isotropicPreimage_le β q hq
  rw [ha] at hcount
  have hcount' : (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
      ∀ u ∈ U, ∀ w ∈ U, β (q u) (q w) = 0} : ℝ) ≤
      ∑ j ∈ Finset.range (2 * a + 1), (Nat.card (IsotropicSubspaces β j) : ℝ) *
        binarySubspaceCount (R - 2 * a + j) := by exact_mod_cast hcount
  refine hcount'.trans ?_
  -- each term
  have hterm : ∀ j ∈ Finset.range (2 * a + 1),
      (Nat.card (IsotropicSubspaces β j) : ℝ) * binarySubspaceCount (R - 2 * a + j) ≤
        if j ≤ a then (R + 1) * (eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ (3 / 4 : ℝ)) *
          (2 : ℝ) ^ (-(a * R / 10 : ℝ) + 6 * a / 5) * binarySubspaceCount R else 0 := by
    intro j _
    have hI := card_isotropicSubspaces_le β halt hnd ha j
    split_ifs at hI ⊢ with hj
    · have hGs := binarySubspaceCount_le_rpow (R - 2 * a + j)
      have hscast : ((R - 2 * a + j : ℕ) : ℝ) = R - 2 * a + j := by
        rw [Nat.cast_add, Nat.cast_sub haR]
        push_cast
        ring
      rw [hscast] at hGs
      have hjr : (j : ℝ) ≤ a := by exact_mod_cast hj
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hs1 : (R : ℝ) - 2 * a + j + 1 ≤ R + 1 := by linarith
      have hexp := isotropic_exponent_le (Nat.cast_nonneg j) hjr haR'
      have hlow : (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - 1 / 4) ≤
          eulerProduct⁻¹ * binarySubspaceCount R := by
        rw [le_inv_mul_iff₀ hE]
        exact hGR
      have hA : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2) := by positivity
      have hGs0 : (0 : ℝ) ≤ binarySubspaceCount (R - 2 * a + j) := Nat.cast_nonneg _
      have hEi : (0 : ℝ) ≤ eulerProduct⁻¹ := inv_nonneg.mpr hE.le
      have hsplit : (2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2 +
            (((R : ℝ) - 2 * a + j) ^ 2 / 4 - ((R : ℝ) ^ 2 / 4 - 1 / 4))) *
          (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - 1 / 4) =
          (2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2) *
            (2 : ℝ) ^ (((R : ℝ) - 2 * a + j) ^ 2 / 4) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc (Nat.card (IsotropicSubspaces β j) : ℝ) * binarySubspaceCount (R - 2 * a + j)
          ≤ (2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2) *
              (((R : ℝ) - 2 * a + j + 1) * eulerProduct⁻¹ *
                (2 : ℝ) ^ (((R : ℝ) - 2 * a + j) ^ 2 / 4)) :=
            mul_le_mul hI hGs hGs0 hA
        _ ≤ (2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2) *
              (((R : ℝ) + 1) * eulerProduct⁻¹ * (2 : ℝ) ^ (((R : ℝ) - 2 * a + j) ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hs1 hEi) (by positivity)) hA
        _ = ((R : ℝ) + 1) * eulerProduct⁻¹ *
              ((2 : ℝ) ^ ((2 * a * j : ℝ) - 3 * j * (j - 1) / 2 +
                (((R : ℝ) - 2 * a + j) ^ 2 / 4 - ((R : ℝ) ^ 2 / 4 - 1 / 4))) *
              (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - 1 / 4)) := by
            rw [hsplit]
            ring
        _ ≤ ((R : ℝ) + 1) * eulerProduct⁻¹ *
              ((2 : ℝ) ^ (-(a * R / 10 : ℝ) + 6 * a / 5 + 3 / 4) *
                (eulerProduct⁻¹ * binarySubspaceCount R)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hlow
              (by positivity) (by positivity)
        _ = _ := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ (3 / 4)]
            ring
    · have h0 : (Nat.card (IsotropicSubspaces β j) : ℝ) = 0 :=
        le_antisymm hI (Nat.cast_nonneg _)
      rw [h0, zero_mul]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.filter (fun j ↦ j ≤ a) (Finset.range (2 * a + 1))).card : ℝ) = a + 1 := by
    have : Finset.filter (fun j ↦ j ≤ a) (Finset.range (2 * a + 1)) = Finset.range (a + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range, Nat.cast_add, Nat.cast_one]
  rw [hcard]
  exact le_of_eq (by ring)

end SymmetricSubgroupAsymptotics
