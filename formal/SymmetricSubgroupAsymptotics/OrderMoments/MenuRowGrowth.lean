import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7NumericalOwnedPolynomialEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.GrowingQuotientOrderEstimate

/-!
# Growth of menu rows

A numerical package of the count bounds its main row in one of three ways: a width-weighted
log-squared exponential, a polynomial at bounded width, or the imprimitive-affine width cost
(`MenuRowGrowth`). Its tail row is bounded in one of the first two ways. Every menu whose rows
grow in these ways satisfies the subquadratic numerator envelope
(`subquadraticNumeratorBound_of_rowGrowth`). This is the argument of
`preE7NumericalOwned_main_envelope`, for any menu.

A coefficient with the factor `|U|^s` keeps a mass bound, since `|U| ≤ w! ≤ w^w`
(`growingMenuMassBound_pow_card`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu

/-- The growth of a menu row: a width-weighted log-squared exponential, a polynomial at width at
most `W`, or the imprimitive-affine width cost. -/
def MenuRowGrowth (W w : ℕ) (D : ℕ → ℝ) : Prop :=
  (∀ b, D b ≤ (2 : ℝ) ^ (16 * (w : ℝ) * Real.log ((w + b + 2 : ℕ) : ℝ) ^ 2)) ∨
    ((w ≤ W ∧ ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ b, D b ≤ K * (1 + (b : ℝ)) ^ p) ∨
      (∀ b, D b ≤ (2 : ℝ) ^
        (PrimitiveAffineImprimitiveBlockTransfer.affineComponentWidthCost w +
          8 * (w : ℝ) * Real.logb 2 (b + 1))))

theorem MenuRowGrowth.mono {W W' w : ℕ} {D D' : ℕ → ℝ} (hW : W ≤ W')
    (hD : ∀ b, D' b ≤ D b) (h : MenuRowGrowth W w D) : MenuRowGrowth W' w D' := by
  rcases h with h | ⟨hw, K, p, hK, h⟩ | h
  · exact Or.inl fun b => (hD b).trans (h b)
  · exact Or.inr (Or.inl ⟨hw.trans hW, K, p, hK, fun b => (hD b).trans (h b)⟩)
  · exact Or.inr (Or.inr fun b => (hD b).trans (h b))

theorem menuRowGrowth_zero (W w : ℕ) : MenuRowGrowth W w (fun _ => 0) :=
  Or.inl fun _ => by positivity

theorem menuRowGrowth_of_polynomial {W w : ℕ} {D : ℕ → ℝ} (hw : w ≤ W) (K : ℝ) (p : ℕ)
    (hK : 0 ≤ K) (h : ∀ b, D b ≤ K * (1 + (b : ℝ)) ^ p) : MenuRowGrowth W w D :=
  Or.inr (Or.inl ⟨hw, K, p, hK, h⟩)

variable {ι : ℕ → Type*} [∀ w, Fintype (ι w)]

/-- Every menu whose rows have the growth of `MenuRowGrowth` satisfies the subquadratic numerator
envelope. -/
theorem subquadraticNumeratorBound_of_rowGrowth (W : ℕ) (D : ∀ w, ι w → ℕ → ℝ)
    (hgrowth : ∀ w i, MenuRowGrowth W w (D w i)) :
    SubquadraticLinearLogSquaredMenuNumeratorBound 3 D := by
  let Z := Σ fw : Fin (W + 1), ι fw.1
  let Poly : Z → Prop := fun z =>
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ b, D z.1.1 z.2 b ≤ K * (1 + (b : ℝ)) ^ p
  let Kz : Z → ℝ := fun z => if h : Poly z then Classical.choose h else 1
  let pz : Z → ℕ := fun z => if h : Poly z then Classical.choose (Classical.choose_spec h) else 0
  have hrow : ∀ z (h : Poly z) b, D z.1.1 z.2 b ≤ Kz z * (1 + (b : ℝ)) ^ pz z := by
    intro z h b
    simp only [Kz, pz, dif_pos h]
    exact (Classical.choose_spec (Classical.choose_spec h)).2 b
  obtain ⟨Kmax, hKmax⟩ := Finite.exists_le Kz
  obtain ⟨pmax, hpmax⟩ := Finite.exists_le pz
  intro ε hε
  obtain ⟨Kaff, hKaff1, hAff⟩ :=
    PrimitiveAffineImprimitiveBlockTransfer.affineComponentWidthCost_rpow_envelope hε
  let K := max (max 1 Kmax) Kaff
  let C : ℝ := 16 + pmax + 8 / Real.log 2 ^ 2
  have hKone : 1 ≤ K := (le_max_left 1 Kmax).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := zero_le_one.trans hKone
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨K, 0, C, hK0, le_rfl, hC0, ?_⟩
  intro n w hw a
  have hwb : w + (n - w) + 2 = n + 2 := by
    have := (Finset.mem_Ico.mp hw).2
    omega
  have hww := Finset.mem_Ico.mp hw
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hw1 : 1 ≤ w := by omega
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) ^ 2 := sq_nonneg _
  rcases hgrowth w a with hmain | ⟨hwW, K0, p, hK0', hpoly⟩ | haffine
  · have hold := hmain (n - w)
    have hexp : 16 * (w : ℝ) * Real.log ((n : ℝ) + 2) ^ 2 ≤
        ε * (w : ℝ) ^ 2 + 0 * w + C * w * Real.log ((n : ℝ) + 2) ^ 2 := by
      dsimp [C]
      have hp0 : (0 : ℝ) ≤ pmax := by positivity
      have ha0 : 0 ≤ 8 / Real.log 2 ^ 2 := by positivity
      nlinarith [mul_nonneg (add_nonneg hp0 ha0) (mul_nonneg hw0 hlog0),
        mul_nonneg hε.le (sq_nonneg (w : ℝ))]
    have hpow : (2 : ℝ) ^ (16 * (w : ℝ) * Real.log ((n : ℝ) + 2) ^ 2) ≤
        (2 : ℝ) ^ (ε * (w : ℝ) ^ 2 + 0 * w + C * w * Real.log ((n : ℝ) + 2) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [hwb] at hold
    have hold' : D w a (n - w) ≤ (2 : ℝ) ^ (16 * (w : ℝ) * Real.log ((n : ℝ) + 2) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hold
    refine hold'.trans (hpow.trans ?_)
    nth_rewrite 1 [← one_mul ((2 : ℝ) ^ _)]
    exact mul_le_mul_of_nonneg_right hKone (by positivity)
  · let fw : Fin (W + 1) := ⟨w, by omega⟩
    let z : Z := ⟨fw, a⟩
    have hzpoly : Poly z := ⟨K0, p, hK0', hpoly⟩
    have hconst : Kz z ≤ K :=
      (hKmax z).trans ((le_max_right 1 Kmax).trans (le_max_left _ _))
    have hdegree : pz z ≤ pmax := hpmax z
    have hrowz : D w a (n - w) ≤ Kz z * (1 + ((n - w : ℕ) : ℝ)) ^ pz z := hrow z hzpoly (n - w)
    have hKz0 : 0 ≤ Kz z := by
      simp only [Kz, dif_pos hzpoly]
      exact (Classical.choose_spec (Classical.choose_spec hzpoly)).1
    have hbase : (1 : ℝ) ≤ 1 + (n - w : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hpow : (1 + ((n - w : ℕ) : ℝ)) ^ pz z ≤ (1 + ((n - w : ℕ) : ℝ)) ^ pmax :=
      pow_le_pow_right₀ hbase hdegree
    have hshift := shiftedNatPow_le_widthLogSquared pmax n w hw
    have hexp : (pmax : ℝ) * w * Real.log ((n : ℝ) + 2) ^ 2 ≤
        ε * (w : ℝ) ^ 2 + 0 * w + C * w * Real.log ((n : ℝ) + 2) ^ 2 := by
      dsimp [C]
      have h16 : (0 : ℝ) ≤ 16 := by norm_num
      have ha0 : 0 ≤ 8 / Real.log 2 ^ 2 := by positivity
      nlinarith [mul_nonneg (add_nonneg h16 ha0) (mul_nonneg hw0 hlog0),
        mul_nonneg hε.le (sq_nonneg (w : ℝ))]
    calc
      _ ≤ Kz z * (1 + ((n - w : ℕ) : ℝ)) ^ pz z := hrowz
      _ ≤ K * (1 + ((n - w : ℕ) : ℝ)) ^ pz z :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ ≤ K * (1 + ((n - w : ℕ) : ℝ)) ^ pmax := mul_le_mul_of_nonneg_left hpow hK0
      _ ≤ K * (2 : ℝ) ^ ((pmax : ℝ) * w * Real.log ((n : ℝ) + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hshift hK0
      _ ≤ K * (2 : ℝ) ^ (ε * (w : ℝ) ^ 2 + 0 * w + C * w * Real.log ((n : ℝ) + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hK0
  · have hold := haffine (n - w)
    have hcost := hAff w hw1
    have hsource := affineSourceLog_le_widthLogSquared n w hw
    have hKaff : Kaff ≤ K := le_max_right _ _
    have hCsrc : (8 / Real.log 2 ^ 2) * w * Real.log ((n : ℝ) + 2) ^ 2 ≤
        C * w * Real.log ((n : ℝ) + 2) ^ 2 := by
      dsimp [C]
      have hnon : 0 ≤ (16 + (pmax : ℝ)) := by positivity
      nlinarith [mul_nonneg hnon (mul_nonneg hw0 hlog0)]
    calc
      _ ≤ (2 : ℝ) ^
          (PrimitiveAffineImprimitiveBlockTransfer.affineComponentWidthCost w +
            8 * (w : ℝ) * Real.logb 2 ((n - w + 1 : ℕ) : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hold
      _ = (2 : ℝ) ^ PrimitiveAffineImprimitiveBlockTransfer.affineComponentWidthCost w *
          (2 : ℝ) ^ (8 * (w : ℝ) * Real.logb 2 ((n - w + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (Kaff * (2 : ℝ) ^ (ε * (w : ℝ) ^ 2)) *
          (2 : ℝ) ^ ((8 / Real.log 2 ^ 2) * w * Real.log ((n : ℝ) + 2) ^ 2) :=
        mul_le_mul hcost (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsource)
          (by positivity) (by positivity)
      _ ≤ (K * (2 : ℝ) ^ (ε * (w : ℝ) ^ 2)) *
          (2 : ℝ) ^ (C * w * Real.log ((n : ℝ) + 2) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKaff (by positivity))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hCsrc) (by positivity) (by positivity)
      _ = K * (2 : ℝ) ^ (ε * (w : ℝ) ^ 2 + 0 * w + C * w * Real.log ((n : ℝ) + 2) ^ 2) := by
        rw [show ε * (w : ℝ) ^ 2 + 0 * w + C * w * Real.log ((n : ℝ) + 2) ^ 2 =
          ε * (w : ℝ) ^ 2 + C * w * Real.log ((n : ℝ) + 2) ^ 2 by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring

/-- The order of a permutation group of degree `w` raised to the `s` is at most `w^{ws}`. -/
theorem card_pow_le_width_pow {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w))) (s : ℕ) :
    (Nat.card U : ℝ) ^ s ≤ (w : ℝ) ^ (w * s) := by
  have hU : Nat.card U ≤ w ^ w := by
    calc
      Nat.card U ≤ Nat.card (Equiv.Perm (Fin w)) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = w.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      _ ≤ w ^ w := Nat.factorial_le_pow w
  calc
    (Nat.card U : ℝ) ^ s ≤ ((w : ℝ) ^ w) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hU) s
    _ = (w : ℝ) ^ (w * s) := by rw [← pow_mul]

/-- A mass bound survives the factor `|U|^s`. -/
theorem growingMenuMassBound_pow_card {w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (U : ∀ w, ι w → Subgroup (Equiv.Perm (Fin w)))
    (D : ∀ w, ι w → ℕ → ℝ) (A : ∀ w, ι w → ℝ) (s : ℕ)
    (hD : ∀ w i b, 0 ≤ D w i b) (hA : ∀ w i, 0 < A w i)
    (hmass : GrowingMenuMassBound w₀ D A) :
    GrowingMenuMassBound w₀ (fun w i b => (Nat.card (U w i) : ℝ) ^ s * D w i b) A :=
  growingMenuMassBound_of_le w₀ hw₀ D _ A 1 s zero_le_one hD hA
    (fun w i b => by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (card_pow_le_width_pow (U w i) s) (hD w i b))
    hmass

end SymmetricSubgroupAsymptotics.OrderMoments

end
