module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FixedPointFreeSubspaces
public import SymmetricSubgroupAsymptotics.Counting.IsotropicSubspaces

@[expose] public section

/-!
# Few subspaces are invariant under a map far from the identity

Let `g` be an injective endomorphism of a binary space of dimension `R`, and let `r` be the rank
of `g - 1`. Then the `g`-invariant subspaces number at most
`(8 (1 + E) (R + 1))^{r+1} 2^{R^2/4 - r R/16}`, where `E = 1/eulerProduct`
(`invariantSubspaces_card_le_rank`). Since there are about `2^{R^2/4}` subspaces in all, a map
with `r ≥ 1` fixes an exponentially small proportion of them.

The proof is by induction on `R`. If `g` has no fixed vector, the bound for maps without fixed
vectors applies. Otherwise the subspaces invariant under `g` number at most the subspaces of its
fixed space `F` times the invariant subspaces of `V/F` (`invariantSubspaces_card_le_fixed_mul`),
and the induced map on `V/F` has a fixed space of dimension at most `dim F`
(`finrank_fixedQuotient_le`).
-/

set_option autoImplicit false
noncomputable section

universe u

namespace SymmetricSubgroupAsymptotics

local instance invariantSubspaceBoundPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module Submodule

section Linear

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem mkQ_fixedQuotientMap (g : V →ₗ[ZMod 2] V) (x : V) :
    fixedQuotientMap g ((LinearMap.ker (g - LinearMap.id)).mkQ x) =
      (LinearMap.ker (g - LinearMap.id)).mkQ (g x) := by
  simp [fixedQuotientMap]

/-- The map induced on the quotient by the fixed space of an injective map is injective. -/
theorem fixedQuotientMap_injective {g : V →ₗ[ZMod 2] V} (hg : Function.Injective g) :
    Function.Injective (fixedQuotientMap g) := by
  set F := LinearMap.ker (g - LinearMap.id)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective F y
  rw [LinearMap.mem_ker, mkQ_fixedQuotientMap, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hy
  have hgx : g (g x) = g x := by
    have h := LinearMap.mem_ker.mp hy
    simpa [sub_eq_zero] using h
  have hx : x ∈ F := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hg hgx
  rw [Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact hx

theorem finrank_comap_subtype_of_le [FiniteDimensional (ZMod 2) V]
    {F T : Submodule (ZMod 2) V} (h : F ≤ T) :
    finrank (ZMod 2) (F.comap T.subtype) = finrank (ZMod 2) F :=
  (Submodule.comapSubtypeEquivOfLe h).finrank_eq

/-- The induced map on `V/F` has a fixed space of dimension at most `dim F`. -/
theorem finrank_fixedQuotient_le [FiniteDimensional (ZMod 2) V] (g : V →ₗ[ZMod 2] V) :
    finrank (ZMod 2) (LinearMap.ker (fixedQuotientMap g - LinearMap.id)) ≤
      finrank (ZMod 2) (LinearMap.ker (g - LinearMap.id)) := by
  set F := LinearMap.ker (g - LinearMap.id) with hFdef
  set S := LinearMap.ker (fixedQuotientMap g - LinearMap.id)
  set T := S.comap F.mkQ
  have hFT : F ≤ T := by
    intro x hx
    rw [Submodule.mem_comap]
    have h0 : F.mkQ x = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hx
    rw [h0]
    exact S.zero_mem
  have h1 : finrank (ZMod 2) S + finrank (ZMod 2) F = finrank (ZMod 2) T := by
    have h := LinearMap.finrank_range_add_finrank_ker (F.mkQ.domRestrict T)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective F),
      finrank_comap_subtype_of_le hFT] at h
    exact h
  have hrange : T.map (g - LinearMap.id) ≤ F := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (fixedQuotientMap g - LinearMap.id : _ →ₗ[ZMod 2] _) (F.mkQ x) = 0 := hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, mkQ_fixedQuotientMap, sub_eq_zero] at hx'
    have h0 : F.mkQ ((g - LinearMap.id : V →ₗ[ZMod 2] V) x) = 0 := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hx', sub_self]
    exact (Submodule.Quotient.mk_eq_zero F).mp h0
  have h2 : finrank (ZMod 2) (T.map (g - LinearMap.id)) + finrank (ZMod 2) F =
      finrank (ZMod 2) T := by
    have h := LinearMap.finrank_range_add_finrank_ker ((g - LinearMap.id).domRestrict T)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← hFdef,
      finrank_comap_subtype_of_le hFT] at h
    exact h
  have hmono := Submodule.finrank_mono hrange
  have e1 : finrank (ZMod 2) S = finrank (ZMod 2) (T.map (g - LinearMap.id)) :=
    Nat.add_right_cancel (h1.trans h2.symm)
  exact e1.le.trans hmono

end Linear

section Bound

/-- The base of the constant in the rigidity bound. -/
def rigidityBase (R : ℕ) : ℝ := 8 * (1 + eulerProduct⁻¹) * (R + 1)

theorem one_le_rigidityBase (R : ℕ) : 1 ≤ rigidityBase R := by
  have he : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  unfold rigidityBase
  have : (1 : ℝ) ≤ R + 1 := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  nlinarith

/-- A binary space of dimension `s` has at most `(s + 1) (1 + E) 2^{s^2/4}` subspaces. -/
theorem binarySubspaceCount_le_base (s : ℕ) :
    (binarySubspaceCount s : ℝ) ≤ (s + 1) * (1 + eulerProduct⁻¹) * (2 : ℝ) ^ ((s : ℝ) ^ 2 / 4) := by
  refine (binarySubspaceCount_le_rpow s).trans ?_
  have he : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hs : (0 : ℝ) ≤ s + 1 := by positivity
  gcongr
  linarith

/-- The real form of the bound for maps without fixed vectors. -/
theorem invariantSubspaces_card_le_of_fixedPointFree {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] [FiniteDimensional (ZMod 2) V]
    {g : V →ₗ[ZMod 2] V} (hg : Function.Injective g)
    (hg1 : Function.Injective (g - LinearMap.id : V →ₗ[ZMod 2] V)) :
    (Nat.card (InvariantSubspaces g) : ℝ) ≤
      (finrank (ZMod 2) V + 1) *
        (2 : ℝ) ^ (((finrank (ZMod 2) V : ℝ) + 1) / 2 + ((finrank (ZMod 2) V : ℝ) + 1) ^ 2 / 8) := by
  classical
  set e := finrank (ZMod 2) V
  haveI : Fintype (InvariantSubspaces g) := Fintype.ofFinite _
  have hsplit : Nat.card (InvariantSubspaces g) = ∑ w ∈ Finset.range (e + 1),
      Nat.card {W : InvariantSubspaces g // finrank (ZMod 2) W.val = w} := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun W : InvariantSubspaces g ↦ finrank (ZMod 2) W.val)
        (t := Finset.range (e + 1))
        (fun W _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le W.val)))]
    apply Finset.sum_congr rfl
    intro w _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsplit, Nat.cast_sum]
  set X : ℝ := ((e : ℝ) + 1) / 2 + ((e : ℝ) + 1) ^ 2 / 8
  calc
    _ ≤ ∑ _w ∈ Finset.range (e + 1), (2 : ℝ) ^ X := by
      apply Finset.sum_le_sum
      intro w hw
      have hwe : w ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      set k := (w + 1) / 2 with hkdef
      have hk : w ≤ 2 * k := by omega
      have h := invariantSubspaces_finrank_card_le hg hg1 w k hk
      set n := Nat.card {W : InvariantSubspaces g // finrank (ZMod 2) W.val = w}
      -- `3^k 2^{wk} n ≤ 4^k 2^{ek}` gives `n ≤ 2^k 2^{(e-w)k}`.
      have hsplitpow : 2 ^ (e * k) = 2 ^ (w * k) * 2 ^ ((e - w) * k) := by
        rw [← pow_add]
        congr 1
        rw [← Nat.add_mul, Nat.add_sub_cancel' hwe]
      rw [hsplitpow] at h
      have h' : 3 ^ k * n ≤ 4 ^ k * 2 ^ ((e - w) * k) := by
        have hpos : 0 < 2 ^ (w * k) := by positivity
        have h'' : 2 ^ (w * k) * (3 ^ k * n) ≤ 2 ^ (w * k) * (4 ^ k * 2 ^ ((e - w) * k)) := by
          calc
            2 ^ (w * k) * (3 ^ k * n) = 3 ^ k * 2 ^ (w * k) * n := by ring
            _ ≤ 4 ^ k * (2 ^ (w * k) * 2 ^ ((e - w) * k)) := h
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_left h'' hpos
      have hn : (n : ℝ) ≤ 2 ^ (k + (e - w) * k) := by
        have h4 : (4 : ℝ) ^ k ≤ 3 ^ k * 2 ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hr : (3 : ℝ) ^ k * n ≤ 4 ^ k * 2 ^ ((e - w) * k) := by exact_mod_cast h'
        have h3 : (0 : ℝ) < 3 ^ k := by positivity
        rw [pow_add]
        nlinarith [pow_pos (two_pos (α := ℝ)) ((e - w) * k)]
      have hexp : ((k + (e - w) * k : ℕ) : ℝ) ≤ X := by
        have h2k : (2 * k : ℝ) ≤ w + 1 := by exact_mod_cast (by omega : 2 * k ≤ w + 1)
        have hw : (w : ℝ) ≤ e := by exact_mod_cast hwe
        have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        simp only [X]
        push_cast [Nat.cast_sub hwe]
        nlinarith [mul_le_mul_of_nonneg_right h2k (by linarith : (0 : ℝ) ≤ 1 + ((e : ℝ) - w)),
          sq_nonneg (2 * (w : ℝ) - e)]
      calc
        (n : ℝ) ≤ 2 ^ (k + (e - w) * k) := hn
        _ = (2 : ℝ) ^ ((k + (e - w) * k : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

/-- The rigidity bound for injective maps. -/
theorem invariantSubspaces_card_le_rank (R : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] [FiniteDimensional (ZMod 2) V],
      finrank (ZMod 2) V = R → ∀ g : V →ₗ[ZMod 2] V, Function.Injective g →
      (Nat.card (InvariantSubspaces g) : ℝ) ≤
        rigidityBase R ^ (R - finrank (ZMod 2) (LinearMap.ker (g - LinearMap.id)) + 1) *
          (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 -
            ((R - finrank (ZMod 2) (LinearMap.ker (g - LinearMap.id)) : ℕ) : ℝ) * R / 16) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro V _ _ _ _ hR g hg
  set F := LinearMap.ker (g - LinearMap.id) with hFdef
  set f := finrank (ZMod 2) F with hfdef
  have hfR : f ≤ R := hR ▸ Submodule.finrank_le F
  set r := R - f with hrdef
  have hRfr : (R : ℝ) = f + r := by
    rw [hrdef, Nat.cast_sub hfR]
    ring
  have hE : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hB1 := one_le_rigidityBase R
  by_cases hf0 : f = 0
  · -- No fixed vectors.
    have hker : F = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← hfdef]; exact hf0)
    have hg1 : Function.Injective (g - LinearMap.id : V →ₗ[ZMod 2] V) := LinearMap.ker_eq_bot.mp hker
    have h := invariantSubspaces_card_le_of_fixedPointFree hg hg1
    rw [hR] at h
    have hr : r = R := by omega
    rw [hr]
    refine h.trans ?_
    -- `(R+1) 2^{(R+1)/2 + (R+1)^2/8} ≤ base^{R+1} 2^{3R^2/16}`.
    have hbase : (R + 1 : ℝ) * 8 ^ (R + 1) ≤ rigidityBase R ^ (R + 1) := by
      have hb : (8 : ℝ) * (R + 1) ≤ rigidityBase R := by
        unfold rigidityBase
        nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
      calc
        (R + 1 : ℝ) * 8 ^ (R + 1) ≤ (8 * (R + 1)) ^ (R + 1) := by
          rw [mul_pow]
          have h1 : (R + 1 : ℝ) ≤ (R + 1) ^ (R + 1) :=
            le_self_pow₀ (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]) (by omega)
          nlinarith [pow_pos (show (0 : ℝ) < 8 by norm_num) (R + 1)]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _
    have h8 : (8 : ℝ) ^ (R + 1) = (2 : ℝ) ^ ((3 * (R + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]
      norm_num
    calc
      (R + 1 : ℝ) * (2 : ℝ) ^ (((R : ℝ) + 1) / 2 + ((R : ℝ) + 1) ^ 2 / 8)
          ≤ (R + 1 : ℝ) * ((2 : ℝ) ^ ((3 * (R + 1) : ℕ) : ℝ) *
              (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - (R : ℝ) * R / 16)) := by
        rw [← Real.rpow_add (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
      _ = (R + 1 : ℝ) * 8 ^ (R + 1) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - (R : ℝ) * R / 16) := by
        rw [h8]
        ring
      _ ≤ _ := by
        gcongr
  · -- A fixed vector: pass to the quotient by the fixed space.
    have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr hf0
    haveI : Finite (V ⧸ LinearMap.ker (g - LinearMap.id)) := Module.finite_of_finite (ZMod 2)
    have hstep := invariantSubspaces_card_le_fixed_mul g
    have hQdim : finrank (ZMod 2) (V ⧸ F) = r := by
      have h := Submodule.finrank_quotient_add_finrank F
      omega
    have hgbar := fixedQuotientMap_injective hg
    set f' := finrank (ZMod 2) (LinearMap.ker (fixedQuotientMap g - LinearMap.id))
    have hf'f : f' ≤ f := finrank_fixedQuotient_le g
    have hf'r : f' ≤ r := hQdim ▸ Submodule.finrank_le _
    have hGf := binarySubspaceCount_le_base f
    have hstepR : (Nat.card (InvariantSubspaces g) : ℝ) ≤
        (binarySubspaceCount f : ℝ) * Nat.card (InvariantSubspaces (fixedQuotientMap g)) := by
      exact_mod_cast hstep
    have hGpos : (0 : ℝ) ≤ binarySubspaceCount f := Nat.cast_nonneg _
    by_cases hf'0 : f' = 0
    · -- The induced map has no fixed vectors.
      have hker : LinearMap.ker (fixedQuotientMap g - LinearMap.id) = ⊥ :=
        Submodule.finrank_eq_zero.mp
          (show finrank (ZMod 2) (LinearMap.ker (fixedQuotientMap g - LinearMap.id)) = 0 from hf'0)
      have h := invariantSubspaces_card_le_of_fixedPointFree hgbar (LinearMap.ker_eq_bot.mp hker)
      rw [hQdim] at h
      refine hstepR.trans ((mul_le_mul hGf h (Nat.cast_nonneg _) (by positivity)).trans ?_)
      -- Exponent arithmetic.
      have hfr : (f : ℝ) ^ 2 / 4 + ((r : ℝ) + 1) / 2 + ((r : ℝ) + 1) ^ 2 / 8 ≤
          ((R : ℝ) ^ 2 / 4 - (r : ℝ) * R / 16) + (3 * (r + 1) : ℕ) := by
        rw [hRfr]
        push_cast
        have hf0' : (1 : ℝ) ≤ f := by exact_mod_cast hf1
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ f) hr0]
      have hconst : ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * ((r : ℝ) + 1) *
          (2 : ℝ) ^ ((3 * (r + 1) : ℕ) : ℝ) ≤ rigidityBase R ^ (r + 1) := by
        have h8 : (2 : ℝ) ^ ((3 * (r + 1) : ℕ) : ℝ) = 8 ^ (r + 1) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
        rw [h8]
        unfold rigidityBase
        rw [mul_pow, mul_pow]
        have hE1 : (1 + eulerProduct⁻¹) ≤ (1 + eulerProduct⁻¹) ^ (r + 1) :=
          le_self_pow₀ (by linarith) (by omega)
        have hR1 : ((f : ℝ) + 1) * ((r : ℝ) + 1) ≤ ((R : ℝ) + 1) ^ (r + 1) := by
          rcases Nat.eq_zero_or_pos r with hr | hr
          · have : (R : ℝ) = f := by rw [hRfr, hr]; simp
            rw [hr]
            simp [this]
          · calc
              ((f : ℝ) + 1) * ((r : ℝ) + 1) ≤ ((R : ℝ) + 1) ^ 2 := by
                rw [hRfr, sq]
                nlinarith [(Nat.cast_nonneg f : (0 : ℝ) ≤ f), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
              _ ≤ _ := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
                (by omega)
        have h8p : (0 : ℝ) < 8 ^ (r + 1) := by positivity
        have hEp : (0 : ℝ) ≤ 1 + eulerProduct⁻¹ := by linarith
        calc
          ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * ((r : ℝ) + 1) * 8 ^ (r + 1)
              = 8 ^ (r + 1) * (1 + eulerProduct⁻¹) * (((f : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
          _ ≤ 8 ^ (r + 1) * (1 + eulerProduct⁻¹) ^ (r + 1) * ((R : ℝ) + 1) ^ (r + 1) := by
            gcongr
      calc
        (f + 1) * (1 + eulerProduct⁻¹) * (2 : ℝ) ^ ((f : ℝ) ^ 2 / 4) *
            ((r + 1) * (2 : ℝ) ^ (((r : ℝ) + 1) / 2 + ((r : ℝ) + 1) ^ 2 / 8))
            = ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * ((r : ℝ) + 1) *
              (2 : ℝ) ^ ((f : ℝ) ^ 2 / 4 + ((r : ℝ) + 1) / 2 + ((r : ℝ) + 1) ^ 2 / 8) := by
          rw [add_assoc ((f : ℝ) ^ 2 / 4), Real.rpow_add (by norm_num : (0 : ℝ) < 2) ((f : ℝ) ^ 2 / 4)]
          ring
        _ ≤ ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * ((r : ℝ) + 1) *
              ((2 : ℝ) ^ ((3 * (r + 1) : ℕ) : ℝ) *
                (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - (r : ℝ) * R / 16)) := by
          rw [← Real.rpow_add (by norm_num)]
          have hc0 : (0 : ℝ) ≤ ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * ((r : ℝ) + 1) :=
            mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hc0
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ rigidityBase R ^ (r + 1) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - (r : ℝ) * R / 16) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hconst (by positivity)
    · -- The induced map has a fixed vector: induction.
      have hrR : r < R := by omega
      have hih := ih r hrR hQdim (fixedQuotientMap g) hgbar
      set r' := r - f' with hr'def
      have hr'r : r' + 1 ≤ r := by omega
      have hrr' : r - r' ≤ f := by omega
      refine hstepR.trans ((mul_le_mul hGf hih (Nat.cast_nonneg _) (by positivity)).trans ?_)
      have hexp : (f : ℝ) ^ 2 / 4 + ((r : ℝ) ^ 2 / 4 - (r' : ℝ) * r / 16) ≤
          (R : ℝ) ^ 2 / 4 - (r : ℝ) * R / 16 := by
        rw [hRfr]
        have h1 : ((r : ℝ) - r') ≤ f := by
          have : ((r - r' : ℕ) : ℝ) ≤ f := by exact_mod_cast hrr'
          rwa [Nat.cast_sub (by omega)] at this
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hf0' : (0 : ℝ) ≤ f := Nat.cast_nonneg f
        nlinarith [mul_le_mul_of_nonneg_left h1 hr0]
      have hbase : rigidityBase r ≤ rigidityBase R := by
        unfold rigidityBase
        have : (r : ℝ) ≤ R := by exact_mod_cast (by omega : r ≤ R)
        have hE' : (0 : ℝ) ≤ 8 * (1 + eulerProduct⁻¹) := by positivity
        nlinarith
      have hconst : ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * rigidityBase r ^ (r' + 1) ≤
          rigidityBase R ^ (r + 1) := by
        have hf : ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) ≤ rigidityBase R := by
          unfold rigidityBase
          have : (f : ℝ) ≤ R := by exact_mod_cast hfR
          nlinarith
        calc
          ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * rigidityBase r ^ (r' + 1)
              ≤ rigidityBase R * rigidityBase R ^ (r' + 1) := by
            have hBr : 0 ≤ rigidityBase r := le_trans zero_le_one (one_le_rigidityBase r)
            have hBR : 0 ≤ rigidityBase R := le_trans zero_le_one hB1
            exact mul_le_mul hf (pow_le_pow_left₀ hBr hbase _) (pow_nonneg hBr _) hBR
          _ = rigidityBase R ^ (r' + 2) := by ring
          _ ≤ rigidityBase R ^ (r + 1) := pow_le_pow_right₀ hB1 (by omega)
      have hr'cast : ((r - f' : ℕ) : ℝ) = (r' : ℝ) := rfl
      calc
        (f + 1) * (1 + eulerProduct⁻¹) * (2 : ℝ) ^ ((f : ℝ) ^ 2 / 4) *
            (rigidityBase r ^ (r - f' + 1) *
              (2 : ℝ) ^ ((r : ℝ) ^ 2 / 4 - ((r - f' : ℕ) : ℝ) * r / 16))
            = ((f : ℝ) + 1) * (1 + eulerProduct⁻¹) * rigidityBase r ^ (r' + 1) *
              (2 : ℝ) ^ ((f : ℝ) ^ 2 / 4 + ((r : ℝ) ^ 2 / 4 - (r' : ℝ) * r / 16)) := by
          rw [Real.rpow_add (by norm_num), hr'cast]
          ring
        _ ≤ rigidityBase R ^ (r + 1) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - (r : ℝ) * R / 16) := by
          gcongr
          · norm_num

end Bound

end SymmetricSubgroupAsymptotics
