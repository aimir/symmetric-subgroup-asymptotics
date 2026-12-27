module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.SupportRank
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.InvariantSubspaceBound
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-!
# The invariant subspaces of all nonidentity profile symmetries

The linear map of a profile symmetry is injective (`profileLinear_injective`). The symmetries
whose support lies in a set `S` of occurrences number at most `|S|! J^{|S|} ∏ |K_x|`, where `K_x`
is the local kernel (the normalizer elements acting trivially on the local quotient) and every
normalizer has at most `J` times as many elements as its local kernel
(`card_support_subset_le`). So `∑_c y^{|supp c|} ≤ ∏ |K_x| ∑_k (M J y)^k` over all symmetries,
where `M` is the number of occurrences (`sum_pow_support_le`).

With the rigidity bound and `rank(ρ - 1) ≥ |supp|/2`, the invariant subspaces of all symmetries
with a nonidentity linear map number at most `2 B t^{1/2} ∏ |K_x| 2^{R^2/4}`, where `B` is the
rigidity base and `t = B 2^{-R/16}`, once `M J t^{1/4} ≤ 1/2` (`sum_invariantSubspaces_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance rigiditySumPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  (Q : LocalBinaryQuotients U)

section Invertible

theorem localConjLinear_inv_comp (i : ι) (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) :
    (localConjLinear Q i n⁻¹).comp (localConjLinear Q i n) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨u, hu⟩ := Q.surjective i (Multiplicative.ofAdd a)
  have ha : a = Multiplicative.toAdd (Q.quotient i u) := by rw [hu]; rfl
  rw [ha, LinearMap.comp_apply, localConjLinear_apply, localConjLinear_apply, LinearMap.id_apply]
  congr 2
  apply Subtype.ext
  simp only [normalizerConj_apply_coe, Subgroup.coe_inv]
  group

theorem localConjLinear_injective (i : ι)
    (n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) :
    Function.Injective (localConjLinear Q i n) := by
  intro a b h
  have ha := LinearMap.congr_fun (localConjLinear_inv_comp Q i n) a
  have hb := LinearMap.congr_fun (localConjLinear_inv_comp Q i n) b
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
  rw [← ha, ← hb, h]

/-- The linear map of a profile symmetry is injective. -/
theorem profileLinear_injective (c : OrbitProfileCoordinates Ω m U) :
    Function.Injective (profileLinear Q c) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  rw [Submodule.mem_bot]
  funext i j
  have h := profileLinear_apply Q c v i j
  rw [hv] at h
  have h' : localConjLinear Q i (c.2 i j) (v i j) = localConjLinear Q i (c.2 i j) 0 := by
    rw [map_zero, ← h]
    rfl
  exact localConjLinear_injective Q i (c.2 i j) h'

/-- An element of the local group acts trivially on the local quotient. -/
theorem localConjLinear_of_mem (i : ι) (u : U i) :
    localConjLinear Q i ⟨u, Subgroup.le_normalizer u.2⟩ = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨v, hv⟩ := Q.surjective i (Multiplicative.ofAdd a)
  have ha : a = Multiplicative.toAdd (Q.quotient i v) := by rw [hv]; rfl
  rw [ha, localConjLinear_apply, LinearMap.id_apply]
  have hconj : normalizerConj i ⟨u, Subgroup.le_normalizer u.2⟩ v = u * v * u⁻¹ := by
    apply Subtype.ext
    simp
  rw [hconj]
  have hq : Q.quotient i (u * v * u⁻¹) = Q.quotient i v := by
    rw [map_mul, map_mul, map_inv, mul_comm (Q.quotient i u) (Q.quotient i v), mul_assoc,
      mul_inv_cancel, mul_one]
  exact congrArg Multiplicative.toAdd hq

end Invertible

/-- The normalizer elements acting trivially on a local quotient. -/
abbrev LocalKernel (i : ι) :=
  {n : Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i))) // localConjLinear Q i n = LinearMap.id}

theorem card_local_le_localKernel [∀ i, Finite (Ω i)] (i : ι) :
    Nat.card (U i) ≤ Nat.card (LocalKernel Q i) :=
  Nat.card_le_card_of_injective
    (fun u ↦ ⟨⟨u, Subgroup.le_normalizer u.2⟩, localConjLinear_of_mem Q i u⟩)
    fun u v h ↦ Subtype.ext (congrArg (fun k : LocalKernel Q i ↦ (k.1 : Equiv.Perm (Ω i))) h)

section Counting

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- The symmetries with support in `S` number at most `|S|!` times the normalizer choices on `S`
times the local kernel choices off `S`. -/
theorem card_support_subset_le_prod (S : Finset (ProfileOccurrence m)) :
    Nat.card {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S} ≤
      S.card.factorial *
        ((∏ x : S, Nat.card (Subgroup.normalizer (U x.1.1 : Set (Equiv.Perm (Ω x.1.1))))) *
          ∏ x : {x // x ∉ S}, Nat.card (LocalKernel Q x.1.1)) := by
  classical
  -- A symmetry with support in `S` fixes every occurrence outside `S`.
  have hfix : ∀ c : {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S},
      ∀ x, x ∉ S → occurrencePerm c.1 x = x := by
    intro c x hx
    by_contra h
    exact hx (c.2 (Finset.mem_union_left _ (mem_movedOccurrences.mpr h)))
  have hstable : ∀ c : {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S},
      ∀ x, occurrencePerm c.1 x ∈ S ↔ x ∈ S := by
    intro c x
    constructor
    · intro h
      by_contra hx
      rw [hfix c x hx] at h
      exact hx h
    · intro hx
      by_contra h
      have h' : occurrencePerm c.1 x = x := (occurrencePerm c.1).injective (hfix c _ h)
      rw [h'] at h
      exact h hx
  have hker : ∀ c : {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S},
      ∀ x, x ∉ S → localConjLinear Q x.1 (c.1.2 x.1 x.2) = LinearMap.id := by
    intro c x hx
    by_contra h
    apply hx
    apply c.2
    apply Finset.mem_union_right
    simp only [nontrivialFixedOccurrences, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hfix c x hx, h⟩
  let Ψ : {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S} →
      Equiv.Perm S ×
        ((∀ x : S, Subgroup.normalizer (U x.1.1 : Set (Equiv.Perm (Ω x.1.1)))) ×
          (∀ x : {x // x ∉ S}, LocalKernel Q x.1.1)) :=
    fun c ↦ ((occurrencePerm c.1).subtypePerm (hstable c),
      fun x ↦ c.1.2 x.1.1 x.1.2, fun x ↦ ⟨c.1.2 x.1.1 x.1.2, hker c x.1 x.2⟩)
  have hΨ : Function.Injective Ψ := by
    intro c c' h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun p ↦ p.2.1) h
    have h₃ := congrArg (fun p ↦ p.2.2) h
    have hσ : occurrencePerm c.1 = occurrencePerm c'.1 := by
      have e₁ := Equiv.Perm.ofSubtype_subtypePerm (hstable c)
        (fun x hx ↦ by by_contra hS; exact hx (hfix c x hS))
      have e₂ := Equiv.Perm.ofSubtype_subtypePerm (hstable c')
        (fun x hx ↦ by by_contra hS; exact hx (hfix c' x hS))
      rw [← e₁, ← e₂]
      exact congrArg (⇑Equiv.Perm.ofSubtype) h₁
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Equiv.ext
      intro j
      have he := Equiv.congr_fun hσ ⟨i, j⟩
      simp only [occurrencePerm_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] at he
      exact he
    · funext i j
      by_cases hx : (⟨i, j⟩ : ProfileOccurrence m) ∈ S
      · exact congrFun h₂ ⟨⟨i, j⟩, hx⟩
      · exact congrArg Subtype.val (congrFun h₃ ⟨⟨i, j⟩, hx⟩)
  have hcard := Nat.card_le_card_of_injective Ψ hΨ
  rw [Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_pi, Nat.card_pi,
    Nat.card_eq_finsetCard] at hcard
  exact hcard

/-- The symmetries with support in `S` number at most `|S|! J^{|S|} ∏ |K_x|`. -/
theorem card_support_subset_le (J : ℕ)
    (hJ : ∀ i, Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) ≤
      J * Nat.card (LocalKernel Q i))
    (S : Finset (ProfileOccurrence m)) :
    Nat.card {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S} ≤
      S.card.factorial * J ^ S.card * ∏ x : ProfileOccurrence m, Nat.card (LocalKernel Q x.1) := by
  classical
  refine (card_support_subset_le_prod Q S).trans ?_
  have hS : ∏ x : S, Nat.card (Subgroup.normalizer (U x.1.1 : Set (Equiv.Perm (Ω x.1.1)))) ≤
      J ^ S.card * ∏ x : S, Nat.card (LocalKernel Q x.1.1) := by
    calc
      _ ≤ ∏ x : S, J * Nat.card (LocalKernel Q x.1.1) :=
        Finset.prod_le_prod' fun x _ ↦ hJ _
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hsplit : (∏ x : S, Nat.card (LocalKernel Q x.1.1)) *
      ∏ x : {x // x ∉ S}, Nat.card (LocalKernel Q x.1.1) =
      ∏ x : ProfileOccurrence m, Nat.card (LocalKernel Q x.1) := by
    convert Fintype.prod_subtype_mul_prod_subtype (fun x : ProfileOccurrence m ↦ x ∈ S)
      (fun x ↦ Nat.card (LocalKernel Q x.1))
  calc
    _ ≤ S.card.factorial * ((J ^ S.card * ∏ x : S, Nat.card (LocalKernel Q x.1.1)) *
          ∏ x : {x // x ∉ S}, Nat.card (LocalKernel Q x.1.1)) := by
      gcongr
    _ = _ := by
      rw [← hsplit]
      ring

/-- The local kernels give symmetries with identity linear map. -/
theorem prod_localKernel_le :
    ∏ x : ProfileOccurrence m, Nat.card (LocalKernel Q x.1) ≤
      Nat.card {c : OrbitProfileCoordinates Ω m U // profileLinear Q c = LinearMap.id} := by
  classical
  rw [← Nat.card_pi]
  refine Nat.card_le_card_of_injective
    (fun k ↦ ⟨(1, fun i j ↦ (k ⟨i, j⟩).1), ?_⟩) ?_
  · apply LinearMap.ext
    intro v
    funext i j
    change localConjLinear Q i (k ⟨i, j⟩).1 (v i j) = v i j
    rw [(k ⟨i, j⟩).2, LinearMap.id_apply]
  · intro k k' h
    funext x
    apply Subtype.ext
    have h' := congrArg (fun c : {c : OrbitProfileCoordinates Ω m U //
      profileLinear Q c = LinearMap.id} ↦ c.1.2 x.1 x.2) h
    exact h'

/-- The support moment of all symmetries. -/
theorem sum_pow_support_le (J : ℕ)
    (hJ : ∀ i, Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) ≤
      J * Nat.card (LocalKernel Q i))
    [Fintype (OrbitProfileCoordinates Ω m U)] {y : ℝ} (hy : 0 ≤ y) :
    ∑ c : OrbitProfileCoordinates Ω m U, y ^ (profileSupport Q c).card ≤
      (∏ x : ProfileOccurrence m, (Nat.card (LocalKernel Q x.1) : ℝ)) *
        ∑ k ∈ Finset.range (Fintype.card (ProfileOccurrence m) + 1),
          ((Fintype.card (ProfileOccurrence m) : ℝ) * J * y) ^ k := by
  classical
  set M := Fintype.card (ProfileOccurrence m)
  set KL : ℝ := ∏ x : ProfileOccurrence m, (Nat.card (LocalKernel Q x.1) : ℝ)
  have hKL : 0 ≤ KL := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (OrbitProfileCoordinates Ω m U)))
    (t := (Finset.univ : Finset (ProfileOccurrence m)).powerset)
    (g := profileSupport Q) (fun c _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun c ↦ y ^ (profileSupport Q c).card)
  rw [← hfib]
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset (ProfileOccurrence m)).powerset,
        KL * ((S.card.factorial : ℝ) * (J * y) ^ S.card) := by
      apply Finset.sum_le_sum
      intro S _
      calc
        _ = ((Finset.univ.filter fun c ↦ profileSupport Q c = S).card : ℝ) * y ^ S.card := by
          rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2],
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.card {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S} : ℝ) *
            y ^ S.card := by
          gcongr
          have hinj := Nat.card_le_card_of_injective
            (fun c : ↥(Finset.univ.filter fun c : OrbitProfileCoordinates Ω m U ↦
                profileSupport Q c = S) ↦
              (⟨c.1, (Finset.mem_filter.mp c.2).2.le⟩ :
                {c : OrbitProfileCoordinates Ω m U // profileSupport Q c ⊆ S}))
            (fun c c' h ↦ by
              have h' := congrArg Subtype.val h
              exact Subtype.ext h')
          rw [Nat.card_eq_finsetCard] at hinj
          exact_mod_cast hinj
        _ ≤ ((S.card.factorial * J ^ S.card *
            ∏ x : ProfileOccurrence m, Nat.card (LocalKernel Q x.1) : ℕ) : ℝ) * y ^ S.card := by
          gcongr
          exact_mod_cast card_support_subset_le Q J hJ S
        _ = _ := by
          push_cast
          rw [mul_pow]
          ring
    _ = KL * ∑ S ∈ (Finset.univ : Finset (ProfileOccurrence m)).powerset,
        ((S.card.factorial : ℝ) * (J * y) ^ S.card) := by rw [Finset.mul_sum]
    _ = KL * ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * ((k.factorial : ℝ) * (J * y) ^ k) := by
      rw [Finset.sum_powerset_apply_card (fun k ↦ (k.factorial : ℝ) * (J * y) ^ k)]
      simp only [nsmul_eq_mul, Finset.card_univ]
      rfl
    _ ≤ KL * ∑ k ∈ Finset.range (M + 1), ((M : ℝ) * J * y) ^ k := by
      gcongr with k hk
      have hd : (M.choose k : ℝ) * k.factorial ≤ (M : ℝ) ^ k := by
        have h := Nat.descFactorial_le_pow M k
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h
        exact_mod_cast (by rw [mul_comm]; exact h)
      have hJy : 0 ≤ (J * y) ^ k := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hy) k
      calc
        (M.choose k : ℝ) * ((k.factorial : ℝ) * (J * y) ^ k) =
            ((M.choose k : ℝ) * k.factorial) * (J * y) ^ k := by ring
        _ ≤ (M : ℝ) ^ k * (J * y) ^ k := mul_le_mul_of_nonneg_right hd hJy
        _ = _ := by rw [← mul_pow, mul_assoc]

end Counting

section Sum

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [Fintype (OrbitProfileCoordinates Ω m U)]

omit [Fintype (OrbitProfileCoordinates Ω m U)] in
/-- The invariant subspaces of one symmetry with nonidentity linear map number at most
`B t^{1/2} (t^{1/4})^q 2^{R^2/4}`, where `q` is the support of the symmetry. -/
theorem invariantSubspaces_card_le_support (hrank : ∀ i, 1 ≤ Q.rank i)
    (ht : rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
      (2 : ℝ) ^ (-(finrank (ZMod 2) (ProfileSpace m Q) : ℝ) / 16) ≤ 1)
    (c : OrbitProfileCoordinates Ω m U) (hc : profileLinear Q c ≠ LinearMap.id) :
    (Nat.card (InvariantSubspaces (profileLinear Q c)) : ℝ) ≤
      rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
        (rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
          (2 : ℝ) ^ (-(finrank (ZMod 2) (ProfileSpace m Q) : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
        ((rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
          (2 : ℝ) ^ (-(finrank (ZMod 2) (ProfileSpace m Q) : ℝ) / 16)) ^ ((1 : ℝ) / 4)) ^
            (profileSupport Q c).card *
        (2 : ℝ) ^ ((finrank (ZMod 2) (ProfileSpace m Q) : ℝ) ^ 2 / 4) := by
  classical
  set R := finrank (ZMod 2) (ProfileSpace m Q)
  set B := rigidityBase R
  set t : ℝ := B * (2 : ℝ) ^ (-(R : ℝ) / 16)
  have hB : 1 ≤ B := one_le_rigidityBase R
  have ht0 : 0 < t := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  set f := finrank (ZMod 2) (profileFixedSpace Q c)
  have hfR : f ≤ R := Submodule.finrank_le _
  have hr1 : 1 ≤ R - f := by
    by_contra h
    have hfeq : f = R := by omega
    apply hc
    have htop : profileFixedSpace Q c = ⊤ := Submodule.eq_top_of_finrank_eq hfeq
    apply LinearMap.ext
    intro v
    have hv : v ∈ profileFixedSpace Q c := htop ▸ Submodule.mem_top
    rw [LinearMap.id_apply]
    exact (mem_profileFixedSpace Q).mp hv
  have hsupp := card_profileSupport_le_two_mul_rank Q hrank c
  have hrig := invariantSubspaces_card_le_rank R (V := ProfileSpace m Q) rfl (profileLinear Q c)
    (profileLinear_injective Q c)
  refine hrig.trans ?_
  -- `B^{r+1} 2^{R^2/4 - rR/16} = B t^r 2^{R^2/4}`.
  have hsplit : B ^ (R - f + 1) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4 - ((R - f : ℕ) : ℝ) * R / 16) =
      B * t ^ ((R - f : ℕ) : ℝ) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) := by
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul
      (by norm_num), Real.rpow_natCast, pow_succ]
    rw [show (R : ℝ) ^ 2 / 4 - ((R - f : ℕ) : ℝ) * R / 16 =
      (R : ℝ) ^ 2 / 4 + (-(R : ℝ) / 16 * ((R - f : ℕ) : ℝ)) by ring, Real.rpow_add (by norm_num)]
    ring
  rw [hsplit]
  have hexp : (1 : ℝ) / 2 + (profileSupport Q c).card / 4 ≤ ((R - f : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((R - f : ℕ) : ℝ) := by exact_mod_cast hr1
    have h2 : ((profileSupport Q c).card : ℝ) ≤ 2 * ((R - f : ℕ) : ℝ) := by exact_mod_cast hsupp
    linarith
  have htr : t ^ ((R - f : ℕ) : ℝ) ≤ t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    apply Real.rpow_le_rpow_of_exponent_ge ht0 ht
    linarith
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) := Real.rpow_nonneg (by norm_num) _
  calc
    B * t ^ ((R - f : ℕ) : ℝ) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) ≤
        B * (t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card) *
          (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) := by gcongr
    _ = _ := by ring

open Classical in
/-- The invariant subspaces of all symmetries with nonidentity linear map. -/
theorem sum_invariantSubspaces_le (hrank : ∀ i, 1 ≤ Q.rank i) (J : ℕ)
    (hJ : ∀ i, Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) ≤
      J * Nat.card (LocalKernel Q i))
    (ht : rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
      (2 : ℝ) ^ (-(finrank (ZMod 2) (ProfileSpace m Q) : ℝ) / 16) ≤ 1)
    (hsmall : (Fintype.card (ProfileOccurrence m) : ℝ) * J *
      (rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
        (2 : ℝ) ^ (-(finrank (ZMod 2) (ProfileSpace m Q) : ℝ) / 16)) ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    ∑ c : {c : OrbitProfileCoordinates Ω m U // profileLinear Q c ≠ LinearMap.id},
        (Nat.card (InvariantSubspaces (profileLinear Q c.1)) : ℝ) ≤
      2 * rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
        (rigidityBase (finrank (ZMod 2) (ProfileSpace m Q)) *
          (2 : ℝ) ^ (-(finrank (ZMod 2) (ProfileSpace m Q) : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
        (∏ x : ProfileOccurrence m, (Nat.card (LocalKernel Q x.1) : ℝ)) *
        (2 : ℝ) ^ ((finrank (ZMod 2) (ProfileSpace m Q) : ℝ) ^ 2 / 4) := by
  classical
  set R := finrank (ZMod 2) (ProfileSpace m Q)
  set B := rigidityBase R
  set t : ℝ := B * (2 : ℝ) ^ (-(R : ℝ) / 16)
  set M := Fintype.card (ProfileOccurrence m)
  set KL : ℝ := ∏ x : ProfileOccurrence m, (Nat.card (LocalKernel Q x.1) : ℝ)
  have hB : 1 ≤ B := one_le_rigidityBase R
  have ht0 : 0 < t := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hKL : 0 ≤ KL := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- The bound for one symmetry.
  have hone : ∀ c : OrbitProfileCoordinates Ω m U, profileLinear Q c ≠ LinearMap.id →
      (Nat.card (InvariantSubspaces (profileLinear Q c)) : ℝ) ≤
        B * t ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4)) ^ (profileSupport Q c).card *
          (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) :=
    fun c hc ↦ invariantSubspaces_card_le_support Q hrank ht c hc
  -- Sum over the symmetries.
  set y : ℝ := t ^ ((1 : ℝ) / 4)
  have hy : 0 ≤ y := Real.rpow_nonneg ht0.le _
  have hmoment := sum_pow_support_le (m := m) Q J hJ hy
  have hgeom : ∑ k ∈ Finset.range (M + 1), ((M : ℝ) * J * y) ^ k ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (M + 1), (1 / (2 : ℝ)) ^ k := by
        gcongr
      _ ≤ 2 := sum_geometric_two_le _
  have hC : 0 ≤ B * t ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _))
      (Real.rpow_nonneg (by norm_num) _)
  calc
    _ ≤ ∑ c : {c : OrbitProfileCoordinates Ω m U // profileLinear Q c ≠ LinearMap.id},
        B * t ^ ((1 : ℝ) / 2) * y ^ (profileSupport Q c.1).card * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) :=
      Finset.sum_le_sum fun c _ ↦ hone c.1 c.2
    _ ≤ ∑ c : OrbitProfileCoordinates Ω m U,
        B * t ^ ((1 : ℝ) / 2) * y ^ (profileSupport Q c).card * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun c ↦ profileLinear Q c ≠ LinearMap.id)
        (fun c ↦ by simp) (fun c ↦ B * t ^ ((1 : ℝ) / 2) * y ^ (profileSupport Q c).card *
          (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun c _ _ ↦ by positivity
    _ = B * t ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) *
        ∑ c : OrbitProfileCoordinates Ω m U, y ^ (profileSupport Q c).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ B * t ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((R : ℝ) ^ 2 / 4) * (KL * 2) := by
      gcongr
      exact hmoment.trans (mul_le_mul_of_nonneg_left hgeom hKL)
    _ = _ := by ring

end Sum

end SymmetricSubgroupAsymptotics
