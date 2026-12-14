import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyExceptionalThreeSylow
import SymmetricSubgroupAsymptotics.External.Burnside.Burnside

/-! The binary head bound `16 · dim Hom_G(M, 𝔽₂) ≤ 5 |X|` for transitive groups of degree 24 and 48.
With `TraceyExceptionalThreeSylow` (degree at least 96) this proves the consequence of Tracey's
Corollary 3.12 that is used, `TraceyBinaryExceptionalThreeInput`, without the classification.

If no prime `p ≥ 5` divides `|G|`, then `G` is soluble by Burnside's theorem, and the soluble formula
applies. Otherwise let `C` be a Sylow `p`-subgroup of `G` and `F` its set of fixed points, `f = |F|`.
The normalizer of `C` is transitive on `F`. For a prime `q` let `H = C Q`, where `Q` is a Sylow
`q`-subgroup of the normalizer; `H` is soluble. The orbits of `H` on `F` are orbits of `Q`, so their
sizes are powers of `q` divisible by the `q`-part of `f`. The other orbits have size divisible by `p`,
so the soluble formula is at most a fifth of their size. Hence, if `c` is an odd power of `q`
dividing `f`, or `c = q = 2` and `f` is even, the head is at most `f / c + (|X| - f) / 5`
(`head_local_bound`). For every possible `f` some `q` and `c` make this small enough. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped BigOperators Classical
attribute [local instance] Fintype.ofFinite
namespace SymmetricSubgroupAsymptotics
open MulAction

/-- A weighted form of `head_le_sum_of_soluble_subgroup`. -/
theorem head_weighted_of_soluble_subgroup
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (N : Subgroup G) [Group.IsSolvable N]
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X))
    (W : ℕ) (hW : 0 < W) (w : X → ℕ)
    (h : ∀ (x : X) (d : ℕ), TraceyBinarySolubleFormulaBounds (orbit N x).ncard d →
      W * d ≤ ∑ y : orbit N x, w y) :
    W * Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
      (Representation.trivial (ZMod 2) G (ZMod 2))) ≤ ∑ x, w x := by
  have hsum : ∑ o : orbitRel.Quotient N X, ∑ y : o.orbit, w y = ∑ x, w x := by
    rw [← Fintype.sum_sigma (fun s : (Σ o : orbitRel.Quotient N X, o.orbit) => w s.2)]
    exact Fintype.sum_equiv (selfEquivSigmaOrbits' N X).symm _ _ (fun _ => rfl)
  have hhead := head_le_sum_of_soluble_subgroup N M (fun o => (∑ y : o.orbit, w y) / W) (by
    intro o d hd
    induction o using Quotient.inductionOn' with
    | h x =>
      have hx := h x d (by
        rw [← Nat.card_coe_set_eq]
        exact hd)
      exact (Nat.le_div_iff_mul_le hW).mpr (by rw [mul_comm]; exact hx))
  calc
    _ ≤ W * ∑ o : orbitRel.Quotient N X, (∑ y : o.orbit, w y) / W := Nat.mul_le_mul_left W hhead
    _ = ∑ o : orbitRel.Quotient N X, W * ((∑ y : o.orbit, w y) / W) := Finset.mul_sum _ _ _
    _ ≤ ∑ o : orbitRel.Quotient N X, ∑ y : o.orbit, w y :=
      Finset.sum_le_sum fun o _ => Nat.mul_div_le _ _
    _ = ∑ x, w x := hsum

/-- The normalizer of a Sylow subgroup is transitive on the fixed points of that subgroup. -/
theorem exists_normalizer_smul_eq {G X : Type} [Group G] [Finite G] [MulAction G X]
    [IsPretransitive G X] {p : ℕ} [Fact p.Prime] (C : Sylow p G) {x y : X}
    (hx : ∀ c ∈ C, c • x = x) (hy : ∀ c ∈ C, c • y = y) :
    ∃ g ∈ Subgroup.normalizer (C : Set G), g • x = y := by
  obtain ⟨g, hg⟩ := exists_smul_eq G x y
  have h1 : (C : Subgroup G) ≤ stabilizer G y := fun c hc => hy c hc
  have h2 : ((g • C : Sylow p G) : Subgroup G) ≤ stabilizer G y := by
    intro a ha
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at ha
    have hc := hx _ ha
    rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv] at hc
    rw [mem_stabilizer_iff, ← hg]
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact hc
  obtain ⟨s, hs⟩ := exists_smul_eq (stabilizer G y) ((g • C).subtype h2) (C.subtype h1)
  rw [Sylow.smul_subtype] at hs
  have hs' := Sylow.subtype_injective hs
  refine ⟨(s : G) * g, ?_, ?_⟩
  · exact Sylow.smul_eq_iff_mem_normalizer.mp (by rw [mul_smul]; exact hs')
  · rw [mul_smul, hg]
    exact s.2

/-- The soluble subgroup `H = C Q`: its orbits on the fixed points `F` of `C` are orbits of a Sylow
`q`-subgroup of the normalizer of `C`, and its other orbits have size divisible by `p`. -/
theorem exists_local_subgroup {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [IsPretransitive G X] {p : ℕ} [Fact p.Prime] (C : Sylow p G) (q : ℕ) [Fact q.Prime] :
    ∃ H : Subgroup G, Group.IsSolvable H ∧
      (∀ x ∈ fixedPoints C X, (∀ y ∈ orbit H x, y ∈ fixedPoints C X) ∧
        ∃ j : ℕ, (orbit H x).ncard = q ^ j ∧ (fixedPoints C X).ncard.factorization q ≤ j) ∧
      (∀ x ∉ fixedPoints C X, (∀ y ∈ orbit H x, y ∉ fixedPoints C X) ∧
        p ∣ (orbit H x).ncard) := by
  let Z : Subgroup G := Subgroup.normalizer (C : Set G)
  let C' : Subgroup Z := (C : Subgroup G).subgroupOf Z
  haveI hnormal : C'.Normal := Subgroup.normal_in_normalizer
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q Z))
  let π := QuotientGroup.mk' C'
  let H' : Subgroup Z := ((Q : Subgroup Z).map π).comap π
  let H : Subgroup G := H'.map Z.subtype
  have hmemF : ∀ x : X, x ∈ fixedPoints C X ↔ ∀ c ∈ C, c • x = x := fun x =>
    ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.1 c.2⟩
  have hZ : ∀ z ∈ Z, ∀ x ∈ fixedPoints C X, z • x ∈ fixedPoints C X := by
    intro z hz x hx
    rw [hmemF] at hx ⊢
    intro c hc
    have hc' : z⁻¹ * c * z ∈ C := (Subgroup.mem_normalizer_iff''.mp hz c).mp hc
    have := hx _ hc'
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact this
  have hHZ : H ≤ Z := by
    rintro _ ⟨h, _, rfl⟩
    exact h.2
  have hQH : ∀ u ∈ (Q : Subgroup Z), (u : G) ∈ H := fun u hu =>
    ⟨u, Subgroup.mem_comap.mpr (Subgroup.mem_map_of_mem π hu), rfl⟩
  have hCZ : (C : Subgroup G) ≤ Z := Subgroup.le_normalizer
  have hCH : (C : Subgroup G) ≤ H := by
    intro c hc
    refine ⟨⟨c, hCZ hc⟩, Subgroup.mem_comap.mpr ?_, rfl⟩
    have : π ⟨c, hCZ hc⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hc)
    rw [this]
    exact one_mem _
  have hdec : ∀ h ∈ H, ∃ u ∈ (Q : Subgroup Z), ∃ c ∈ C, h = (u : G) * c := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨u, hu, huh⟩ := Subgroup.mem_comap.mp hh
    refine ⟨u, hu, ((u⁻¹ * h : Z) : G), ?_, ?_⟩
    · exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp huh)
    · simp
  have hsolH' : Group.IsSolvable H' := by
    haveI : Group.IsNilpotent ((Q : Subgroup Z).map π) := (Q.isPGroup'.map π).isNilpotent
    haveI : IsPGroup p C' := C.isPGroup'.comap_subtype
    haveI : Group.IsNilpotent C' := (C.isPGroup'.comap_subtype (K := Z)).isNilpotent
    have hle : C' ≤ H' := by
      intro c hc
      refine Subgroup.mem_comap.mpr ?_
      rw [show π c = 1 from (QuotientGroup.eq_one_iff _).mpr hc]
      exact one_mem _
    refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle)
      ((π.comp H'.subtype).codRestrict ((Q : Subgroup Z).map π) (fun h => h.2)) ?_
    intro h hh
    have h1 : π h.1 = 1 := congrArg Subtype.val hh
    exact ⟨⟨h.1, (QuotientGroup.eq_one_iff _).mp h1⟩, rfl⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · exact Group.isSolvable_of_surjective
      (f := (H'.equivMapOfInjective Z.subtype Z.subtype_injective).toMonoidHom)
      (H'.equivMapOfInjective Z.subtype Z.subtype_injective).surjective
  · intro x hx
    refine ⟨?_, ?_⟩
    · rintro _ ⟨h, rfl⟩
      exact hZ h.1 (hHZ h.2) x hx
    · let x' : orbit Z x := ⟨x, mem_orbit_self x⟩
      have hF : orbit Z x = fixedPoints C X := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact hZ z.1 z.2 x hx
        · intro hy
          obtain ⟨g, hg, hgy⟩ := exists_normalizer_smul_eq C ((hmemF x).mp hx) ((hmemF y).mp hy)
          exact ⟨⟨g, hg⟩, hgy⟩
      obtain ⟨j, hj, hv⟩ := traceySylow_orbit_card q Q x'
      rw [Nat.card_coe_set_eq, hF] at hv
      refine ⟨j, ?_, hv⟩
      rw [← hj, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext y
      constructor
      · rintro ⟨h, rfl⟩
        obtain ⟨u, hu, c, hc, hh⟩ := hdec h.1 h.2
        refine ⟨(⟨u, hu⟩ : Q) • x', ⟨_, rfl⟩, ?_⟩
        change (u : G) • x = h.1 • x
        rw [hh, mul_smul, (hmemF x).mp hx c hc]
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨⟨_, hQH u.1 u.2⟩, rfl⟩
  · intro x hx
    have hout : ∀ y ∈ orbit H x, y ∉ fixedPoints C X := by
      rintro _ ⟨h, rfl⟩ hy
      apply hx
      have := hZ h.1⁻¹ (inv_mem (hHZ h.2)) _ hy
      change h.1⁻¹ • h.1 • x ∈ _ at this
      rwa [inv_smul_smul] at this
    refine ⟨hout, ?_⟩
    by_contra hdvd
    letI : MulAction C (orbit H x) :=
      MulAction.compHom (orbit H x) (Subgroup.inclusion hCH)
    obtain ⟨y, hy⟩ := C.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (orbit H x)
      (by rwa [Nat.card_coe_set_eq])
    exact hout y.1 y.2 (fun c => congrArg Subtype.val (hy c))

/-- A middle binomial coefficient is at most half the power of two. -/
theorem two_mul_middle_le_two_pow (j : ℕ) (hj : 1 ≤ j) : 2 * j.choose (j / 2) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    have := binary_middle_succ_le_twice j
    rw [pow_succ]
    omega

/-- The head bound from a Sylow `p`-subgroup `C`, `p ≥ 5`, with `f` fixed points: the head is at most
`f / c + (|X| - f) / 5` for suitable divisors `c` of `f`. -/
theorem head_local_bound {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [IsPretransitive G X] {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (C : Sylow p G)
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X))
    (q c : ℕ) (hq : q.Prime)
    (hc : (q ≠ 2 ∧ (∃ k, c = q ^ k) ∧ c ∣ (fixedPoints C X).ncard) ∨
      (q = 2 ∧ c = 2 ∧ 2 ∣ (fixedPoints C X).ncard)) :
    5 * c * Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
      (Representation.trivial (ZMod 2) G (ZMod 2))) + c * (fixedPoints C X).ncard ≤
        5 * (fixedPoints C X).ncard + c * Nat.card X := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hc0 : 0 < c := by
    rcases hc with ⟨_, ⟨k, rfl⟩, _⟩ | ⟨_, rfl, _⟩
    · exact pow_pos hq.pos k
    · decide
  obtain ⟨H, hsol, hin, hout⟩ := exists_local_subgroup (X := X) C q
  haveI := hsol
  have hw := head_weighted_of_soluble_subgroup H M (5 * c) (by omega)
    (fun x => if x ∈ fixedPoints C X then 5 else c) (by
      intro x d hd
      have hpos : 0 < (orbit H x).ncard := (Set.ncard_pos).mpr ⟨x, mem_orbit_self x⟩
      by_cases hx : x ∈ fixedPoints C X
      · obtain ⟨hall, j, hj, hv⟩ := hin x hx
        have hsum : ∑ y : orbit H x, (if (y : X) ∈ fixedPoints C X then 5 else c) =
            (orbit H x).ncard * 5 := by
          rw [Finset.sum_congr rfl (fun y _ => if_pos (hall y.1 y.2)), Finset.sum_const,
            Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, smul_eq_mul]
        rw [hsum]
        have hf : (fixedPoints C X).ncard ≠ 0 := ((Set.ncard_pos).mpr ⟨x, hx⟩).ne'
        have hcd : c * d ≤ (orbit H x).ncard := by
          rw [hj] at hd ⊢
          rcases hc with ⟨hq2, ⟨k, rfl⟩, hdvd⟩ | ⟨rfl, rfl, hdvd⟩
          · have hk : k ≤ j := ((hq.pow_dvd_iff_le_factorization hf).mp hdvd).trans hv
            have hd1 : d ≤ 1 := by
              have h2 : ¬ 2 ∣ q ^ j := fun h =>
                hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
                  (Nat.prime_two.dvd_of_dvd_pow h)).symm
              have := hd.1
              rwa [Nat.factorization_eq_zero_of_not_dvd h2, pow_zero] at this
            calc
              q ^ k * d ≤ q ^ k * 1 := Nat.mul_le_mul_left _ hd1
              _ ≤ q ^ j := by rw [mul_one]; exact Nat.pow_le_pow_right hq.pos hk
          · have h1 : 1 ≤ j := by
              have : 1 ≤ (fixedPoints C X).ncard.factorization 2 :=
                (Nat.prime_two.pow_dvd_iff_le_factorization hf).mp (by simpa using hdvd)
              exact this.trans hv
            exact (Nat.mul_le_mul_left 2 (traceySolubleFormula_two_pow hd)).trans
              (two_mul_middle_le_two_pow j h1)
        calc
          5 * c * d = c * d * 5 := by ring
          _ ≤ _ := Nat.mul_le_mul_right 5 hcd
      · obtain ⟨hall, hdvd⟩ := hout x hx
        have hsum : ∑ y : orbit H x, (if (y : X) ∈ fixedPoints C X then 5 else c) =
            (orbit H x).ncard * c := by
          rw [Finset.sum_congr rfl (fun y _ => if_neg (hall y.1 y.2)), Finset.sum_const,
            Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, smul_eq_mul]
        rw [hsum]
        have hcop : Nat.Coprime p (ordProj[2] (orbit H x).ncard) := by
          apply Nat.Coprime.pow_right
          exact (Nat.coprime_primes Fact.out Nat.prime_two).mpr (by omega)
        have hle : p * ordProj[2] (orbit H x).ncard ≤ (orbit H x).ncard :=
          Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd hdvd (Nat.ordProj_dvd _ _))
        have h5 : 5 * d ≤ (orbit H x).ncard :=
          (Nat.mul_le_mul hp hd.1).trans hle
        calc
          5 * c * d = 5 * d * c := by ring
          _ ≤ _ := Nat.mul_le_mul_right c h5)
  have htotal : (∑ x : X, if x ∈ fixedPoints C X then 5 else c) + c * (fixedPoints C X).ncard =
      5 * (fixedPoints C X).ncard + c * Nat.card X := by
    have hF : (fixedPoints C X).ncard =
        (Finset.univ.filter (fun x : X => x ∈ fixedPoints C X)).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext x
      simp
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (fun x : X => x ∈ fixedPoints C X)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hF] at hadd
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, ← hF, smul_eq_mul, smul_eq_mul, ← hadd]
    ring
  omega

/-- The choice of `q` and `c` in degree 24. -/
theorem local_arithmetic_24 (f : ℕ) (hf : f < 24) (hne : f ≠ 16) :
    ∃ q c : ℕ, q.Prime ∧ ((q ≠ 2 ∧ (∃ k, c = q ^ k) ∧ c ∣ f) ∨ (q = 2 ∧ c = 2 ∧ 2 ∣ f)) ∧
      ∀ d, 5 * c * d + c * f ≤ 5 * f + c * 24 → 16 * d ≤ 5 * 24 := by
  interval_cases f
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨5, 5, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨7, 7, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 9, by norm_num, Or.inl ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨11, 11, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨13, 13, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨7, 7, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact absurd rfl hne
  · exact ⟨17, 17, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 9, by norm_num, Or.inl ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨19, 19, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨5, 5, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨11, 11, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨23, 23, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩

/-- The choice of `q` and `c` in degree 48. -/
theorem local_arithmetic_48 (f : ℕ) (hf : f < 48) (hne : f ≠ 32) :
    ∃ q c : ℕ, q.Prime ∧ ((q ≠ 2 ∧ (∃ k, c = q ^ k) ∧ c ∣ f) ∨ (q = 2 ∧ c = 2 ∧ 2 ∣ f)) ∧
      ∀ d, 5 * c * d + c * f ≤ 5 * f + c * 48 → 16 * d ≤ 5 * 48 := by
  interval_cases f
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 1, by norm_num, Or.inl ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 9, by norm_num, Or.inl ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨11, 11, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨13, 13, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨17, 17, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨19, 19, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨2, 2, by norm_num, Or.inr ⟨rfl, rfl, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨11, 11, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨23, 23, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨5, 25, by norm_num, Or.inl ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨13, 13, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 27, by norm_num, Or.inl ⟨by norm_num, ⟨3, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨7, 7, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨29, 29, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨31, 31, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact absurd rfl hne
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨17, 17, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨5, 5, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 9, by norm_num, Or.inl ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨37, 37, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨19, 19, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨5, 5, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨41, 41, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 3, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨43, 43, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨11, 11, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨3, 9, by norm_num, Or.inl ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨23, 23, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩
  · exact ⟨47, 47, by norm_num, Or.inl ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num⟩, fun d hd => by omega⟩

/-- A prime `p ≥ 5` does not divide a power of two. -/
theorem not_dvd_two_pow_of_five_le {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ 2 ^ k := fun h => by
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
  omega

/-- The head bound in the degrees 24 and 48. -/
theorem traceyBinaryExceptionalSmall : TraceyBinaryExceptionalSmallInput := by
  intro G _ _ X _ _ _ _ M hX
  by_cases hprime : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G
  · obtain ⟨p, hpp, hp5, hpG⟩ := hprime
    haveI : Fact p.Prime := ⟨hpp⟩
    obtain ⟨C⟩ := (inferInstance : Nonempty (Sylow p G))
    have hmod : Nat.card X ≡ (fixedPoints C X).ncard [MOD p] := by
      have := C.isPGroup'.card_modEq_card_fixedPoints X
      rwa [Nat.card_coe_set_eq] at this
    have hlt : (fixedPoints C X).ncard < Nat.card X := by
      refine lt_of_le_of_ne (Set.ncard_le_card _) ?_
      intro heq
      have huniv : fixedPoints C X = Set.univ := (Set.eq_univ_iff_ncard _).mpr heq
      apply C.ne_bot_of_dvd_card hpG
      rw [Subgroup.eq_bot_iff_forall]
      intro c hc
      apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
      intro x
      have hx : x ∈ fixedPoints C X := huniv ▸ Set.mem_univ x
      rw [one_smul]
      exact hx ⟨c, hc⟩
    have hdvd : p ∣ Nat.card X - (fixedPoints C X).ncard :=
      (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
    rcases hX with hX | hX
    · rw [hX] at hlt hdvd
      obtain ⟨q, c, hq, hc, hd⟩ := local_arithmetic_24 _ hlt (by
        intro h
        rw [h] at hdvd
        exact not_dvd_two_pow_of_five_le (k := 3) hpp hp5 hdvd)
      have := head_local_bound hp5 C M q c hq hc
      rw [hX] at this ⊢
      exact hd _ this
    · rw [hX] at hlt hdvd
      obtain ⟨q, c, hq, hc, hd⟩ := local_arithmetic_48 _ hlt (by
        intro h
        rw [h] at hdvd
        exact not_dvd_two_pow_of_five_le (k := 4) hpp hp5 hdvd)
      have := head_local_bound hp5 C M q c hq hc
      rw [hX] at this ⊢
      exact hd _ this
  · have hcard : Nat.card G = 2 ^ (Nat.card G).factorization 2 * 3 ^ (Nat.card G).factorization 3 := by
      have hsupp : (Nat.card G).factorization.support ⊆ {2, 3} := by
        intro r hr
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hr
        have hr5 : r < 5 := by
          by_contra h
          exact hprime ⟨r, hr.1, by omega, hr.2.1⟩
        have := hr.1.two_le
        interval_cases r
        · simp
        · simp
        · exact absurd hr.1 (by norm_num)
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := G)).ne']
      rw [Finsupp.prod_of_support_subset _ hsupp _ (by simp), Finset.prod_pair (by decide)]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : Group.IsSolvable G := burnside_solvable hcard
    haveI : IsPretransitive (⊤ : Subgroup G) X := ⟨fun x y => by
      obtain ⟨g, hg⟩ := exists_smul_eq G x y
      exact ⟨⟨g, Subgroup.mem_top g⟩, hg⟩⟩
    rcases hX with hX | hX
    · exact head_five_sixteenths_of_soluble_transitive (⊤ : Subgroup G) M 3 le_rfl (by rw [hX]; rfl)
    · exact head_five_sixteenths_of_soluble_transitive (⊤ : Subgroup G) M 4 (by decide) (by rw [hX]; rfl)

/-- The consequence of Tracey's Corollary 3.12 that is used, proved without it. -/
theorem traceyBinaryExceptionalThree_proved : TraceyBinaryExceptionalThreeInput :=
  traceyBinaryExceptionalThree_of_small traceyBinaryExceptionalSmall

end SymmetricSubgroupAsymptotics
