module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import SymmetricSubgroupAsymptotics.Counting.CriticalModelOrders
public import SymmetricSubgroupAsymptotics.Counting.IsotropicSubspaces

@[expose] public section

/-!
# Preimages of binary subspaces under a central quotient map

For a prime `p`, `d_p(G)` is the rank of the largest elementary abelian `p`-group that is a quotient
of `G`. Here only `p = 2` occurs (`binaryQuotientRank`).

Let `π` map a group `D` onto `F_2^r`, with a central kernel `K ≠ 1`, and let every element of `D`
satisfy `g^4 = 1`. Let `H` be the preimage of a subspace `U` of `F_2^r`. Suppose that `K` lies in
the derived subgroup of `H`, and that every element of `H` that commutes with `H` lies in `K`. Then
`H` is a 2-group of exponent 4 and nilpotency class 2, and its derived subgroup, its Frattini
subgroup and its center are all `K`. Moreover `d_2(H) = dim U`, so that `|H| = 2^{d_2(H)} |Z(H)|`
(`canonicalLift_isCentralFrattiniTwoGroup`). All these properties are invariant under isomorphism
(`IsCentralFrattiniTwoGroup.of_mulEquiv`).
-/

set_option autoImplicit false

noncomputable section

open Module
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics

/-- `d_2(G)`, the rank of the largest elementary abelian 2-group that is a quotient of `G`. -/
def binaryQuotientRank (G : Type*) [Group G] : ℕ :=
  sSup {d : ℕ | ∃ f : G →* Multiplicative (Fin d → ZMod 2), Function.Surjective f}

/-- `G` is a 2-group of exponent 4 and nilpotency class 2, its derived subgroup, its Frattini
subgroup and its center are equal, and `|G| = 2^{d_2(G)} |Z(G)|`. -/
def IsCentralFrattiniTwoGroup (G : Type*) [Group G] : Prop :=
  IsPGroup 2 G ∧ Monoid.exponent G = 4 ∧
    (∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G = 2) ∧
    commutator G = frattini G ∧ frattini G = Subgroup.center G ∧
    Nat.card G = 2 ^ binaryQuotientRank G * Nat.card (Subgroup.center G)

/-! ### Invariance under isomorphism -/

theorem binaryQuotientRank_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    binaryQuotientRank G = binaryQuotientRank H := by
  unfold binaryQuotientRank
  congr 1
  ext d
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

theorem map_commutator_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).map e.toMonoidHom = commutator H := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ e.surjective]

theorem map_frattini_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (frattini G).map e.toMonoidHom = frattini H := by
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective e.surjective)
  · have h := frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective
    rwa [Subgroup.comap_equiv_eq_map_symm', MulEquiv.symm_symm] at h

theorem map_center_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H :=
  Subgroup.map_center_eq e

theorem IsCentralFrattiniTwoGroup.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : IsCentralFrattiniTwoGroup G) : IsCentralFrattiniTwoGroup H := by
  obtain ⟨hp, hexp, ⟨hnil, hcls⟩, hcf, hfz, hcard⟩ := h
  refine ⟨hp.of_equiv e, (Monoid.exponent_eq_of_mulEquiv e).symm.trans hexp, ?_, ?_, ?_, ?_⟩
  · haveI : Group.IsNilpotent H := Group.nilpotent_of_mulEquiv e
    refine ⟨this, le_antisymm ?_ ?_⟩
    · rw [← hcls]
      exact Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective
    · rw [← hcls]
      exact Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective
  · rw [← map_commutator_of_mulEquiv e, hcf, map_frattini_of_mulEquiv]
  · rw [← map_frattini_of_mulEquiv e, hfz, map_center_of_mulEquiv]
  · rw [← binaryQuotientRank_congr e, ← Nat.card_congr e.toEquiv, hcard,
      ← map_center_of_mulEquiv e, Subgroup.card_map_of_injective e.injective]

theorem isCentralFrattiniTwoGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsCentralFrattiniTwoGroup G ↔ IsCentralFrattiniTwoGroup H :=
  ⟨IsCentralFrattiniTwoGroup.of_mulEquiv e, IsCentralFrattiniTwoGroup.of_mulEquiv e.symm⟩

/-! ### Commutators with central elements -/

theorem commutatorElement_mul_central_left {G : Type*} [Group G] {k : G}
    (hk : k ∈ Subgroup.center G) (a c : G) : ⁅a * k, c⁆ = ⁅a, c⁆ := by
  have h := Subgroup.mem_center_iff.mp hk c
  rw [commutatorElement_def, commutatorElement_def]
  calc a * k * c * (a * k)⁻¹ * c⁻¹ = a * (c * k) * k⁻¹ * a⁻¹ * c⁻¹ := by
        rw [h]
        group
    _ = a * c * a⁻¹ * c⁻¹ := by group

theorem commutatorElement_mul_central_right {G : Type*} [Group G] {k : G}
    (hk : k ∈ Subgroup.center G) (c b : G) : ⁅c, b * k⁆ = ⁅c, b⁆ := by
  rw [← commutatorElement_inv, commutatorElement_mul_central_left hk, commutatorElement_inv]

/-- The kernel of a homomorphism onto `F_2` is a maximal subgroup. -/
theorem isCoatom_ker_of_binary {G : Type*} [Group G] (ψ : G →* Multiplicative (ZMod 2)) {y : G}
    (hy : ψ y ≠ 1) : IsCoatom ψ.ker := by
  have hval : ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a = Multiplicative.ofAdd 1 := by
    intro a ha
    have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have := h2 a.toAdd (fun h ↦ ha (Multiplicative.toAdd.injective h))
    rw [← this]
    rfl
  refine ⟨fun h ↦ hy (MonoidHom.mem_ker.mp (by rw [h]; exact Subgroup.mem_top y)), ?_⟩
  intro N hN
  obtain ⟨z, hzN, hz⟩ := SetLike.exists_of_lt hN
  rw [MonoidHom.mem_ker] at hz
  rw [eq_top_iff]
  intro g _
  by_cases hg : ψ g = 1
  · exact hN.le hg
  · have hgz : g * z⁻¹ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hval _ hg, hval _ hz, mul_inv_cancel]
    simpa using N.mul_mem (hN.le hgz) hzN

/-! ### The preimage of a subspace -/

section CanonicalLift

variable {D : Type*} [Group D] {r : ℕ} (π : D →* Multiplicative (Fin r → ZMod 2))
  (U : Submodule (ZMod 2) (Fin r → ZMod 2))

/-- The map of the preimage `H` of `U` onto `U`. -/
def liftQuotient : canonicalLift π U →* Multiplicative U where
  toFun h := Multiplicative.ofAdd ⟨(π h.1).toAdd, h.2⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (π 1).toAdd = 0
    rw [map_one, toAdd_one]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (π (g.1 * h.1)).toAdd = (π g.1).toAdd + (π h.1).toAdd
    rw [map_mul, toAdd_mul]

theorem liftQuotient_surjective (hπ : Function.Surjective π) :
    Function.Surjective (liftQuotient π U) := by
  intro u
  obtain ⟨g, hg⟩ := hπ (Multiplicative.ofAdd (u.toAdd : Fin r → ZMod 2))
  have hgU : g ∈ canonicalLift π U := by
    change (π g).toAdd ∈ U
    rw [hg, toAdd_ofAdd]
    exact u.toAdd.2
  refine ⟨⟨g, hgU⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change (π g).toAdd = (u.toAdd : Fin r → ZMod 2)
  rw [hg, toAdd_ofAdd]

theorem liftQuotient_ker :
    (liftQuotient π U).ker = π.ker.subgroupOf (canonicalLift π U) := by
  ext h
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · intro hh
    have h1 := congrArg (fun x : Multiplicative U ↦ (x.toAdd : Fin r → ZMod 2)) hh
    change (π h.1).toAdd = 0 at h1
    exact Multiplicative.toAdd.injective h1
  · intro hh
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (π h.1).toAdd = 0
    rw [hh, toAdd_one]

theorem index_liftKernel (hπ : Function.Surjective π) :
    (π.ker.subgroupOf (canonicalLift π U)).index = 2 ^ finrank (ZMod 2) U := by
  rw [← liftQuotient_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (liftQuotient_surjective π U hπ), Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, natCard_binary_eq_two_pow]

theorem card_liftKernel :
    Nat.card (π.ker.subgroupOf (canonicalLift π U)) = Nat.card π.ker :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe (ker_le_canonicalLift π U)).toEquiv

theorem liftKernel_eq_center (hcen : π.ker ≤ Subgroup.center D)
    (hcenter : ∀ z ∈ canonicalLift π U, (∀ h ∈ canonicalLift π U, z * h = h * z) → π z = 1) :
    π.ker.subgroupOf (canonicalLift π U) = Subgroup.center (canonicalLift π U) := by
  ext k
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
  constructor
  · intro hk g
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hcen hk) g.1)
  · intro hk
    apply MonoidHom.mem_ker.mpr
    apply hcenter k.1 k.2
    intro h hh
    exact (congrArg Subtype.val (hk ⟨h, hh⟩)).symm

theorem commutator_lift_eq (hcomm : π.ker ≤ ⁅canonicalLift π U, canonicalLift π U⁆) :
    commutator (canonicalLift π U) = π.ker.subgroupOf (canonicalLift π U) := by
  apply le_antisymm
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    change π ⁅g.1, h.1⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  · intro k hk
    rw [Subgroup.mem_subgroupOf] at hk
    have h1 := hcomm hk
    rw [← Subgroup.map_subtype_commutator] at h1
    obtain ⟨k', hk', hkk⟩ := h1
    have : k' = k := Subtype.ext hkk
    rwa [this] at hk'

theorem liftKernel_ne_bot (hne : π.ker ≠ ⊥) :
    π.ker.subgroupOf (canonicalLift π U) ≠ ⊥ := by
  intro h
  apply hne
  rw [eq_bot_iff]
  intro k hk
  have hk' : (⟨k, ker_le_canonicalLift π U hk⟩ : canonicalLift π U) ∈
      π.ker.subgroupOf (canonicalLift π U) := hk
  rw [h, Subgroup.mem_bot] at hk'
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hk')

theorem frattini_lift_le (hπ : Function.Surjective π) :
    frattini (canonicalLift π U) ≤ π.ker.subgroupOf (canonicalLift π U) := by
  intro x hx
  by_contra hxK
  rw [← liftQuotient_ker, MonoidHom.mem_ker] at hxK
  have hv : (liftQuotient π U x).toAdd ≠ 0 := fun h ↦ hxK (Multiplicative.toAdd.injective h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod 2) U, φ (liftQuotient π U x).toAdd ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp h)
  let ψ : canonicalLift π U →* Multiplicative (ZMod 2) :=
    (AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp (liftQuotient π U)
  have hψ : ψ x ≠ 1 := fun h ↦ hφ (Multiplicative.ofAdd.injective h)
  have hM := frattini_le_coatom (isCoatom_ker_of_binary ψ hψ) hx
  exact hψ (MonoidHom.mem_ker.mp hM)

theorem liftKernel_le_frattini (hcen : π.ker ≤ Subgroup.center D)
    (hcomm : π.ker ≤ ⁅canonicalLift π U, canonicalLift π U⁆)
    (hcenter : ∀ z ∈ canonicalLift π U, (∀ h ∈ canonicalLift π U, z * h = h * z) → π z = 1) :
    π.ker.subgroupOf (canonicalLift π U) ≤ frattini (canonicalLift π U) := by
  have hKc := liftKernel_eq_center π U hcen hcenter
  have hKd := commutator_lift_eq π U hcomm
  unfold frattini Order.radical
  refine le_iInf₂ (fun M hM ↦ ?_)
  by_contra hKM
  have hsup : M ⊔ π.ker.subgroupOf (canonicalLift π U) = ⊤ := hM.2 _ (left_lt_sup.mpr hKM)
  rw [hKc] at hsup hKM
  apply hKM
  rw [← hKc, ← hKd, _root_.commutator_def, Subgroup.commutator_le]
  intro g _ h _
  have hg : g ∈ M ⊔ Subgroup.center (canonicalLift π U) := by
    rw [hsup]
    exact Subgroup.mem_top g
  have hh : h ∈ M ⊔ Subgroup.center (canonicalLift π U) := by
    rw [hsup]
    exact Subgroup.mem_top h
  obtain ⟨m₁, hm₁, k₁, hk₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  obtain ⟨m₂, hm₂, k₂, hk₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hh
  rw [commutatorElement_mul_central_left hk₁, commutatorElement_mul_central_right hk₂,
    commutatorElement_def]
  exact M.mul_mem (M.mul_mem (M.mul_mem hm₁ hm₂) (M.inv_mem hm₁)) (M.inv_mem hm₂)

theorem lift_pow_four (hfour : ∀ g : D, g ^ 4 = 1) (h : canonicalLift π U) : h ^ 4 = 1 :=
  Subtype.ext ((SubmonoidClass.coe_pow h 4).trans (hfour h.1))

theorem exponent_lift_eq_four (hfour : ∀ g : D, g ^ 4 = 1)
    (hcomm : π.ker ≤ ⁅canonicalLift π U, canonicalLift π U⁆) (hne : π.ker ≠ ⊥) :
    Monoid.exponent (canonicalLift π U) = 4 := by
  have hdvd : Monoid.exponent (canonicalLift π U) ∣ 4 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (lift_pow_four π U hfour)
  have hnot : ¬ Monoid.exponent (canonicalLift π U) ∣ 2 := by
    intro h2
    have hsq := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp h2
    have hinv : ∀ x : canonicalLift π U, x⁻¹ = x := fun x ↦
      inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hsq x)
    apply liftKernel_ne_bot π U hne
    rw [← commutator_lift_eq π U hcomm, eq_bot_iff, _root_.commutator_def,
      Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, ← hinv (g * h), mul_inv_rev,
      hinv, hinv]
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Monoid.exponent (canonicalLift π U) ∣ 2 ^ 2 from hdvd)
  interval_cases i
  · exact absurd (by rw [he]; norm_num) hnot
  · exact absurd (by rw [he]; norm_num) hnot
  · rw [he]
    norm_num

theorem binaryQuotientRank_lift (hπ : Function.Surjective π)
    (hcomm : π.ker ≤ ⁅canonicalLift π U, canonicalLift π U⁆) :
    binaryQuotientRank (canonicalLift π U) = finrank (ZMod 2) U := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · let e : U ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) U) → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by simp)
    refine ⟨(AddMonoidHom.toMultiplicative e.toLinearMap.toAddMonoidHom).comp (liftQuotient π U),
      fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := liftQuotient_surjective π U hπ (Multiplicative.ofAdd (e.symm y.toAdd))
    refine ⟨x, ?_⟩
    apply Multiplicative.toAdd.injective
    change e (liftQuotient π U x).toAdd = y.toAdd
    rw [hx, toAdd_ofAdd, e.apply_symm_apply]
  · rintro d ⟨f, hf⟩
    have hle : π.ker.subgroupOf (canonicalLift π U) ≤ f.ker := by
      rw [← commutator_lift_eq π U hcomm]
      exact Abelianization.commutator_subset_ker f
    have hdvd := Subgroup.index_dvd_of_le hle
    rw [index_liftKernel π U hπ, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ hf,
      Subgroup.card_top, card_multiplicative_binary] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hdvd

/-- The preimage of a subspace under a central quotient map onto `F_2^r`, with the derived and
center conditions. -/
theorem canonicalLift_isCentralFrattiniTwoGroup (hπ : Function.Surjective π)
    (hcen : π.ker ≤ Subgroup.center D) (hfour : ∀ g : D, g ^ 4 = 1)
    (hcomm : π.ker ≤ ⁅canonicalLift π U, canonicalLift π U⁆)
    (hcenter : ∀ z ∈ canonicalLift π U, (∀ h ∈ canonicalLift π U, z * h = h * z) → π z = 1)
    (hne : π.ker ≠ ⊥) :
    IsCentralFrattiniTwoGroup (canonicalLift π U) ∧
      binaryQuotientRank (canonicalLift π U) = finrank (ZMod 2) U ∧
      Nat.card (Subgroup.center (canonicalLift π U)) = Nat.card π.ker := by
  have hKc := liftKernel_eq_center π U hcen hcenter
  have hKd := commutator_lift_eq π U hcomm
  have hKf : frattini (canonicalLift π U) = π.ker.subgroupOf (canonicalLift π U) :=
    le_antisymm (frattini_lift_le π U hπ) (liftKernel_le_frattini π U hcen hcomm hcenter)
  have hrank := binaryQuotientRank_lift π U hπ hcomm
  have hlcs : Subgroup.lowerCentralSeries (⊤ : Subgroup (canonicalLift π U)) 2 = ⊥ := by
    show Subgroup.lowerCentralSeries ⊤ (1 + 1) = ⊥
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one, hKd, hKc,
      eq_bot_iff, Subgroup.commutator_le]
    intro z hz g _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hz g).symm
  haveI hnil : Group.IsNilpotent (canonicalLift π U) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, hlcs⟩
  have hcls : Group.nilpotencyClass (canonicalLift π U) = 2 := by
    apply le_antisymm (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hlcs)
    by_contra hlt
    rw [not_le] at hlt
    have h1 := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
      (Nat.lt_succ_iff.mp hlt)
    rw [Subgroup.top_lowerCentralSeries_one, hKd] at h1
    exact liftKernel_ne_bot π U hne h1
  have hcard : Nat.card (canonicalLift π U) =
      2 ^ finrank (ZMod 2) U * Nat.card (π.ker.subgroupOf (canonicalLift π U)) := by
    rw [← Subgroup.card_mul_index (π.ker.subgroupOf (canonicalLift π U)),
      index_liftKernel π U hπ, mul_comm]
  refine ⟨⟨fun g ↦ ⟨2, by rw [show 2 ^ 2 = 4 by norm_num]; exact lift_pow_four π U hfour g⟩,
    exponent_lift_eq_four π U hfour hcomm hne, ⟨hnil, hcls⟩, by rw [hKd, hKf],
    by rw [hKf, hKc], by rw [hrank, ← hKc, hcard]⟩, hrank, ?_⟩
  rw [← hKc, card_liftKernel]

end CanonicalLift

end SymmetricSubgroupAsymptotics
