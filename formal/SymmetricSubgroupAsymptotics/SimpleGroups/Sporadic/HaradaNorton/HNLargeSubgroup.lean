module

public import CFSG.Sporadic.HN.Local.Labels
public import Certificates.Kernel.HNLocal.Fix
public import Certificates.Certificate3166
public import CFSG.Sporadic.HN.Commutant
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic

/-! A proper subgroup of HN of order at least |A12| = 239,500,800, without AxiomMath's orbit and
involution-census certificates (`Certificates.Kernel.HNLocal.Checks.Tree*`, `Cen*`, which exceed
the 16 GiB ceiling).

`Hx = ⟨wG 2, wG 3⟩` acts on the 462 vectors `hnW k` through the labelled 5-subsets of 12 points,
with image A12 (`card_Hx_ge`). The declarations from `inv_mapsTo_of_finite` to `card_Hx_ge` are
copied verbatim from `CFSG.Sporadic.HN.Local.Stabilizer`, with the components of
`alt_certificate` (`Certificate6097`, which imports the orbit and census certificates) replaced
by the lemmas they come from in `Certificates.Kernel.HNLocal.Fix` (`x2_W`, `x3_W`,
`hnW_injective`); `hnEquiv` is copied from `CFSG.Sporadic.HN.Local.Main`. `Hx` is proper because a
simple group has no homomorphism to `Perm (Fin 462)` with image of order 12!/2 < |HN|
(`ne_top_of_range`). -/

set_option maxRecDepth 100000

public section

namespace SymmetricSubgroupAsymptotics.HNLargeSubgroup

open CFSG.Sporadic.F5 Equiv CFSG.Sporadic.HN.LocalK CFSG.Sporadic.HN.Local CFSG.Blueprint

/-- Copied from `CFSG.Sporadic.HN.Local.Main`. -/
noncomputable def hnEquiv : NativeSporadic.HN ≃* J dHN :=
  seedEquiv' (by decide) Certificates.certificate3166.1 Certificates.certificate3166.2.1

theorem card_Jd : Nat.card (J dHN) = 273030912000000 :=
  Certificates.certificate3166.2.2.2.2.1

theorem inv_mapsTo_of_finite {G X : Type*} [Group G] [MulAction G X] {S : Set X} (hS : S.Finite)
    {g : G} (h : ∀ x ∈ S, g • x ∈ S) : ∀ x ∈ S, g⁻¹ • x ∈ S := by
  have hm : Set.MapsTo (fun x => g • x) S S := fun x hx => h x hx
  have hinj : Set.InjOn (fun x => g • x) S := fun x _ y _ e => smul_left_cancel g e
  have hb := (hS.injOn_iff_bijOn_of_mapsTo hm).1 hinj
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hb.2.2 hx
  simpa using hy

noncomputable abbrev Hx : Subgroup (J dHN) := Subgroup.closure {wG 2, wG 3}

noncomputable abbrev wSet : Set (Vec dHN) := Set.range hnW

theorem wSet_finite : wSet.Finite := Set.finite_range _

theorem Hx_mapsTo : ∀ h ∈ Hx, ∀ v ∈ wSet, h • v ∈ wSet := by
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    rintro _ ⟨k, rfl⟩
    rcases hg with rfl | rfl
    · exact ⟨pi2 k, (CertificateChecks.KernelHNLocal.x2_W k).symm⟩
    · exact ⟨pi3 k, (CertificateChecks.KernelHNLocal.x3_W k).symm⟩
  | one => intro v hv; simpa using hv
  | mul a b _ _ ha hb => intro v hv; rw [mul_smul]; exact ha _ (hb v hv)
  | inv a _ ha => exact inv_mapsTo_of_finite wSet_finite ha

@[expose] noncomputable def wSub : SubMulAction Hx (Vec dHN) where
  carrier := wSet
  smul_mem' h v hv := Hx_mapsTo h.1 h.2 v hv

@[expose] noncomputable def wEquiv : Fin 462 ≃ wSub :=
  Equiv.ofBijective (fun k => ⟨hnW k, k, rfl⟩)
    ⟨fun j k e => CertificateChecks.KernelHNLocal.hnW_injective (congrArg Subtype.val e), fun ⟨_, k, rfl⟩ => ⟨k, rfl⟩⟩

@[expose] noncomputable def phiW : Hx →* Perm (Fin 462) :=
  wEquiv.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Hx wSub)

set_option synthInstance.maxHeartbeats 200000 in
theorem hnW_phiW (h : Hx) (k : Fin 462) :
    hnW (phiW h k) = (h : J dHN) • hnW k := by
  have e : wEquiv (phiW h k) = h • wEquiv k := by
    change wEquiv (wEquiv.symm (h • wEquiv k)) = _
    rw [Equiv.apply_symm_apply]
  exact congrArg Subtype.val e

theorem phiW_eq {h : Hx} {σ : Fin 462 → Fin 462}
    (hσ : ∀ k, (h : J dHN) • hnW k = hnW (σ k)) (k : Fin 462) : phiW h k = σ k :=
  CertificateChecks.KernelHNLocal.hnW_injective (by rw [hnW_phiW, hσ])

@[expose] noncomputable def xH : Hx := ⟨wG 2, Subgroup.subset_closure (Set.mem_insert _ _)⟩

@[expose] noncomputable def yH : Hx := ⟨wG 3, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

theorem closure_xyH : Subgroup.closure ({xH, yH} : Set Hx) = ⊤ := by
  have : ({xH, yH} : Set Hx) = Subtype.val ⁻¹' ({wG 2, wG 3} : Set (J dHN)) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  rw [this]
  exact Subgroup.closure_closure_coe_preimage

theorem labP_xH (k : Fin 462) :
    labP (phiW xH k) = pOne • labP k := by
  have e : phiW xH k = pi2 k := phiW_eq (h := xH) (σ := pi2) (fun k => CertificateChecks.KernelHNLocal.x2_W k) k
  rw [e]
  exact labP_pi2 k

theorem labP_yH (k : Fin 462) :
    labP (phiW yH k) = pTwo • labP k := by
  have e : phiW yH k = pi3 k :=
    phiW_eq (h := yH) (σ := pi3) (fun k => CertificateChecks.KernelHNLocal.x3_W k) k
  rw [e]
  exact labP_pi3 k

noncomputable abbrev labHom {K : Type*} [Group K] (φ : K →* Perm (Fin 462)) : K →* Perm Part :=
  (Equiv.ofBijective labP labP_bijective).permCongrHom.toMonoidHom.comp φ

noncomputable abbrev nuA : alternatingGroup (Fin 12) →* Perm Part :=
  natHom.comp (alternatingGroup (Fin 12)).subtype

theorem labHom_apply {K : Type*} [Group K] (φ : K →* Perm (Fin 462)) (h : K) (k : Fin 462) :
    labHom φ h (labP k) = labP (φ h k) := by
  change (Equiv.ofBijective labP labP_bijective) (φ h ((Equiv.ofBijective labP labP_bijective).symm
    (labP k))) = _
  have : (Equiv.ofBijective labP labP_bijective).symm (labP k) = k :=
    (Equiv.ofBijective labP labP_bijective).symm_apply_eq.2 rfl
  rw [this]
  rfl

theorem closure_alt_gens :
    Subgroup.closure ({⟨pOne, pOne_even⟩, ⟨pTwo, pTwo_even⟩} : Set (alternatingGroup (Fin 12))) = ⊤ := by
  have : ({⟨pOne, pOne_even⟩, ⟨pTwo, pTwo_even⟩} : Set (alternatingGroup (Fin 12))) =
      Subtype.val ⁻¹' ({pOne, pTwo} : Set (Perm (Fin 12))) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  rw [this]
  have h := Subgroup.closure_closure_coe_preimage (k := ({pOne, pTwo} : Set (Perm (Fin 12))))
  have hK : Subgroup.closure ({pOne, pTwo} : Set (Perm (Fin 12))) = alternatingGroup (Fin 12) :=
    closure_pOne_pTwo
  rw [hK] at h
  exact h

theorem labHom_range {K : Type*} [Group K] (φ : K →* Perm (Fin 462)) (x y : K)
    (hxy : Subgroup.closure ({x, y} : Set K) = ⊤)
    (hx : ∀ k, labP (φ x k) = pOne • labP k) (hy : ∀ k, labP (φ y k) = pTwo • labP k) :
    (labHom φ).range = nuA.range := by
  have hΦx : labHom φ x = nuA ⟨pOne, pOne_even⟩ := by
    ext S
    obtain ⟨k, rfl⟩ := labP_bijective.2 S
    rw [labHom_apply, hx]; rfl
  have hΦy : labHom φ y = nuA ⟨pTwo, pTwo_even⟩ := by
    ext S
    obtain ⟨k, rfl⟩ := labP_bijective.2 S
    rw [labHom_apply, hy]; rfl
  rw [MonoidHom.range_eq_map, ← hxy, MonoidHom.map_closure, MonoidHom.range_eq_map,
    ← closure_alt_gens, MonoidHom.map_closure, Set.image_pair, Set.image_pair, hΦx, hΦy]

theorem card_nuA_range : Nat.card nuA.range = Nat.factorial 12 / 2 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective natHom_alt_injective).toEquiv,
    Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]

theorem card_range_phi {K : Type*} [Group K] (φ : K →* Perm (Fin 462)) (x y : K)
    (hxy : Subgroup.closure ({x, y} : Set K) = ⊤)
    (hx : ∀ k, labP (φ x k) = pOne • labP k) (hy : ∀ k, labP (φ y k) = pTwo • labP k) :
    Nat.card φ.range = Nat.factorial 12 / 2 := by
  rw [← card_nuA_range, ← labHom_range φ x y hxy hx hy]
  have hinj : Function.Injective
      (Equiv.ofBijective labP labP_bijective).permCongrHom.toMonoidHom :=
    (Equiv.ofBijective labP labP_bijective).permCongrHom.injective
  rw [MonoidHom.range_comp, Subgroup.card_map_of_injective hinj]

theorem card_Hx_ge : Nat.factorial 12 / 2 ≤ Nat.card Hx := by
  rw [← card_range_phi phiW xH yH closure_xyH labP_xH labP_yH]
  exact Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)

/-- A subgroup `H` of a simple group `J` is proper if some homomorphism from `H` to a permutation
group has image of order `n`, where `n ≠ 1` and `n ≠ |J|`. (Stated for variable carriers: the same
argument written directly on `J dHN` times out at `whnf`.) -/
theorem ne_top_of_range {J : Type*} [Group J] [IsSimpleGroup J] (H : Subgroup J) {X : Type*}
    (φ : H →* Perm X) {n : ℕ} (hφ : Nat.card φ.range = n) (h1 : n ≠ 1)
    (hJ : Nat.card J ≠ n) : H ≠ ⊤ := by
  intro htop
  have hsurj : Function.Surjective H.subtype := by
    intro y
    have hy : y ∈ H := by rw [htop]; exact Subgroup.mem_top y
    exact ⟨⟨y, hy⟩, rfl⟩
  let g : H ≃* J := MulEquiv.ofBijective H.subtype ⟨Subtype.val_injective, hsurj⟩
  let ψ : J →* Perm X := φ.comp g.symm.toMonoidHom
  have hrange : ψ.range = φ.range := by
    ext σ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨g.symm x, rfl⟩
    · rintro ⟨h, rfl⟩
      refine ⟨g h, ?_⟩
      simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker with hk | hk
  · have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).1 hk
    apply hJ
    rw [← hφ, ← hrange]
    exact Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  · have hbot : ψ.range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ ψ.ker := by rw [hk]; exact Subgroup.mem_top x
      exact Subgroup.mem_bot.2 ((MonoidHom.mem_ker).1 hx)
    apply h1
    rw [← hφ, ← hrange, hbot, Subgroup.card_bot]

/-- A proper subgroup `H` of `J` with `|J| < |H|^2` gives one of every group isomorphic to `J`. -/
theorem large_of_equiv {G J : Type*} [Group G] [Group J] (f : G ≃* J) (H : Subgroup J)
    (hH : H ≠ ⊤) (hlarge : Nat.card J < Nat.card H ^ 2) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ Nat.card G < Nat.card K ^ 2 := by
  refine ⟨H.map f.symm.toMonoidHom, ?_, ?_⟩
  · intro h
    apply hH
    rw [eq_top_iff]
    intro y _
    have hy : f.symm y ∈ H.map f.symm.toMonoidHom := by rw [h]; exact Subgroup.mem_top _
    rw [Subgroup.mem_map] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hxy' : x = y := f.symm.injective hxy
    exact hxy' ▸ hx
  · rw [Subgroup.card_map_of_injective (show Function.Injective f.symm.toMonoidHom from
      f.symm.injective), Nat.card_congr f.toEquiv]
    exact hlarge

theorem card_Hx_ge' : 239500800 ≤ Nat.card Hx := by
  have h := card_Hx_ge
  rwa [show Nat.factorial 12 / 2 = 239500800 by decide] at h

theorem card_range_phiW : Nat.card phiW.range = 239500800 := by
  rw [card_range_phi phiW xH yH closure_xyH labP_xH labP_yH]
  decide

/-- The two lemmas above for a simple group `G` isomorphic to `J`. -/
theorem large_of_equiv_simple {G J : Type*} [Group G] [IsSimpleGroup G] [Group J] (f : G ≃* J)
    (H : Subgroup J) {X : Type*} (φ : H →* Perm X) {n : ℕ} (hφ : Nat.card φ.range = n)
    (h1 : n ≠ 1) (hJ : Nat.card J ≠ n) (hlarge : Nat.card J < Nat.card H ^ 2) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ Nat.card G < Nat.card K ^ 2 := by
  haveI : IsSimpleGroup J := f.symm.isSimpleGroup
  exact large_of_equiv f H (ne_top_of_range H φ hφ h1 hJ) hlarge

theorem card_Jd_lt : Nat.card (J dHN) < Nat.card Hx ^ 2 := by
  rw [card_Jd]
  calc 273030912000000 < 239500800 ^ 2 := by norm_num
    _ ≤ Nat.card Hx ^ 2 := Nat.pow_le_pow_left card_Hx_ge' 2

/-- The group instance of `J dHN` is given explicitly, as in `CFSG.Sporadic.HN.Local.Main`
(`isConj_hnEquiv_iff`); left to unification it times out at `whnf`. -/
theorem large_subgroup_of_equiv {G : Type*} [Group G] [IsSimpleGroup G]
    (e : G ≃* NativeSporadic.HN) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ Nat.card G < Nat.card K ^ 2 :=
  @large_of_equiv_simple G (J dHN) _ _ (Subgroup.toGroup _) (e.trans hnEquiv) Hx (Fin 462) phiW
    239500800 card_range_phiW (by decide) (by rw [card_Jd]; decide) card_Jd_lt

end SymmetricSubgroupAsymptotics.HNLargeSubgroup
