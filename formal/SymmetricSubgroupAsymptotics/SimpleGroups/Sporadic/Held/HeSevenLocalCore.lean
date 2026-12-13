module
public import CFSG.Sporadic.He
public import Certificates.Certificate31064
public import Mathlib
public section
namespace SymmetricSubgroupAsymptotics.HeSevenLocalCore
open Subgroup
open scoped Pointwise

section
variable {G : Type*} [Group G] [Finite G]
private theorem he_exists_mem_map_conj_eq_of_card_eq {p : ℕ} [Fact p.Prime] {L P₁ P₂ : Subgroup G}
    (h₁L : P₁ ≤ L) (h₂L : P₂ ≤ L) (h₁ : IsPGroup p P₁) (h₂ : IsPGroup p P₂)
    (hidx : ¬ p ∣ (P₁.subgroupOf L).index) (hcard : Nat.card P₂ = Nat.card P₁) :
    ∃ l ∈ L, P₁.map (MulAut.conj l).toMonoidHom = P₂ := by
  have hc : ∀ {P : Subgroup G}, P ≤ L → Nat.card (P.subgroupOf L) = Nat.card P :=
    fun h => Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
  have hidx₂ : ¬ p ∣ (P₂.subgroupOf L).index := by
    have e1 := (P₁.subgroupOf L).index_mul_card
    have e2 := (P₂.subgroupOf L).index_mul_card
    rw [hc h₁L] at e1
    rw [hc h₂L, hcard] at e2
    rwa [Nat.eq_of_mul_eq_mul_right Nat.card_pos (e2.trans e1.symm)]
  let S₁ : Sylow p L := (h₁.of_equiv (Subgroup.subgroupOfEquivOfLe h₁L).symm).toSylow hidx
  let S₂ : Sylow p L := (h₂.of_equiv (Subgroup.subgroupOfEquivOfLe h₂L).symm).toSylow hidx₂
  obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L S₁ S₂
  refine ⟨l, l.2, ?_⟩
  have h : (P₁.subgroupOf L).map (MulAut.conj l).toMonoidHom = P₂.subgroupOf L := by
    have h := congrArg (fun T : Sylow p L => (T : Subgroup L)) hl
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
    exact h
  have hcomm : L.subtype.comp (MulAut.conj l).toMonoidHom =
      (MulAut.conj (l : G)).toMonoidHom.comp L.subtype := MonoidHom.ext fun _ => rfl
  have h' := congrArg (Subgroup.map L.subtype) h
  rw [Subgroup.map_map, hcomm, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le h₁L,
    Subgroup.map_subgroupOf_eq_of_le h₂L] at h'
  exact h'

end
theorem factorization_eq_of_pow_dvd {p n e : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h1 : p ^ e ∣ n)
    (h2 : ¬ p ^ (e + 1) ∣ n) : n.factorization p = e := by
  have h3 := (hp.pow_dvd_iff_le_factorization hn).1 h1
  have h4 : ¬ e + 1 ≤ n.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hn).2 h)
  omega

private theorem exists_maximal_of_mulEquiv' {A A' : Type*} [Group A] [Group A'] {n : ℕ}
    (e : A ≃* A') (h : ∃ R : Subgroup A, Nat.card R = n ∧ ∀ Y : Subgroup A, R ≤ Y → Y = R ∨ Y = ⊤) :
    ∃ R : Subgroup A', Nat.card R = n ∧ ∀ Y : Subgroup A', R ≤ Y → Y = R ∨ Y = ⊤ := by
  obtain ⟨R, hRc, hRmax⟩ := h
  refine ⟨R.map e.toMonoidHom, by rw [card_map_of_injective e.injective, hRc], fun Y hY => ?_⟩
  have hY' : R ≤ Y.map e.symm.toMonoidHom := fun r hr => ⟨e r, hY ⟨r, hr, rfl⟩, by simp⟩
  rcases hRmax _ hY' with h1 | h1
  · left
    rw [← h1, map_map]
    convert (map_id Y).symm
    ext x
    simp
  · right
    rw [eq_top_iff]
    intro x _
    have : e.symm x ∈ Y.map e.symm.toMonoidHom := h1 ▸ mem_top _
    obtain ⟨y, hy, hyx⟩ := this
    rwa [show y = x from e.symm.injective hyx] at hy

theorem normalizer_sylow_seven_he
    {L : Type*} [Group L] [Finite L] (e : L ≃* CFSG.Blueprint.NativeSporadic.Carrier .He)
    (T : Sylow 7 L) :
    Nat.card (normalizer ((T : Subgroup L) : Set L)) = 6174 ∧
      ∀ H : Subgroup L, normalizer ((T : Subgroup L) : Set L) ≤ H →
        H = normalizer ((T : Subgroup L) : Set L) ∨ H = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : IsSimpleGroup L := @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.He.isSimpleGroup_He e
  have hLc : Nat.card L = 4030387200 :=
    (Nat.card_congr e.toEquiv).trans CFSG.Sporadic.He.card_He
  have hN := exists_maximal_of_mulEquiv' (A := ↥CFSG.Sporadic.He.J)
    (A' := CFSG.Blueprint.NativeSporadic.He) CFSG.Sporadic.He.heEquivJ.symm
    Certificates.certificate31064
  obtain ⟨R, hRc, hRmax⟩ := exists_maximal_of_mulEquiv'
    (A := CFSG.Blueprint.NativeSporadic.Carrier .He) (A' := L) e.symm hN
  obtain ⟨P⟩ : Nonempty (Sylow 7 R) := inferInstance
  have hPc : Nat.card (P : Subgroup R) = 7 ^ 3 := by
    rw [Sylow.card_eq_multiplicity P, hRc,
      factorization_eq_of_pow_dvd (e := 3) Nat.prime_seven (by norm_num) (by norm_num)
      (by norm_num)]
  have hone : Nat.card (Sylow 7 R) = 1 := by
    have hidx : (P : Subgroup R).index = 18 := by
      have h1 := (P : Subgroup R).card_mul_index
      rw [hPc, hRc] at h1
      omega
    have hdvd : Nat.card (Sylow 7 R) ∣ 18 := hidx ▸ Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 7 R) % 7 = 1 := card_sylow_modEq_one (p := 7) (G := R)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    generalize Nat.card (Sylow 7 R) = m at hdvd hmod hle ⊢
    interval_cases m <;> omega
  have hPn : (P : Subgroup R).Normal := by
    have : Subsingleton (Sylow 7 R) := (Nat.card_eq_one_iff_unique.mp hone).1
    exact Sylow.normal_of_subsingleton P
  set T₀ : Subgroup L := (P : Subgroup R).map R.subtype with hT₀
  have hT₀c : Nat.card T₀ = 7 ^ 3 := by
    rw [hT₀, card_map_of_injective R.subtype_injective, hPc]
  have hRN : R ≤ normalizer (T₀ : Set L) := by
    have hsub : T₀.subgroupOf R = (P : Subgroup R) := by
      rw [hT₀]
      exact comap_map_eq_self_of_injective R.subtype_injective _
    have : (T₀.subgroupOf R).Normal := by rw [hsub]; exact hPn
    exact le_normalizer_of_normal_subgroupOf (map_subtype_le _)
  have hNtop : normalizer (T₀ : Set L) ≠ ⊤ := by
    intro htop
    have : T₀.Normal := normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal T₀ with h | h
    · rw [h, card_bot] at hT₀c
      norm_num at hT₀c
    · rw [h, card_top, hLc] at hT₀c
      norm_num at hT₀c
  have hNR : normalizer (T₀ : Set L) = R := ((hRmax _ hRN).resolve_right hNtop)
  have hT₀idx : ¬ 7 ∣ (T₀.subgroupOf ⊤).index := by
    change ¬ 7 ∣ T₀.relIndex ⊤
    rw [relIndex_top_right]
    have h1 := T₀.card_mul_index
    rw [hT₀c, hLc] at h1
    have h2 : T₀.index = 11750400 := by omega
    rw [h2]
    norm_num
  obtain ⟨l, -, hl⟩ := he_exists_mem_map_conj_eq_of_card_eq (L := ⊤) le_top
    le_top (IsPGroup.of_card hT₀c) T.isPGroup' hT₀idx
    (by rw [Sylow.card_eq_multiplicity T, hLc, hT₀c,
      factorization_eq_of_pow_dvd (e := 3) Nat.prime_seven (by norm_num) (by norm_num)
      (by norm_num)])
  have hNT : normalizer ((T : Subgroup L) : Set L) = R.map (MulAut.conj l).toMonoidHom := by
    rw [← hl, ← map_equiv_normalizer_eq, hNR]
  rw [hNT]
  refine ⟨by rw [card_map_of_injective (MulAut.conj l).injective, hRc], fun H hH => ?_⟩
  have hle : R ≤ H.map (MulAut.conj l).symm.toMonoidHom := by
    intro r hr
    exact ⟨MulAut.conj l r, hH ⟨r, hr, rfl⟩, by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_symm_apply, MulAut.conj_apply]; group⟩
  rcases hRmax _ hle with h1 | h1
  · left
    rw [← h1, map_map]
    convert (map_id H).symm
    ext x
    simp
  · right
    rw [eq_top_iff]
    intro x _
    have : (MulAut.conj l).symm x ∈ H.map (MulAut.conj l).symm.toMonoidHom := h1 ▸ mem_top _
    obtain ⟨y, hy, hyx⟩ := this
    rwa [show y = x from (MulAut.conj l).symm.injective hyx] at hy

end SymmetricSubgroupAsymptotics.HeSevenLocalCore
