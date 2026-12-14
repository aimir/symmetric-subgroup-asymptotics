import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerTwoOvergroupsJoin
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSFiveLocal
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSFiveOvergroups
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSFiveOverModel
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSFiveU35Base

/-! Source-only concrete installation on the genuine hs100P carrier.
No maximality assumption: the exact certified four-way overgroup list is
used with Sylow conjugacy and the two-proper-subgroups avoidance theorem. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HSFiveActualNormalizerGeneration
open Subgroup CFSG.AGLEmbeddingD2 CFSG.RankThree.Native Certificates.HSOver

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
abbrev H := hs100P
abbrev R : Subgroup H := hsOR0.subgroupOf hs100P

theorem card_R : Nat.card R = 125 :=
  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsOR0_le_hs100P).toEquiv).trans card_hsOR0

def sylow : Sylow 5 H :=
  (IsPGroup.of_card (p := 5) (n := 3) (by rw [card_R]; norm_num)).toSylow (by
    have hc := R.index_mul_card
    rw [card_R, CFSG.RankThree.Native.card_hs100P] at hc
    intro hd
    obtain ⟨k, hk⟩ := hd
    omega)

theorem sylow_coe : (sylow : Subgroup H) = R := IsPGroup.toSylow_coe _ _

theorem normalizer_eq : normalizer (sylow : Set H) = hsON0.subgroupOf hs100P := by
  change normalizer ((sylow : Subgroup H) : Set H) = _
  rw [sylow_coe, ← Subgroup.subgroupOf_normalizer_eq hsOR0_le_hs100P]
  ext x
  change (x : Equiv.Perm (Fin 100)) ∈ normalizer (hsOR0 : Set (Equiv.Perm (Fin 100))) ↔
    (x : Equiv.Perm (Fin 100)) ∈ hsON0
  rw [hsON0_eq_normalizer]
  exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩

private theorem normalizer_le_H : hsON0 ≤ hs100P := by
  rw [hsON0_eq_normalizer]
  exact inf_le_left

private theorem normalizer_le_A : hsON0 ≤ hsOUA2 := by
  rw [hsOUA2_eq_closure]
  exact fun x hx => Subgroup.subset_closure (Or.inl hx)

private theorem hsOUB2_le : hsOUB2 ≤ hs100P := by
  unfold hsOUB2
  rw [Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact wordVal_hsOAB_mem _

private theorem proper_subgroupOf {A : Subgroup (Equiv.Perm (Fin 100))}
    (hA : A ≤ hs100P) (hc : Nat.card A = 252000) : A.subgroupOf hs100P ≠ ⊤ := by
  intro ht
  have hHA : hs100P ≤ A := by
    intro x hx
    have hm : (⟨x, hx⟩ : H) ∈ A.subgroupOf hs100P := ht.symm ▸ Subgroup.mem_top _
    exact hm
  have heq : A = hs100P := le_antisymm hA hHA
  have hn := congrArg (fun K : Subgroup (Equiv.Perm (Fin 100)) => Nat.card K) heq
  rw [hc, CFSG.RankThree.Native.card_hs100P] at hn
  omega

theorem normalizer_overgroups (Y : Subgroup H)
    (hNY : normalizer (sylow : Set H) ≤ Y) :
    Y = normalizer (sylow : Set H) ∨ Y = hsOUA2.subgroupOf hs100P ∨
      Y = hsOUB2.subgroupOf hs100P ∨ Y = ⊤ := by
  have hmN : (normalizer (sylow : Set H)).map hs100P.subtype ≤ Y.map hs100P.subtype :=
    Subgroup.map_mono hNY
  rw [normalizer_eq, Subgroup.map_subgroupOf_eq_of_le normalizer_le_H] at hmN
  have hmY : Y.map hs100P.subtype ≤ hs100P := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have ho := hs100P_normalizer_overgroups (Y.map hs100P.subtype) (by
    rw [← hsON0_eq_normalizer]
    exact hmN) hmY
  rcases ho with hn | ha | hb | ht
  · left
    apply Subgroup.map_injective hs100P.subtype_injective
    rw [normalizer_eq, Subgroup.map_subgroupOf_eq_of_le normalizer_le_H]
    simpa only [← hsON0_eq_normalizer] using hn
  · right; left
    apply Subgroup.map_injective hs100P.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le hsOUA2_le]
    exact ha
  · right; right; left
    apply Subgroup.map_injective hs100P.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le hsOUB2_le]
    exact hb
  · right; right; right
    apply Subgroup.map_injective hs100P.subtype_injective
    simpa using ht

theorem normalizer_two_conjugates :
    ∃ g : H, normalizer (sylow : Set H) ⊔
      (normalizer (sylow : Set H)).map (MulAut.conj g).toMonoidHom = ⊤ := by
  apply SylowNormalizerTwoOvergroupsJoin.exists_normalizer_join_conjugate_eq_top sylow
    (hsOUA2.subgroupOf hs100P) (hsOUB2.subgroupOf hs100P)
  · rw [normalizer_eq]
    exact Subgroup.subgroupOf_mono hs100P normalizer_le_A
  · rw [normalizer_eq]
    exact Subgroup.subgroupOf_mono hs100P hsON0_le_UB2
  · exact proper_subgroupOf hsOUA2_le card_hsOUA2
  · exact proper_subgroupOf hsOUB2_le card_hsOUB2
  · exact normalizer_overgroups

theorem soluble_normalizer : Group.IsSolvable (normalizer (sylow : Set H)) :=
  (heisLocalEq_hsP (MulEquiv.refl H) sylow).2.2.2.2.2.1

theorem installation : ∃ P : Sylow 5 H,
    Group.IsSolvable (normalizer (P : Set H)) ∧
      ∃ g : H, normalizer (P : Set H) ⊔
        (normalizer (P : Set H)).map (MulAut.conj g).toMonoidHom = ⊤ :=
  ⟨sylow, soluble_normalizer, normalizer_two_conjugates⟩

end SymmetricSubgroupAsymptotics.HSFiveActualNormalizerGeneration
