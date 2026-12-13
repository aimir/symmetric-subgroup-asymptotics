import SymmetricSubgroupAsymptotics.SimpleGroups.PerfectExtraspecialFloor
import CFSG.Sporadic.Co2Schreier.QAut
import CFSG.Sporadic.Co2Cert.Faithful

/-! The second Conway group contains a perfect group `2 ^ (1 + 8) . Sp₆(2)` that acts irreducibly on `2 ^ 8`, so its
proper subgroups have index at least 160. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ConwayTwoIndexFloor
open CFSG.Sporadic.Co2Cert CFSG.Sporadic.Co2Schreier SimpleIndexFloor
open CFSG.LocalAnalysis.ComponentInitial.ExtraspecialFixed

theorem central_of_normal (W : Subgroup locC) (hW : W.Normal) (hWQ : W ≤ locQ.subgroupOf locC)
    (hab : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (w : locC) (hw : w ∈ W) (u : locC) (hu : u ∈ locQ.subgroupOf locC) :
    u * w = w * u := by
  let W' : Subgroup (locQ.subgroupOf locC) := W.subgroupOf (locQ.subgroupOf locC)
  let V : AddSubgroup QV := (W'.map Abelianization.of).toAddSubgroup
  let V' : Submodule (ZMod 2) QV := AddSubgroup.toZModSubmodule 2 V
  have hmem : ∀ x : locQ.subgroupOf locC, (x : locC) ∈ W → qπ x ∈ V' := fun x hx => ⟨x, hx, rfl⟩
  have hinv : ∀ (g : locC) (v : QV), v ∈ V' → conjEnd (Q := locQ.subgroupOf locC) g v ∈ V' := by
    rintro g _ ⟨x, hx, rfl⟩
    have h1 := conjEnd_qπ g x
    change conjEnd (Q := locQ.subgroupOf locC) g (qπ x) ∈ V'
    rw [h1]
    refine hmem _ ?_
    rw [MulAut.conjNormal_apply]
    exact hW.conj_mem _ hx g
  have hcen : ∀ x : locQ.subgroupOf locC, qπ x = 0 → x ∈ Subgroup.center (locQ.subgroupOf locC) := by
    intro x hx
    have h1 : Abelianization.of x = 1 := hx
    rw [← commutator_qc]
    have h2 : x ∈ Abelianization.of.ker := h1
    rwa [Abelianization.ker_of] at h2
  rcases qmod_irreducible V' (hinv _) (hinv _) with h | h
  · have h1 : qπ ⟨w, hWQ hw⟩ ∈ V' := hmem _ hw
    rw [h, Submodule.mem_bot] at h1
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp (hcen _ h1) ⟨u, hu⟩)
  · exfalso
    have hcov : ∀ x : locQ.subgroupOf locC, ∃ y : locQ.subgroupOf locC, (y : locC) ∈ W ∧
        y⁻¹ * x ∈ Subgroup.center (locQ.subgroupOf locC) := by
      intro x
      have h1 : qπ x ∈ V' := h ▸ Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := h1
      refine ⟨y, hy, hcen _ ?_⟩
      have h2 : Abelianization.of y = Abelianization.of x := hyx
      change Abelianization.of (y⁻¹ * x) = 1
      rw [map_mul, map_inv, h2, inv_mul_cancel]
    have htop : Subgroup.center (locQ.subgroupOf locC) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => Subgroup.mem_center_iff.mpr fun y => ?_
      obtain ⟨a, ha, ha'⟩ := hcov x
      obtain ⟨b, hb, hb'⟩ := hcov y
      have e1 : Commute b a := Subtype.ext (hab b hb a ha)
      have ex : a * (a⁻¹ * x) = x := mul_inv_cancel_left a x
      have ey : b * (b⁻¹ * y) = y := mul_inv_cancel_left b y
      have cs : ∀ g, Commute g (a⁻¹ * x) := Subgroup.mem_center_iff.mp ha'
      have ct : ∀ g, Commute g (b⁻¹ * y) := Subgroup.mem_center_iff.mp hb'
      rw [← ex, ← ey]
      exact (e1.mul_right (cs b)).mul_left (ct _).symm
    have h1 := card_center_qc
    rw [htop, Subgroup.card_top, card_qc] at h1
    exact absurd h1 (by decide)

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (ι : co2P →* G) (hι : Function.Injective ι) :
    Floor G 160 := by
  have : Group.IsPerfect locC := locC_perfect_and_inner.1
  exact PerfectExtraspecialFloor.floor (n := 4) (Q := locQ.subgroupOf locC) Nat.prime_two qc_extraspecial card_qc
    central_of_normal (by decide) (by decide) (ι.comp (Subgroup.inclusion locC_le_P))
    (hι.comp (Subgroup.inclusion_injective locC_le_P))

end SymmetricSubgroupAsymptotics.ConwayTwoIndexFloor
