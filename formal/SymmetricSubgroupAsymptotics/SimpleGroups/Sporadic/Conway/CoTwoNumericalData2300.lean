import CFSG.Sporadic.Co2Schreier.FullAut
import CFSG.Sporadic.Co2Cert.Order

/-! Actual native Co2 numerical data from its original certified 2300-point
permutation action and the proved theorem that every automorphism is inner. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoNumericalData2300
open CFSG.Sporadic.Co2Cert CFSG.ComponentClassification.OuterAutomorphisms
abbrev Model := CFSG.Blueprint.NativeSporadic.Co2
attribute [local irreducible] co2PermEquiv

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

def rho : Model →* Equiv.Perm (Fin 2300) :=
  subgroupAction (G := Model) (X := Fin 2300) co2P co2PermEquiv

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply co2PermEquiv.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 2300 ^ 2 < Nat.card Model := by
  rw [natCard_Co2]
  decide

theorem outer_card_le_two : Nat.card (Outer Model) ≤ 2 := by
  have hall : ∀ α : MulAut Model, ∃ g : Model, α = MulAut.conj g :=
    CFSG.Sporadic.Co2Schreier.CTUC_Co2_full_automorphisms_inner_model Model (MulEquiv.refl Model)
  have hinner : inner Model = ⊤ := by
    apply eq_top_iff.mpr
    intro α _
    obtain ⟨g, rfl⟩ := hall α
    exact ⟨g, rfl⟩
  have hone : ∀ x : Outer Model, x = 1 := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (inner Model) x
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [hinner]
    trivial
  letI : Subsingleton (Outer Model) := ⟨fun a b => (hone a).trans (hone b).symm⟩
  have hcard : Nat.card (Outer Model) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  exact hcard.le.trans (by decide)

end SymmetricSubgroupAsymptotics.CoTwoNumericalData2300
