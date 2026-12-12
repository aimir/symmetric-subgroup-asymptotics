import CFSG.Sporadic.SmallOddCore.Co3Aut
import CFSG.Sporadic.Schreier.Co3Order
import CFSG.Sporadic.Schreier.Co3Faithful

/-! Closed native Co3 numerical data using its already certified 276-point action.
No new orbit producer and no certified-F2 frame or global classification import. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoThreeNumericalData276
open CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Co3 CFSG.ComponentClassification.OuterAutomorphisms
abbrev Model := CFSG.Blueprint.NativeSporadic.Co3
attribute [local irreducible] co3PermEquiv

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

def rho : Model →* Equiv.Perm (Fin 276) :=
  subgroupAction (G := Model) (X := Fin 276) co3P co3PermEquiv

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply co3PermEquiv.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 276 ^ 2 < Nat.card Model := by
  rw [card_Co3_of_perm]
  decide

theorem outer_card_le_two : Nat.card (Outer Model) ≤ 2 := by
  have hinner : inner Model = ⊤ :=
    CFSG.Sporadic.SmallOddCore.inner_eq_top_of_allInner
      CFSG.Sporadic.SmallOddCore.co3_allInner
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

end SymmetricSubgroupAsymptotics.CoThreeNumericalData276
