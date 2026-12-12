import CFSG.Sporadic.SmallOddCore.J3Aut
import CFSG.Sporadic.Schreier.PairJ3Order
import CFSG.Sporadic.Schreier.PairOuter
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoThreeNumericalData6156
open CFSG.Sporadic.Schreier CFSG.ComponentClassification.OuterAutomorphisms
abbrev Model := CFSG.Blueprint.NativeSporadic.J3
attribute [local irreducible] j3PermEquiv

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

def rho : Model →* Equiv.Perm (Fin 6156) :=
  subgroupAction (G := Model) (X := Fin 6156) j3P j3PermEquiv

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply j3PermEquiv.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 6156 ^ 2 < Nat.card Model := by
  rw [card_j3]
  decide

theorem outer_card_le_two : Nat.card (Outer Model) ≤ 2 :=
  outer_card_le_of_equiv CFSG.Sporadic.SmallOddCore.j3_outer_card_le j3PermEquiv

end SymmetricSubgroupAsymptotics.JankoThreeNumericalData6156
