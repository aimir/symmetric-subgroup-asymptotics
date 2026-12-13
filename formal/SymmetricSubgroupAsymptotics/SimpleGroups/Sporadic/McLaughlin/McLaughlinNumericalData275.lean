import CFSG.Sporadic.Schreier.PairMcLOut
import CFSG.Sporadic.Schreier.PairMcLFaithful
import CFSG.Sporadic.Schreier.PairMcLOrder

/-! The exact existing pair-pattern automorphism bound supplies Outer≤2.
No SmallOddCore.McLAut/WordBound or OddCore.MN BFS import is needed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.McLaughlinNumericalData275
open CFSG.Sporadic.Schreier CFSG.ComponentClassification.OuterAutomorphisms
abbrev Model := CFSG.Blueprint.NativeSporadic.McL
attribute [local irreducible] mclPermEquiv

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

def rho : Model →* Equiv.Perm (Fin 275) :=
  subgroupAction (G := Model) (X := Fin 275) mclP mclPermEquiv

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply mclPermEquiv.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 275 ^ 2 < Nat.card Model := by
  rw [Nat.card_congr mclPermEquiv.toEquiv, card_mclP]
  decide

theorem outer_card_le_two : Nat.card (Outer Model) ≤ 2 :=
  McL_outer_card_le_two.1

end SymmetricSubgroupAsymptotics.McLaughlinNumericalData275
