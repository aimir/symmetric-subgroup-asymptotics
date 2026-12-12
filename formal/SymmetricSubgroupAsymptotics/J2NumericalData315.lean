module

public import CFSG.Sporadic.SmallOddCore.J2
public import CFSG.Sporadic.Schreier.PairJ2Faithful
public import CFSG.Sporadic.Schreier.PairJ2Order
public import CFSG.Sporadic.Schreier.PairOuter

/-! Actual native J2 action, strict index-square witness and outer bound.
The strict inequality uses the already proved literal permutation carrier
cardinality; no separate native-model order catalogue or classifier is imported. -/
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.J2NumericalData315
abbrev Model := CFSG.Blueprint.NativeSporadic.J2

attribute [local irreducible] CFSG.Sporadic.Schreier.j2PermEquiv

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

private theorem subgroupAction_injective {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) :
    Function.Injective (subgroupAction H e) :=
  Subtype.val_injective.comp e.injective

def rho : Model →* Equiv.Perm (Fin 315) :=
  subgroupAction (G := Model) (X := Fin 315)
    CFSG.Sporadic.Schreier.j2P CFSG.Sporadic.Schreier.j2PermEquiv

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply CFSG.Sporadic.Schreier.j2PermEquiv.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 315^2 < Nat.card Model := by
  rw [Nat.card_congr CFSG.Sporadic.Schreier.j2PermEquiv.toEquiv,CFSG.Sporadic.Schreier.card_j2P]
  decide

theorem outer_card_le_two :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer Model) ≤ 2 :=
  CFSG.Sporadic.Schreier.outer_card_le_of_equiv
    CFSG.Sporadic.SmallOddCore.j2_outer_card_le CFSG.Sporadic.Schreier.j2PermEquiv

end SymmetricSubgroupAsymptotics.J2NumericalData315
