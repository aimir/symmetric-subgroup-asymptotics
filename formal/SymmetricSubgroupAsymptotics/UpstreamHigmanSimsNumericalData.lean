module

public import CFSG.Sporadic.SmallOddCore.HSAut
public import CFSG.Sporadic.Schreier.PairHSFaithful
public import CFSG.Sporadic.Schreier.PairHSOrder
public import CFSG.Sporadic.Schreier.PairOuter

/-! Actual native HS action, strict index-square witness and outer bound.
The strict inequality uses the already proved literal permutation carrier
cardinality; no separate native-model order catalogue or classifier is imported. -/
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UpstreamHigmanSimsNumericalData
abbrev Model := CFSG.Blueprint.NativeSporadic.HS

attribute [local irreducible] CFSG.Sporadic.Schreier.hsPermEquiv

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

private theorem subgroupAction_injective {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) :
    Function.Injective (subgroupAction H e) :=
  Subtype.val_injective.comp e.injective

def rho : Model →* Equiv.Perm (Fin 3850) :=
  subgroupAction (G := Model) (X := Fin 3850)
    CFSG.Sporadic.Schreier.hsP CFSG.Sporadic.Schreier.hsPermEquiv

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply CFSG.Sporadic.Schreier.hsPermEquiv.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 3850^2 < Nat.card Model := by
  rw [Nat.card_congr CFSG.Sporadic.Schreier.hsPermEquiv.toEquiv,CFSG.Sporadic.Schreier.card_hsP]
  decide

theorem outer_card_le_two :
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer Model) ≤ 2 :=
  CFSG.Sporadic.Schreier.outer_card_le_of_equiv
    CFSG.Sporadic.SmallOddCore.hs_outer_card_le CFSG.Sporadic.Schreier.hsPermEquiv

end SymmetricSubgroupAsymptotics.UpstreamHigmanSimsNumericalData
