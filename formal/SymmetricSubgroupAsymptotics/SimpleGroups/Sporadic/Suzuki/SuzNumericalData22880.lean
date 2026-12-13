import CFSG.Sporadic.SuzOddCore.Outer
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SuzNumericalData22880
open CFSG.Sporadic.SuzOddCore CFSG.ComponentClassification.OuterAutomorphisms
abbrev Model := CFSG.Blueprint.NativeSporadic.Suz
attribute [local irreducible] suzEquivP

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

def rho : Model →* Equiv.Perm (Fin 22880) :=
  subgroupAction (G := Model) (X := Fin 22880) suzP suzEquivP

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply suzEquivP.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 22880^2 < Nat.card Model := by
  rw [Nat.card_congr suzEquivP.toEquiv, suzP_card]
  decide

theorem outer_card_le_two : Nat.card (Outer Model) ≤ 2 :=
  outer_carrier_suz.1.le

end SymmetricSubgroupAsymptotics.SuzNumericalData22880
