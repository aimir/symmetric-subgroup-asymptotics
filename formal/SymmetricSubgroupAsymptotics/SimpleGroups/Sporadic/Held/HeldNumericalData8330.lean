import CFSG.Sporadic.Schreier.PairHePairs
import CFSG.Sporadic.HeldB.CertPBridge
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldNumericalData8330
open CFSG.ComponentClassification.OuterAutomorphisms
abbrev Model := CFSG.Blueprint.NativeSporadic.He
attribute [local irreducible] CFSG.Sporadic.HeldB.heEquivP

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

def rho : Model →* Equiv.Perm (Fin 8330) :=
  subgroupAction (G := Model) (X := Fin 8330)
    CFSG.Sporadic.HeldB.heP CFSG.Sporadic.HeldB.heEquivP

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply CFSG.Sporadic.HeldB.heEquivP.injective
  apply Subtype.ext
  exact h

theorem degree_square_lt_card : 8330 ^ 2 < Nat.card Model := by
  rw [CFSG.Sporadic.He.card_He]
  decide

theorem outer_card_le_two : Nat.card (Outer Model) ≤ 2 :=
  CFSG.Sporadic.Schreier.AT_He_Schreier.1

end SymmetricSubgroupAsymptotics.HeldNumericalData8330
