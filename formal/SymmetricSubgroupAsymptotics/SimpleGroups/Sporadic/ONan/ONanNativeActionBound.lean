module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.ON.Simple
public import CFSG.Sporadic.Schreier.ONActions

/-! Added 2026-12-06 (Erdős 1162 port to Lean 4.35). In the plain file
`ONanIndexSquareFromCheckedOrbit`, elaborating `ONSchreierMatrixAction.rho.comp e.toMonoidHom`
reached the maximum recursion depth while unifying the instances of the matrix group
`CFSG.Sporadic.ON.J`, also for a variable domain and in a module file. Here the action comes
instead from AxiomMath's permutation group `CFSG.ONSchreier.Pv` on 245,520 points and its
isomorphism `onEquivPv` with the native O'N, composed through a definition generic in the group
(as `subgroupAction` in `J2NumericalData315`), and the order from `CFSG.Sporadic.ON.card_ON_eq`. -/

public section

namespace SymmetricSubgroupAsymptotics.ONanNativeActionBound

private def subgroupAction {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) : G →* Equiv.Perm X :=
  H.subtype.comp e.toMonoidHom

private theorem subgroupAction_injective {G X : Type*} [Group G]
    (H : Subgroup (Equiv.Perm X)) (e : G ≃* H) :
    Function.Injective (subgroupAction H e) :=
  Subtype.val_injective.comp e.injective

/-- A group isomorphic to the native O'N acts faithfully on 245,520 points and has order at least
460,815,505,920. -/
theorem action_and_card {K : Type} [Group K] (e : K ≃* CFSG.Blueprint.NativeSporadic.ON) :
    (∃ rho : K →* Equiv.Perm (Fin 245520), Function.Injective rho) ∧
      460815505920 ≤ Nat.card K := by
  refine ⟨⟨subgroupAction (X := Fin 245520) CFSG.ONSchreier.Pv (e.trans CFSG.ONSchreier.onEquivPv),
    subgroupAction_injective _ _⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, CFSG.Sporadic.ON.card_ON_eq]

end SymmetricSubgroupAsymptotics.ONanNativeActionBound

end
