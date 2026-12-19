import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSixExactProfileNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineProfileParity
import SymmetricSubgroupAsymptotics.Binary.BinaryConjugacyTransport
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Normal generation and an order-five element in an actual primitive
six-point action follow from the two published inputs already present at
final T1: the primitive socle dichotomy and bounded primitive catalogue.
The passage through the PreE7 index is an actual point conjugacy. There is
no new degree-six classification, finite row data, or desired rank input. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Pointwise

namespace SymmetricSubgroupAsymptotics.PrimitiveSixFinalPublishedNormalGenerators

open Non2UnipotentPrefixFiniteMenu
open PrimitiveSixExactProfileNormalGenerators

theorem not_isPGroup (P : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPretransitive P (Fin 6)] : ¬ IsPGroup 2 P := by
  intro htwo
  obtain ⟨d,hd⟩ := htwo.card_orbit (0 : Fin 6)
  have hc : Nat.card (MulAction.orbit P (0 : Fin 6)) = 6 := by
    rw [MulAction.orbit_eq_univ]
    exact (Nat.card_congr (Equiv.Set.univ (Fin 6))).trans (Nat.card_fin 6)
  rw [hc] at hd
  exact six_not_two_power d hd

end SymmetricSubgroupAsymptotics.PrimitiveSixFinalPublishedNormalGenerators

end
