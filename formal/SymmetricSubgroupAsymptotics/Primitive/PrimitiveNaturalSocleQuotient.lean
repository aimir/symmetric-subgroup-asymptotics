import Mathlib.Data.Nat.Factorization.Basic
import SymmetricSubgroupAsymptotics.GroupTheory.ChiefCompositionLength
import Mathlib.GroupTheory.Index
import Mathlib.Order.JordanHolder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import SymmetricSubgroupAsymptotics.GroupTheory.ChiefSeriesTransport
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import SymmetricSubgroupAsymptotics.GroupTheory.ChiefTernaryOrderBound
import SymmetricSubgroupAsymptotics.GroupTheory.FaithfulFiniteActionImage
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveTernaryThreeTenthsWeight
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Natural alternating/symmetric rows control every actual nontrivial
normal quotient directly. This transports the given group isomorphism and
the given normal subgroup; no abstract order recognition is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics

variable {G : Type} [Group G] [Finite G]

theorem quotient_card_le_two_of_alternating_equiv
    (n : ℕ) (hn : 5≤n) (e : G≃*alternatingGroup (Fin n))
    (E : Subgroup G) [E.Normal] (hE : E≠⊥) : Nat.card (G⧸E)≤2 := by
  letI : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup (by simpa using! hn)
  letI : Nontrivial E := E.nontrivial_iff_ne_bot.mpr hE
  let K := E.map e.toMonoidHom
  letI : K.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  letI : Nontrivial K := (E.equivMapOfInjective e.toMonoidHom e.injective).injective.nontrivial
  have hk : K=⊤ := (Subgroup.Normal.eq_bot_or_eq_top (H := K)).resolve_left
    (K.nontrivial_iff_ne_bot.mp inferInstance)
  calc
    Nat.card (G⧸E)=E.index := E.index_eq_card.symm
    _ = K.index := (E.index_map_equiv e).symm
    _ ≤ 2 := by rw [hk,Subgroup.index_top]; omega

theorem quotient_card_le_two_of_symmetric_equiv
    (n : ℕ) (hn : 5≤n) (e : G≃*Equiv.Perm (Fin n))
    (E : Subgroup G) [E.Normal] (hE : E≠⊥) : Nat.card (G⧸E)≤2 := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  letI : Nontrivial E := E.nontrivial_iff_ne_bot.mpr hE
  let K := E.map e.toMonoidHom
  letI : K.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  letI : Nontrivial K := (E.equivMapOfInjective e.toMonoidHom e.injective).injective.nontrivial
  have hle : alternatingGroup (Fin n)≤K :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simpa using! hn) inferInstance
  calc
    Nat.card (G⧸E)=E.index := E.index_eq_card.symm
    _ = K.index := (E.index_map_equiv e).symm
    _ ≤ (alternatingGroup (Fin n)).index := Subgroup.index_antitone hle
    _ = 2 := alternatingGroup.index_eq_two

end SymmetricSubgroupAsymptotics
