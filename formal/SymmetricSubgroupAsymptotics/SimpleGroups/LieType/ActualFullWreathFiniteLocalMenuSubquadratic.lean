import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.ActualFullWreathFixedLocalSubquadratic

/-! A finite labelled menu of genuine fixed local groups inherits ONE
threshold. In particular all literal local permutation subgroups up to a
fixed degree are covered. This is finite bookkeeping, not an extra
bounded-local counting hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.ActualFullWreathFiniteLocalMenuSubquadratic
open ActualFullWreathFamily ActualFullWreathFixedLocalSubquadratic

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

abbrev BoundedLocalIndex (k : ℕ) := Σ r : Fin (k+1),Subgroup (Equiv.Perm (Fin r.val))

end SymmetricSubgroupAsymptotics.ActualFullWreathFiniteLocalMenuSubquadratic
