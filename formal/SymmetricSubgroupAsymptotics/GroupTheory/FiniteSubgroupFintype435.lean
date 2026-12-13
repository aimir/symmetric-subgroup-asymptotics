import SymmetricSubgroupAsymptotics.Binary.BinaryOriginalMenuEntries

/-!
# `Fintype (Subgroup G)` from `Finite G`

With Mathlib at Lean 4.30 this instance was found through `CategoryTheory.FinCategory`
(a finite thin category is a finite category). The 4.35 Mathlib no longer has that route.
The instance has low priority, so a computable `Fintype` is used whenever `Fintype G` is
available.
-/

set_option autoImplicit false

namespace SymmetricSubgroupAsymptotics

/-- The subgroups of a finite group form a finite type. -/
noncomputable instance (priority := 50) subgroupFintypeOfFinite
    {G : Type*} [Group G] [Finite G] : Fintype (Subgroup G) :=
  Fintype.ofFinite _

end SymmetricSubgroupAsymptotics
