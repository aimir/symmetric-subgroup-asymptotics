import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesPrimitive

/-! Transport actual point actions to their full images, and bound the
ordinary kernel supported on one primitive head orbit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
open MarkedC4

namespace ActionShape

variable {G H : Type} [Group G] [Group H]

/-- Transitivity under a homomorphic subgroup already implies transitivity
under the full group acting on the same original points. -/
theorem profile_of_comp : {S : ActionShape} →
    (f : G →* S.Coordinates) → (g : H →* G) →
    TransitiveProfile (f.comp g) → TransitiveProfile f
  | .nil, _, _, _ => trivial
  | @ActionShape.cons X _ _ S, f, g, h => by
      refine ⟨?_, profile_of_comp (tail f) g h.2⟩
      letI : MulAction G X := MulAction.compHom X (head f)
      letI : MulAction H X := MulAction.compHom X (head (f.comp g))
      letI : MulAction.IsPretransitive H X := h.1
      constructor
      intro x y
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq H x y
      exact ⟨g a, ha⟩

end ActionShape

variable {G X : Type} [Group G] [Finite G] [Fintype X] [Nonempty X]
  {S : ActionShape}

end SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
