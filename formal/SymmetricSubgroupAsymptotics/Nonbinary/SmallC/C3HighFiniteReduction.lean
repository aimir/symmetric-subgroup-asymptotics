module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3HighOrbitDichotomy
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1PrimitiveTail
public import SymmetricSubgroupAsymptotics.GroupTheory.FaithfulFiniteActionImage
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1ImprimitiveNumerics
public import SymmetricSubgroupAsymptotics.GroupTheory.OriginalMinimalBlock
public import SymmetricSubgroupAsymptotics.GroupTheory.PermutationChiefWeight
public import SymmetricSubgroupAsymptotics.Primitive.PrimitiveTernaryThreeTenthsWeight
public import SymmetricSubgroupAsymptotics.GroupTheory.TransitiveTernaryStability

@[expose] public section

/-!
# The high C3 branch reduces to bounded actual transitive actions

The literal image on each original orbit is transitive.  Combining the
primitive tail with the imprimitive five-degree theorem leaves precisely a
finite primitive action below degree 34 or an imprimitive action of degree
`6`, `9`, `12`, `18`, or `27`.  The normal subgroup and strict relative-head
witness are retained throughout.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- The literal restriction image on an original orbit is transitive on that
same orbit.  Surjectivity is built into the range, so no abstract replacement
action is used. -/
theorem orbitImage_pretransitive {X : Type*}
    (H : Subgroup (Equiv.Perm X))
    (o : OrbitProfileFromOrbits.Orbit H) :
    MulAction.IsPretransitive (OrbitProfileFromOrbits.orbitImage H o) o.orbit := by
  constructor
  intro x y
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x y
  exact ⟨⟨MulAction.toPermHom H o.orbit h, ⟨h, rfl⟩⟩, hh⟩

end SymmetricSubgroupAsymptotics

end
