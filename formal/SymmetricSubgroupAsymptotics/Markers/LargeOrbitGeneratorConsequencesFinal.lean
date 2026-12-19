import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesFamilies
import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesCutoff
import SymmetricSubgroupAsymptotics.Markers.MarkedC4LargeOrbitOrdinaryGeneration

/-! The large-orbit ordinary generator interface follows from the retained
primitive normal-generator, primitive composition-length, and refined
Tracey induced-module inputs.  Every orbit is the original point orbit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped Classical BigOperators
attribute [local instance] Fintype.ofFinite

namespace SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
open MarkedC4

abbrev OrbitIndex (G X : Type) [Group G] [MulAction G X] :=
  MulAction.orbitRel.Quotient G X

variable {G X : Type} [Group G] [MulAction G X]

def orbitHom : G →* ∀ o : OrbitIndex G X, Equiv.Perm o.orbit where
  toFun g o := MulAction.toPermHom G o.orbit g
  map_one' := by funext o; exact map_one (MulAction.toPermHom G o.orbit)
  map_mul' g h := by funext o; exact map_mul (MulAction.toPermHom G o.orbit) g h

theorem orbitHom_injective [FaithfulSMul G X] :
    Function.Injective (orbitHom (G := G) (X := X)) := by
  intro g h he
  apply eq_of_smul_eq_smul (α := X)
  intro x
  let o : OrbitIndex G X := Quotient.mk'' x
  let v : o.orbit := ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
  exact congrArg
    (fun z : ∀ o : OrbitIndex G X, Equiv.Perm o.orbit => (z o v).val) he

end SymmetricSubgroupAsymptotics.LargeOrbitGeneratorConsequences
