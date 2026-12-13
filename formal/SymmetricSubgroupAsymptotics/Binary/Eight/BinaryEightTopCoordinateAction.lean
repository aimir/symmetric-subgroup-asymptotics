import SymmetricSubgroupAsymptotics.Binary.BinaryMenuCayleyT
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightNaturalRegistryData
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightNaturalRegistryCharts
section

/-! The same literal8T29 action, retaining its certified64 permutation
rows and original generators. No action or module classification is added. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightTop29CoordinateAction

abbrev H := Subgroup.closure (Set.range BinaryMenuCayley8T29.generators)
abbrev V := Fin 8 → ZMod 2
def generators : Fin 5 → H := closureGenerators BinaryMenuCayley8T29.generators
def rho : Representation (ZMod 2) H V := (binaryPermutationRepresentation 8).comp H.subtype

def row (i : Fin 64) : H :=
  ⟨BinaryMenuCayley8T29.certificate.toCayley.elements i,
    (BinaryMenuCayley8T29.certificate.toCayley.mem_closure_iff _).mpr ⟨i, rfl⟩⟩

def rowEquiv : Fin 64 ≃ H := Equiv.ofBijective row (by
  constructor
  · intro i j h
    exact BinaryMenuCayley8T29.certificate.elements_injective
      BinaryMenuCayley8T29.rows_injective (congrArg Subtype.val h)
  · intro g
    obtain ⟨i, hi⟩ :=
      (BinaryMenuCayley8T29.certificate.toCayley.mem_closure_iff g.val).mp g.property
    exact ⟨i, Subtype.ext hi⟩)

end SymmetricSubgroupAsymptotics.BinaryEightTop29CoordinateAction

end

end

section

/-! The original8T30 top acts on the same eight binary coordinates.
Only the already checked reversible spaces are reused; invariance is
checked against this original top's own three generators. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30CoordinateAction
abbrev H := Subgroup.closure (Set.range BinaryMenuCayley8T30.generators)
abbrev V := Fin 8 → ZMod 2
def generators : Fin 3 → H := closureGenerators BinaryMenuCayley8T30.generators
theorem generators_full : Subgroup.closure (Set.range generators) = ⊤ :=
  closureGenerators_full _
def rho : Representation (ZMod 2) H V :=
  (binaryPermutationRepresentation 8).comp H.subtype
def word (w : List (Fin 3)) : H := (w.map generators).prod
end SymmetricSubgroupAsymptotics.BinaryEightTop30CoordinateAction

end

end

section

/-! The same literal8T31 action, retaining its certified64 permutation
rows and original generators. No action or module classification is added. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryEightTop31CoordinateAction

abbrev H := Subgroup.closure (Set.range BinaryMenuCayley8T31.generators)
abbrev V := Fin 8 → ZMod 2
def generators : Fin 3 → H := closureGenerators BinaryMenuCayley8T31.generators
def rho : Representation (ZMod 2) H V := (binaryPermutationRepresentation 8).comp H.subtype

def row (i : Fin 64) : H :=
  ⟨BinaryMenuCayley8T31.certificate.toCayley.elements i,
    (BinaryMenuCayley8T31.certificate.toCayley.mem_closure_iff _).mpr ⟨i, rfl⟩⟩

def rowEquiv : Fin 64 ≃ H := Equiv.ofBijective row (by
  constructor
  · intro i j h
    exact BinaryMenuCayley8T31.certificate.elements_injective
      BinaryMenuCayley8T31.rows_injective (congrArg Subtype.val h)
  · intro g
    obtain ⟨i, hi⟩ :=
      (BinaryMenuCayley8T31.certificate.toCayley.mem_closure_iff g.val).mp g.property
    exact ⟨i, Subtype.ext hi⟩)

end SymmetricSubgroupAsymptotics.BinaryEightTop31CoordinateAction

end

end
