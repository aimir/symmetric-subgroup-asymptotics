module

public import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernarySignedPermutationSubgroupSocles
public import SymmetricSubgroupAsymptotics.Markers.OddMarkerTernaryChart
public import SymmetricSubgroupAsymptotics.Primitive.Wreath.PermutationalWreathProduct

@[expose] public section

/-! The literal permutations of three points embed in ternary affine
coordinates. Applied coordinatewise, this embeds every actual subgroup
of the three-point local wreath into the signed ternary model, retaining
its complete block projection. Uniform normal bounds are pulled back
through this actual image. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.TernaryPermutationWreathEmbedding

open SemidirectProduct

abbrev Local := Equiv.Perm (Fin 3)

def label (i : Fin 3) : ZMod 3 := i.val
def offset (g : Local) : ZMod 3 := label (g 0)

theorem label_injective : Function.Injective label := by decide +kernel

variable {R I : Type} [Group R] [MulAction R I] [Fintype I] [DecidableEq I]

abbrev W := PermutationalWreathProduct Local R I
abbrev signs : Subrepresentation
    (CyclicOrbitBinarySignNormalGenerators.permutationRepresentation (R := R) (X := I)) := ⊤

def signMap : W (R := R) (I := I) →*
    TernarySignedPermutationSubgroupSocles.SignModel (signs (R := R) (I := I)) where
  toFun g := ⟨Multiplicative.ofAdd ⟨fun i => (oddMarkerSign (g.left i)).toAdd,
    Submodule.mem_top⟩,g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      apply Subtype.ext
      funext i
      change (oddMarkerSign 1).toAdd = 0
      rw [map_one]
      rfl
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      apply Subtype.ext
      funext i
      change (oddMarkerSign (g.left i * h.left (g.right⁻¹ • i))).toAdd =
        (oddMarkerSign (g.left i)).toAdd + (oddMarkerSign (h.left (g.right⁻¹ • i))).toAdd
      rw [map_mul]
      rfl
    · rfl

variable [Finite R]

instance : Finite (W (R := R) (I := I)) :=
  Finite.of_injective (fun g : W (R := R) (I := I) => (g.left,g.right))
    (fun _ _ h => PermutationalWreathProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end SymmetricSubgroupAsymptotics.TernaryPermutationWreathEmbedding

end
