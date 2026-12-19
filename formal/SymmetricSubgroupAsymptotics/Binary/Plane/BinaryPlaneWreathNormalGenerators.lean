module

public import SymmetricSubgroupAsymptotics.Binary.Plane.BinaryPlaneWreathIrreducible
public import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryPermutationWreathEmbedding

@[expose] public section

/-! The local binary linear group acts faithfully on the three nonzero
vectors. Its wreath therefore inherits actual-image normal bounds from
the literal three-point wreath. An irreducible retained binary translation
kernel adds no position to a positive bound on that actual image. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.BinaryPlaneWreathNormalGenerators

open BinaryPlanePermutationAffineEquiv
open BinaryPlaneWreathIrreducible

abbrev Nonzero := {v : Plane // v ≠ 0}

def nonzeroChart : Fin 3 ≃ Nonzero where
  toFun i := ⟨![![1,0],![0,1],![1,1]] i,by revert i; decide +kernel⟩
  invFun v := if v.val 0 = 0 then 1 else if v.val 1 = 0 then 0 else 2
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def nonzeroAction : Linear →* Equiv.Perm Nonzero where
  toFun L :=
    { toFun v := ⟨L v,fun h => v.property (L.injective (h.trans (map_zero L).symm))⟩
      invFun v := ⟨L.symm v,fun h => v.property (L.symm.injective (h.trans (map_zero L.symm).symm))⟩
      left_inv v := Subtype.ext (L.symm_apply_apply v)
      right_inv v := Subtype.ext (L.apply_symm_apply v) }
  map_one' := by apply Equiv.ext; intro v; apply Subtype.ext; rfl
  map_mul' _ _ := by apply Equiv.ext; intro v; apply Subtype.ext; rfl

def toThree : Linear →* Equiv.Perm (Fin 3) :=
  nonzeroChart.symm.permCongrHom.toMonoidHom.comp nonzeroAction

theorem toThree_injective : Function.Injective toThree := by
  intro L M h
  have hn : nonzeroAction L = nonzeroAction M := nonzeroChart.symm.permCongrHom.injective h
  apply LinearEquiv.ext
  intro v
  by_cases hv : v = 0
  · simp only [hv,map_zero]
  · exact congrArg (fun f : Equiv.Perm Nonzero => (f ⟨v,hv⟩).val) hn

variable {R I : Type} [Group R] [MulAction R I] [Fintype I] [DecidableEq I]

def wreathMap : W (R := R) (I := I) →*
    TernaryPermutationWreathEmbedding.W (R := R) (I := I) where
  toFun g := ⟨fun i => toThree (g.left i),g.right⟩
  map_one' := by
    apply PermutationalWreathProduct.ext
    · funext i; exact toThree.map_one
    · rfl
  map_mul' g h := by
    apply PermutationalWreathProduct.ext
    · funext i; exact toThree.map_mul _ _
    · rfl

theorem wreathMap_injective : Function.Injective (wreathMap (R := R) (I := I)) := by
  intro g h he
  apply PermutationalWreathProduct.ext
  · funext i
    exact toThree_injective (congrArg (fun z : TernaryPermutationWreathEmbedding.W
      (R := R) (I := I) => z.left i) he)
  · exact congrArg (fun z : TernaryPermutationWreathEmbedding.W
      (R := R) (I := I) => z.right) he

variable [Finite R]

instance : Finite (W (R := R) (I := I)) := Finite.of_injective wreathMap wreathMap_injective

abbrev Model := PermutationalWreathAffineCoordinates.Model (R := R) (I := I) localAction

end SymmetricSubgroupAsymptotics.BinaryPlaneWreathNormalGenerators

end
