import SymmetricSubgroupAsymptotics.GroupTheory.ProductBlockFrameGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorWord
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row27OriginalQuartetFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
 def points : Fin 3 × Fin 4 ≃ Fin 12 where
  toFun x := (#[0,3,6,9,2,8,11,5,1,4,10,7] : Array (Fin 12))[4*x.1.val+x.2.val]!
  invFun x := (#[(0,0),(2,0),(1,0),(0,1),(2,1),(1,3),
    (0,2),(2,3),(1,1),(0,3),(2,2),(1,2)] : Array (Fin 3 × Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel
 def tops : Fin 4 → Equiv.Perm (Fin 3) := ![1,finRotate 3,(finRotate 3)⁻¹,Equiv.swap 1 2]
private theorem preserves : ∀ (i : Fin 4) (x : Fin 3 × Fin 4),
    (points.symm (row27Generators i (points x))).1=tops i x.1 := by decide +kernel
 def frame : ProductBlockFrame Row27Top (Fin 3) (Fin 4) :=
  ProductBlockFrame.ofGenerators points row27Generators tops preserves
 def original : Fin 4 → Row27Top := closureGenerators row27Generators
 theorem generator_top (i : Fin 4) : frame.top (original i)=tops i :=
  ProductBlockFrame.ofGenerators_top_generator points row27Generators tops preserves i
private def words : Fin 6 → FiniteGeneratorWord (Fin 4) :=
  ![.one,.generator 1,.mul (.generator 1) (.generator 1),.generator 3,
    .mul (.generator 3) (.generator 1),
    .mul (.generator 3) (.mul (.generator 1) (.generator 1))]
 theorem top_surjective : Function.Surjective frame.top := by
  have hw : ∀ p : Equiv.Perm (Fin 3),∃ i : Fin 6,(words i).eval tops=p := by decide +kernel
  intro p
  obtain ⟨i,hi⟩ := hw p
  refine ⟨(words i).eval original,?_⟩
  rw [FiniteGeneratorWord.map_eval]
  have he : (fun j => frame.top (original j))=tops := funext generator_top
  rw [he]
  exact hi
end SymmetricSubgroupAsymptotics.Row27OriginalQuartetFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row62OriginalQuartetFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def points : Fin 3 × Fin 4 ≃ Fin 12 where
  toFun x := (#[0,3,6,9,4,7,10,1,8,11,2,5] : Array (Fin 12))[4*x.1.val+x.2.val]!
  invFun x := (#[(0,0),(1,3),(2,2),(0,1),(1,0),(2,3),
    (0,2),(1,1),(2,0),(0,3),(1,2),(2,1)] : Array (Fin 3 × Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def tops : Fin 3 → Equiv.Perm (Fin 3) := ![1,finRotate 3,Equiv.swap 0 1]
private theorem preserves : ∀ (i : Fin 3) (x : Fin 3 × Fin 4),
    (points.symm (row62Generators i (points x))).1=tops i x.1 := by decide +kernel

def frame : ProductBlockFrame Row62Top (Fin 3) (Fin 4) :=
  ProductBlockFrame.ofGenerators points row62Generators tops preserves

def original : Fin 3 → Row62Top := closureGenerators row62Generators

theorem generator_top (i : Fin 3) : frame.top (original i)=tops i :=
  ProductBlockFrame.ofGenerators_top_generator points row62Generators tops preserves i

theorem pure_cycle : ∀ x : Fin 3 × Fin 4,
    points.symm (row62Generators 1 (points x))=(finRotate 3 x.1,x.2) := by decide +kernel
theorem pure_swap : ∀ x : Fin 3 × Fin 4,
    points.symm (row62Generators 2 (points x))=(Equiv.swap 0 1 x.1,x.2) := by decide +kernel

theorem top_surjective : Function.Surjective frame.top := by
  have hc : Subgroup.closure ({finRotate 3,Equiv.swap (0 : Fin 3) 1} :
      Set (Equiv.Perm (Fin 3)))=⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate
      support_finRotate (0 : Fin 3)
  have hle : Subgroup.closure ({finRotate 3,Equiv.swap (0 : Fin 3) 1} :
      Set (Equiv.Perm (Fin 3)))≤frame.top.range := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨original 1,generator_top 1⟩
    · have he : p=Equiv.swap (0 : Fin 3) 1 := Set.mem_singleton_iff.mp hp
      subst p
      exact ⟨original 2,generator_top 2⟩
  rw [hc] at hle
  exact fun p => hle (Subgroup.mem_top p)
end SymmetricSubgroupAsymptotics.Row62OriginalQuartetFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row67OriginalQuartetFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue

def points : Fin 3 × Fin 4 ≃ Fin 12 where
  toFun x := (#[0,3,6,9,4,7,10,1,8,11,2,5] : Array (Fin 12))[4*x.1.val+x.2.val]!
  invFun x := (#[(0,0),(1,3),(2,2),(0,1),(1,0),(2,3),
    (0,2),(1,1),(2,0),(0,3),(1,2),(2,1)] : Array (Fin 3 × Fin 4))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def tops : Fin 4 → Equiv.Perm (Fin 3) := ![1,1,finRotate 3,Equiv.swap 0 1]
private theorem preserves : ∀ (i : Fin 4) (x : Fin 3 × Fin 4),
    (points.symm (row67Generators i (points x))).1=tops i x.1 := by decide +kernel

def frame : ProductBlockFrame Row67Top (Fin 3) (Fin 4) :=
  ProductBlockFrame.ofGenerators points row67Generators tops preserves

def original : Fin 4 → Row67Top := closureGenerators row67Generators

theorem generator_top (i : Fin 4) : frame.top (original i)=tops i :=
  ProductBlockFrame.ofGenerators_top_generator points row67Generators tops preserves i

theorem pure_cycle : ∀ x : Fin 3 × Fin 4,
    points.symm (row67Generators 2 (points x))=(finRotate 3 x.1,x.2) := by decide +kernel
theorem pure_swap : ∀ x : Fin 3 × Fin 4,
    points.symm (row67Generators 3 (points x))=(Equiv.swap 0 1 x.1,x.2) := by decide +kernel

theorem top_surjective : Function.Surjective frame.top := by
  have hc : Subgroup.closure ({finRotate 3,Equiv.swap (0 : Fin 3) 1} :
      Set (Equiv.Perm (Fin 3)))=⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate
      support_finRotate (0 : Fin 3)
  have hle : Subgroup.closure ({finRotate 3,Equiv.swap (0 : Fin 3) 1} :
      Set (Equiv.Perm (Fin 3)))≤frame.top.range := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨original 2,generator_top 2⟩
    · have he : p=Equiv.swap (0 : Fin 3) 1 := Set.mem_singleton_iff.mp hp
      subst p
      exact ⟨original 3,generator_top 3⟩
  rw [hc] at hle
  exact fun p => hle (Subgroup.mem_top p)
end SymmetricSubgroupAsymptotics.Row67OriginalQuartetFrame

end

end
