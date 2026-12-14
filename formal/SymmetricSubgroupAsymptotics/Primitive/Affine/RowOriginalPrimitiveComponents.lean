import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalBlockFrame
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveReferencePairWitness
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row220OriginalBlockFrame

def fibreTransport : Equiv.Perm (Fin 6) where
  toFun := ![5,0,4,3,2,1]
  invFun := ![1,5,4,3,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem swap_zero : ∀ x : Fin 6,
    (originalGenerator 3 : Equiv.Perm (Fin 12)) (pointFrame (0,x)) =
      pointFrame (1,fibreTransport x) := by decide +kernel
private theorem swap_one_inverse : ∀ x : Fin 6,
    ((originalGenerator 3)⁻¹ : Equiv.Perm (Fin 12)) (pointFrame (1,x)) =
      pointFrame (0,fibreTransport.symm x) := by decide +kernel

private theorem kernel_action (k : blockFrame.top.ker) (i : Fin 2) (x : Fin 6) :
    ((k.1 : Original) : Equiv.Perm (Fin 12)) (pointFrame (i,x)) =
      pointFrame (i,blockFrame.kernelCoordinate i k x) := by
  apply pointFrame.symm.injective
  rw [pointFrame.symm_apply_apply]
  apply Prod.ext
  · have h := blockFrame.intertwine k.1 (i,x)
    rw [k.2] at h
    exact h
  · rfl

def conjugatedKernel (k : blockFrame.top.ker) : blockFrame.top.ker :=
  ⟨originalGenerator 3 * k.1 * (originalGenerator 3)⁻¹,by
    change blockFrame.top (originalGenerator 3 * k.1 * (originalGenerator 3)⁻¹) = 1
    rw [map_mul,map_mul,map_inv,k.2,mul_one,mul_inv_cancel]⟩

private theorem conjugated_coordinate (k : blockFrame.top.ker) (x : Fin 6) :
    blockFrame.kernelCoordinate 1 (conjugatedKernel k) x =
      fibreTransport (blockFrame.kernelCoordinate 0 k (fibreTransport.symm x)) := by
  change (pointFrame.symm ((originalGenerator 3 : Equiv.Perm (Fin 12))
    (((k.1 : Original) : Equiv.Perm (Fin 12))
      (((originalGenerator 3)⁻¹ : Equiv.Perm (Fin 12)) (pointFrame (1,x)))))).2 = _
  rw [swap_one_inverse,kernel_action,swap_zero,pointFrame.symm_apply_apply]

theorem component_one_two_pretransitive :
    MulAction.IsMultiplyPretransitive (Component 1) (Fin 6) 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g,hg0,hg1⟩ := MulAction.is_two_pretransitive_iff.mp
    component_zero_two_pretransitive
    (show fibreTransport.symm a ≠ fibreTransport.symm b from fun h => hab (fibreTransport.symm.injective h))
    (show fibreTransport.symm c ≠ fibreTransport.symm d from fun h => hcd (fibreTransport.symm.injective h))
  obtain ⟨k,hk⟩ := g.2
  refine ⟨(blockFrame.kernelCoordinate 1).rangeRestrict (conjugatedKernel k),?_,?_⟩
  · change blockFrame.kernelCoordinate 1 (conjugatedKernel k) a = c
    rw [conjugated_coordinate,hk]
    exact (congrArg fibreTransport hg0).trans (fibreTransport.apply_symm_apply c)
  · change blockFrame.kernelCoordinate 1 (conjugatedKernel k) b = d
    rw [conjugated_coordinate,hk]
    exact (congrArg fibreTransport hg1).trans (fibreTransport.apply_symm_apply d)

instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) := by
  fin_cases s
  · exact MulAction.isPreprimitive_of_is_two_pretransitive component_zero_two_pretransitive
  · exact MulAction.isPreprimitive_of_is_two_pretransitive component_one_two_pretransitive

end SymmetricSubgroupAsymptotics.Row220OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row269OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 6 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2,
    (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹]
def signedTop : Fin 6 → Equiv.Perm (Fin 2) := ![1,1,swap,1,1,swap⁻¹]
private theorem top_signed (j : Fin 6) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 6) :=
  ((((#[#[#[[], [], [2, 1, 5, 2, 3, 5, 2, 3, 5, 2, 1, 5], [2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5], [2, 1, 5, 2, 0, 5, 2, 1, 5]], #[[2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5], [], [2, 0, 5], [2, 0, 5, 2, 1, 5, 2, 3, 5, 2, 3, 5, 2, 1, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 3, 5]], #[[2, 3, 5, 2, 3, 5, 2, 1, 5, 2, 0, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5], [], [2, 0, 5, 2, 0, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 3, 5, 2, 3, 5, 2, 1, 5], [2, 0, 5, 2, 1, 5, 2, 3, 5]], #[[2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 3, 5], [2, 3, 5, 2, 1, 5, 2, 0, 5], [2, 3, 5, 2, 3, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5], [], [2, 3, 5, 2, 3, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 3, 5]], #[[2, 3, 5], [2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5], [2, 3, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5, 2, 1, 5], [], [2, 3, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5]], #[[2, 0, 5, 2, 1, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5], [2, 3, 5, 2, 3, 5, 2, 1, 5], [2, 3, 5, 2, 1, 5], [2, 1, 5], []]], #[#[[], [], [0, 0, 1, 0, 0, 1], [0, 0, 1], [1, 3, 3], [0, 1, 0, 0, 1, 3]], #[[1, 3, 3, 1, 0, 0, 1], [], [0], [3, 3, 1, 0, 0, 1], [1, 3, 3, 1], [3, 3, 1]], #[[3, 1], [3, 3, 1, 0, 0, 1, 3], [], [0, 0], [0, 1, 3, 3, 1], [3, 1, 0, 0, 1]], #[[1, 0, 0, 1], [1], [3, 1, 0, 0, 1, 3], [], [3, 1, 0, 1, 3], [3, 3]], #[[0, 0, 1, 3], [3, 1, 0, 1], [1, 0, 1], [1, 3], [], [0, 1, 3]], #[[3], [0, 1, 0, 0, 1], [0, 1], [1, 0, 0, 1, 3], [1, 0, 1, 3], []]]] : Array (Array (Array (List (Fin 6)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row269OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row278OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 6 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹]
def signedTop : Fin 6 → Equiv.Perm (Fin 2) := ![1, 1, swap, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 6) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 6) :=
  ((((#[#[#[[], [], [2, 3, 5], [2, 0, 5, 2, 0, 5], [2, 0, 5], [2, 3, 5, 2, 3, 5]], #[[2, 3, 5, 1, 2, 3, 5, 1], [], [1, 2, 0, 5, 1], [1, 2, 0, 5, 1, 2, 3, 5], [2, 0, 5, 2, 0, 5, 1], [2, 0, 5, 1, 2, 0, 5, 2, 0, 5, 1]], #[[2, 0, 5, 1, 2, 3, 5, 2, 3, 5], [2, 0, 5, 1], [], [1, 2, 0, 5, 2, 0, 5, 1], [2, 0, 5, 1, 2, 3, 5], [2, 0, 5, 1, 2, 0, 5]], #[[2, 0, 5, 1, 2, 3, 5, 1], [2, 3, 5, 1, 2, 0, 5, 2, 0, 5], [2, 3, 5, 1, 2, 3, 5], [], [2, 3, 5, 1, 2, 0, 5], [2, 3, 5, 1]], #[[1, 2, 3, 5, 1], [2, 0, 5, 1, 2, 0, 5, 1], [1, 2, 3, 5, 1, 2, 0, 5, 2, 0, 5], [2, 3, 5, 2, 3, 5, 1], [], [2, 3, 5, 2, 3, 5, 1, 2, 3, 5]], #[[1, 2, 3, 5, 2, 3, 5], [1, 2, 3, 5], [1], [1, 2, 0, 5], [1, 2, 0, 5, 2, 0, 5], []]], #[#[[], [], [0, 0, 1, 0, 1], [1, 0], [1, 0, 1, 0], [3, 1]], #[[1], [], [0], [3, 3, 1, 0, 1], [1, 3, 1], [0, 1, 0]], #[[0, 0, 1, 0], [0, 1], [], [0, 0], [1, 3, 3], [3, 1, 0, 1]], #[[1, 0, 1], [3, 3, 1, 0], [1, 0, 0], [], [0, 1, 3, 3], [3, 3]], #[[3, 1, 3], [1, 3], [0, 1, 3], [1, 3, 1, 0], [], [3, 3, 1, 3]], #[[3], [0, 1, 0, 1], [3, 1, 0], [3, 3, 1], [3, 1, 0, 1, 0], []]]] : Array (Array (Array (List (Fin 6)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row278OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row279OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 6 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹]
def signedTop : Fin 6 → Equiv.Perm (Fin 2) := ![1, 1, swap, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 6) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 6) :=
  ((((#[#[#[[], [], [1, 2, 3, 5, 1], [1, 2, 0, 5, 2, 0, 5, 1], [1, 2, 0, 5, 1], [1, 2, 3, 5, 2, 3, 5, 1]], #[[2, 3, 5, 1, 2, 0, 5], [], [2, 0, 5], [2, 0, 5, 1, 2, 3, 5, 1], [1, 2, 0, 5, 2, 0, 5], [2, 3, 5, 2, 3, 5, 1, 2, 3, 5]], #[[2, 0, 5, 1, 2, 0, 5, 2, 0, 5], [1, 2, 0, 5], [], [2, 0, 5, 2, 0, 5], [1, 2, 0, 5, 1, 2, 3, 5, 1], [2, 3, 5, 1, 2, 3, 5]], #[[1, 2, 0, 5, 1, 2, 3, 5], [2, 0, 5, 2, 0, 5, 1, 2, 0, 5, 2, 0, 5], [2, 0, 5, 1, 2, 0, 5], [], [2, 3, 5, 2, 3, 5], [1, 2, 3, 5]], #[[2, 3, 5], [2, 3, 5, 1, 2, 3, 5, 1], [2, 3, 5, 1, 2, 0, 5, 2, 0, 5, 1], [1, 2, 3, 5, 2, 3, 5], [], [2, 0, 5, 1, 2, 3, 5]], #[[2, 3, 5, 2, 3, 5, 1], [2, 3, 5, 1], [1], [2, 0, 5, 1], [2, 0, 5, 2, 0, 5, 1], []]], #[#[[], [], [0, 0, 1, 0, 1], [1, 0], [1, 0, 1, 0], [3, 1]], #[[1], [], [0], [3, 3, 1, 0, 1], [1, 3, 1], [0, 1, 0]], #[[0, 0, 1, 0], [0, 1], [], [0, 0], [1, 3, 3], [3, 1, 0, 1]], #[[1, 0, 1], [3, 3, 1, 0], [1, 0, 0], [], [0, 1, 3, 3], [3, 3]], #[[3, 1, 3], [1, 3], [0, 1, 3], [1, 3, 1, 0], [], [3, 3, 1, 3]], #[[3], [0, 1, 0, 1], [3, 1, 0], [3, 3, 1], [3, 1, 0, 1, 0], []]]] : Array (Array (Array (List (Fin 6)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row279OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row288OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 6 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹]
def signedTop : Fin 6 → Equiv.Perm (Fin 2) := ![1, 1, swap, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 6) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 6) :=
  ((((#[#[#[[], [], [2, 1, 5, 2, 3, 5, 2, 1, 5], [2, 3, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5, 2, 1, 5], [2, 1, 5, 2, 3, 5, 2, 3, 5, 2, 1, 5]], #[[2, 3, 5, 2, 1, 5, 2, 0, 5], [], [2, 0, 5], [2, 0, 5, 2, 1, 5, 2, 3, 5, 2, 1, 5], [2, 1, 5, 2, 0, 5, 2, 0, 5], [2, 3, 5, 2, 3, 5, 2, 1, 5, 2, 3, 5]], #[[2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5], [], [2, 0, 5, 2, 0, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 3, 5, 2, 1, 5], [2, 3, 5, 2, 1, 5, 2, 3, 5]], #[[2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 3, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5], [2, 0, 5, 2, 1, 5, 2, 0, 5], [], [2, 3, 5, 2, 3, 5], [2, 1, 5, 2, 3, 5]], #[[2, 3, 5], [2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 3, 5, 2, 3, 5, 2, 1, 5, 2, 0, 5, 2, 0, 5], [2, 1, 5, 2, 3, 5, 2, 3, 5], [], [2, 0, 5, 2, 1, 5, 2, 3, 5]], #[[2, 3, 5, 2, 3, 5, 2, 1, 5], [2, 3, 5, 2, 1, 5], [2, 1, 5], [2, 0, 5, 2, 1, 5], [2, 0, 5, 2, 0, 5, 2, 1, 5], []]], #[#[[], [], [0, 0, 1, 0, 1], [1, 0], [1, 0, 1, 0], [3, 1]], #[[1], [], [0], [3, 3, 1, 0, 1], [1, 3, 1], [0, 1, 0]], #[[0, 0, 1, 0], [0, 1], [], [0, 0], [1, 3, 3], [3, 1, 0, 1]], #[[1, 0, 1], [3, 3, 1, 0], [1, 0, 0], [], [0, 1, 3, 3], [3, 3]], #[[3, 1, 3], [1, 3], [0, 1, 3], [1, 3, 1, 0], [], [3, 3, 1, 3]], #[[3], [0, 1, 0, 1], [3, 1, 0], [3, 3, 1], [3, 1, 0, 1, 0], []]]] : Array (Array (Array (List (Fin 6)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row288OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row296OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 6 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹]
def signedTop : Fin 6 → Equiv.Perm (Fin 2) := ![1, 1, swap, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 6) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 6) :=
  ((((#[#[#[[], [], [2, 1, 5], [2, 1, 5, 2, 1, 5], [2, 4, 5, 2, 4, 5], [2, 4, 5]], #[[2, 0, 5, 2, 1, 5], [], [2, 0, 5], [2, 3, 5, 2, 1, 5, 2, 0, 5], [2, 4, 5, 2, 3, 5, 2, 4, 5], [2, 0, 5, 2, 4, 5]], #[[2, 3, 5], [2, 3, 5, 2, 1, 5], [], [2, 1, 5, 2, 0, 5], [2, 3, 5, 2, 4, 5, 2, 4, 5], [2, 3, 5, 2, 4, 5]], #[[2, 1, 5, 2, 3, 5], [2, 0, 5, 2, 1, 5, 2, 3, 5], [2, 1, 5, 2, 3, 5, 2, 1, 5], [], [2, 1, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 3, 5, 2, 4, 5, 2, 4, 5]], #[[2, 1, 5, 2, 1, 5, 2, 3, 5], [2, 4, 5, 2, 0, 5, 2, 4, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 3, 5], [2, 1, 5, 2, 1, 5, 2, 3, 5, 2, 1, 5], [], [2, 4, 5, 2, 4, 5, 2, 0, 5]], #[[2, 3, 5, 2, 4, 5, 2, 0, 5], [2, 4, 5, 2, 0, 5], [2, 0, 5, 2, 4, 5, 2, 0, 5], [2, 4, 5, 2, 4, 5, 2, 3, 5, 2, 4, 5], [2, 4, 5, 2, 0, 5, 2, 4, 5], []]], #[#[[], [], [3, 1], [0, 1, 0, 1], [0, 4, 3], [4, 0]], #[[0, 4, 0], [], [1], [1, 3, 1], [3, 4, 3], [0]], #[[0, 1, 0], [3, 1, 0], [], [1, 1], [1, 1, 3, 1], [1, 0]], #[[4, 0, 4], [1, 0, 1, 0], [1, 3, 1, 0], [], [4, 4], [1, 1, 0]], #[[4], [0, 4], [1, 1, 0, 1, 0], [4, 0, 4, 3], [], [3, 4]], #[[3], [1, 3], [0, 1], [1, 0, 1], [4, 3], []]]] : Array (Array (Array (List (Fin 6)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row296OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row297OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 8 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, originalGenerator 3, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹, (originalGenerator 3)⁻¹]
def signedTop : Fin 8 → Equiv.Perm (Fin 2) := ![1, 1, 1, swap, 1, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 8) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 8) :=
  ((((#[#[#[[], [], [3, 0, 7], [3, 0, 7, 3, 0, 7], [3, 4, 7, 3, 4, 7], [3, 4, 7]], #[[2], [], [3, 1, 7], [2, 3, 0, 7, 3, 0, 7], [2, 3, 4, 7, 3, 4, 7], [2, 3, 4, 7]], #[[3, 5, 7], [3, 1, 7, 2], [], [3, 0, 7, 3, 1, 7], [3, 5, 7, 3, 4, 7, 3, 4, 7], [3, 5, 7, 3, 4, 7]], #[[3, 0, 7, 3, 5, 7], [3, 0, 7, 3, 5, 7, 3, 4, 7], [3, 0, 7, 3, 1, 7, 2], [], [3, 0, 7, 3, 0, 7, 3, 1, 7], [3, 0, 7, 3, 5, 7, 3, 4, 7, 3, 4, 7]], #[[3, 4, 7, 3, 4, 7, 2], [2, 3, 4, 7, 3, 4, 7, 2], [3, 5, 7, 3, 4, 7, 3, 4, 7, 2], [3, 0, 7, 3, 0, 7, 3, 1, 7, 2], [], [3, 4, 7, 3, 4, 7, 3, 1, 7]], #[[3, 4, 7, 2], [3, 4, 7, 3, 1, 7], [3, 5, 7, 3, 4, 7, 2], [3, 4, 7, 2, 3, 4, 7, 3, 4, 7], [3, 4, 7, 2, 3, 4, 7], []]], #[#[[], [], [5, 0], [1, 0, 1, 0], [4, 2, 1], [4, 1]], #[[2, 1], [], [0], [0, 5, 0], [5, 4, 5], [1]], #[[1, 0, 1], [5, 0, 1], [], [0, 0], [0, 0, 5, 0], [0, 1]], #[[4, 1, 4], [5, 0, 0, 1], [0, 5, 0, 1], [], [4, 4], [0, 0, 1]], #[[4], [1, 4], [4, 1, 0, 1, 0], [4, 4, 2, 1], [], [2, 4]], #[[5], [2], [1, 0], [0, 1, 0], [4, 5], []]]] : Array (Array (Array (List (Fin 8)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row297OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row298OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 8 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, originalGenerator 3, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹, (originalGenerator 3)⁻¹]
def signedTop : Fin 8 → Equiv.Perm (Fin 2) := ![1, 1, 1, swap, 1, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 8) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 8) :=
  ((((#[#[#[[], [], [3, 0, 7, 2], [2, 3, 1, 7, 3, 4, 7], [3, 5, 7, 3, 4, 7, 3, 5, 7, 2], [3, 5, 7, 3, 0, 7]], #[[2], [], [3, 4, 7], [3, 1, 7, 3, 4, 7], [3, 5, 7, 3, 5, 7, 2], [3, 5, 7, 2]], #[[3, 0, 7], [3, 1, 7], [], [3, 1, 7, 3, 0, 7, 2], [3, 4, 7, 3, 5, 7, 3, 5, 7, 2], [3, 4, 7, 3, 5, 7, 2]], #[[3, 4, 7, 3, 1, 7, 3, 0, 7], [3, 1, 7, 3, 1, 7], [3, 1, 7, 3, 0, 7], [], [3, 1, 7, 3, 1, 7, 3, 0, 7, 2], [3, 5, 7, 3, 5, 7, 3, 4, 7, 3, 5, 7]], #[[3, 5, 7, 3, 4, 7, 3, 5, 7], [3, 5, 7, 3, 5, 7], [3, 4, 7, 3, 5, 7, 3, 5, 7], [3, 1, 7, 3, 1, 7, 3, 0, 7], [], [3, 5, 7, 2, 3, 5, 7]], #[[2, 3, 5, 7], [3, 5, 7], [3, 4, 7, 3, 5, 7], [3, 1, 7, 3, 4, 7, 3, 5, 7, 3, 5, 7], [3, 5, 7, 3, 5, 7, 3, 0, 7], []]], #[#[[], [], [4, 1], [0, 1, 0, 1], [5, 2, 0], [5, 0]], #[[2, 0], [], [1], [1, 4, 1], [4, 5, 4], [0]], #[[0, 1, 0], [4, 1, 0], [], [1, 1], [1, 1, 4, 1], [1, 0]], #[[5, 0, 5], [1, 0, 1, 0], [1, 4, 1, 0], [], [5, 5], [1, 1, 0]], #[[5], [0, 5], [1, 1, 0, 1, 0], [5, 5, 2, 0], [], [2, 5]], #[[4], [2], [0, 1], [1, 0, 1], [5, 4], []]]] : Array (Array (Array (List (Fin 8)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row298OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row299OriginalBlockFrame
/- Fixed selected original-coordinate witnesses; no group or normal census. -/
def signedGenerator : Fin 6 → Original :=
  ![originalGenerator 0, originalGenerator 1, originalGenerator 2, (originalGenerator 0)⁻¹, (originalGenerator 1)⁻¹, (originalGenerator 2)⁻¹]
def signedTop : Fin 6 → Equiv.Perm (Fin 2) := ![1, 1, swap, 1, 1, swap⁻¹]
private theorem top_signed (j : Fin 6) : blockFrame.top (signedGenerator j) = signedTop j := by
  fin_cases j <;> simp [signedGenerator, signedTop, map_inv, top_generator, tops]
def pairWord (s : Fin 2) (x y : Fin 6) : List (Fin 6) :=
  ((((#[#[#[[], [], [2, 0, 5, 2, 1, 5], [2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5], [2, 4, 5, 2, 0, 5, 2, 4, 5, 2, 0, 5], [2, 4, 5, 2, 0, 5]], #[[2, 0, 5], [], [2, 1, 5], [2, 1, 5, 2, 0, 5, 2, 1, 5], [2, 0, 5, 2, 4, 5, 2, 0, 5, 2, 4, 5, 2, 0, 5], [2, 0, 5, 2, 4, 5, 2, 0, 5]], #[[2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5], [], [2, 1, 5, 2, 1, 5], [2, 1, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5], [2, 4, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5]], #[[2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 1, 5, 2, 0, 5], [], [2, 1, 5, 2, 1, 5, 2, 1, 5], [2, 4, 5, 2, 4, 5, 2, 0, 5, 2, 4, 5]], #[[2, 4, 5, 2, 0, 5, 2, 4, 5], [2, 0, 5, 2, 4, 5, 2, 0, 5, 2, 4, 5], [2, 1, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5], [2, 1, 5, 2, 1, 5, 2, 1, 5, 2, 0, 5], [], [2, 4, 5, 2, 4, 5]], #[[2, 4, 5], [2, 0, 5, 2, 4, 5], [2, 4, 5, 2, 0, 5, 2, 1, 5, 2, 0, 5, 2, 1, 5], [2, 4, 5, 2, 4, 5, 2, 0, 5, 2, 4, 5, 2, 0, 5], [2, 4, 5, 2, 4, 5, 2, 0, 5], []]], #[#[[], [], [1, 0], [1, 0, 1, 0], [0, 4, 0, 4], [0, 4]], #[[1, 0, 4], [], [1], [1, 1, 0], [1, 1, 0, 1, 0], [0, 1, 0, 4]], #[[1, 0, 1, 0, 4], [1, 1, 0, 4], [], [1, 1], [1, 1, 1, 0], [4, 0, 4, 4, 0]], #[[0, 4, 4, 0], [1, 1, 0, 1, 0, 4], [1, 1, 1, 0, 4], [], [1, 1, 1], [4, 4, 0]], #[[4, 0], [4, 0, 1, 0], [4, 0, 1, 0, 1, 0], [4, 4, 0, 4], [], [4, 4]], #[[4], [0], [0, 1, 0], [0, 1, 0, 1, 0], [4, 0, 4], []]]] : Array (Array (Array (List (Fin 6)))))[s.val]!)[x.val]!)[y.val]!)
private theorem word_top : ∀ (s : Fin 2) (x y : Fin 6),
    ((pairWord s x y).map signedTop).prod = 1 := by decide +kernel
def rawWitness (s : Fin 2) (x y : Fin 6) : Original :=
  ((pairWord s x y).map signedGenerator).prod
private theorem rawWitness_top (s : Fin 2) (x y : Fin 6) :
    blockFrame.top (rawWitness s x y) = 1 := by
  simpa only [rawWitness, map_list_prod, List.map_map, Function.comp_def, top_signed] using! word_top s x y
def kernelWitness (s : Fin 2) (x y : Fin 6) : blockFrame.top.ker :=
  ⟨rawWitness s x y, rawWitness_top s x y⟩
private theorem pair_points : ∀ (s : Fin 2) (x y : Fin 6), x ≠ y →
    blockFrame.kernelCoordinate s (kernelWitness s x y) 0 = x ∧
    blockFrame.kernelCoordinate s (kernelWitness s x y) 1 = y := by decide +kernel
abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range
theorem component_two_pretransitive (s : Fin 2) :
    MulAction.IsMultiplyPretransitive (Component s) (Fin 6) 2 := by
  apply two_pretransitive_of_reference_pair (0 : Fin 6) 1
  intro x y hxy
  exact ⟨(blockFrame.kernelCoordinate s).rangeRestrict (kernelWitness s x y), pair_points s x y hxy⟩
instance component_primitive (s : Fin 2) : MulAction.IsPreprimitive (Component s) (Fin 6) :=
  MulAction.isPreprimitive_of_is_two_pretransitive (component_two_pretransitive s)
end SymmetricSubgroupAsymptotics.Row299OriginalBlockFrame

end

end
