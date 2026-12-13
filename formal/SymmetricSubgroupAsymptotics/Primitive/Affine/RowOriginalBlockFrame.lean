import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalPrimitiveComponent
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveLiteralSubtupleNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveReferencePairWitness
import SymmetricSubgroupAsymptotics.GroupTheory.ProductBlockFrameKernelCoordinates
import SymmetricSubgroupAsymptotics.Primitive.Affine.SubdirectPureCoordinateCore
import SymmetricSubgroupAsymptotics.Primitive.Affine.IndexTwoSchreier
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row220OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
open PrimitiveAffineDegreeTwoTwelveLiteralSubtupleNaturalFamily
abbrev Original := Row220Top
abbrev pointFrame := Row182OriginalBlockKernel.pointFrame
abbrev swap := Row182OriginalBlockKernel.swap

def tops : Fin 4 → Equiv.Perm (Fin 2) := ![1,1,1,swap]
private theorem preserves : ∀ (j : Fin 4) (z : Fin 2 × Fin 6),
    (pointFrame.symm (row220Generators j (pointFrame z))).1 = tops j z.1 := by decide +kernel

def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row220Generators tops preserves

def originalGenerator : Fin 4 → Original := originalGeneratedGenerators row220Generators

theorem top_generator (j : Fin 4) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row220Generators tops preserves j

theorem top_surjective : Function.Surjective blockFrame.top := by
  intro q
  have h : q = 1 ∨ q = swap :=
    (show ∀ q : Equiv.Perm (Fin 2), q = 1 ∨ q = swap from by decide +kernel) q
  rcases h with rfl | rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨originalGenerator 3,top_generator 3⟩

abbrev inclusion : Row182OriginalBlockKernel.Original →* Original := row220Embedding.topMap

private theorem top_inclusion (g : Row182OriginalBlockKernel.Original) :
    blockFrame.top (inclusion g) = Row182OriginalBlockKernel.blockFrame.top g := by
  apply Equiv.ext
  intro i
  have h := blockFrame.intertwine (inclusion g) (i,0)
  have hsmall := Row182OriginalBlockKernel.blockFrame.intertwine g (i,0)
  exact h.symm.trans hsmall

def kernelInclusion : Row182OriginalBlockKernel.blockFrame.top.ker →* blockFrame.top.ker :=
  (inclusion.comp Row182OriginalBlockKernel.blockFrame.top.ker.subtype).codRestrict _
    (fun k => by
      change blockFrame.top (inclusion k.1) = 1
      rw [top_inclusion]
      exact k.2)

theorem coordinate_inclusion (s : Fin 2)
    (k : Row182OriginalBlockKernel.blockFrame.top.ker) :
    blockFrame.kernelCoordinate s (kernelInclusion k) =
      Row182OriginalBlockKernel.blockFrame.kernelCoordinate s k := by
  apply Equiv.ext
  intro x
  rfl

abbrev Component (s : Fin 2) := (blockFrame.kernelCoordinate s).range

theorem component_zero_two_pretransitive :
    MulAction.IsMultiplyPretransitive (Component 0) (Fin 6) 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g,hg0,hg1⟩ := MulAction.is_two_pretransitive_iff.mp
    Row182OriginalBlockKernel.component_two_pretransitive hab hcd
  obtain ⟨k,hk⟩ := g.2
  refine ⟨(blockFrame.kernelCoordinate 0).rangeRestrict (kernelInclusion k),?_,?_⟩
  · change blockFrame.kernelCoordinate 0 (kernelInclusion k) a = c
    rw [coordinate_inclusion,hk]
    exact hg0
  · change blockFrame.kernelCoordinate 0 (kernelInclusion k) b = d
    rw [coordinate_inclusion,hk]
    exact hg1

end SymmetricSubgroupAsymptotics.Row220OriginalBlockFrame

end

end

section

/-! Selected original row269 physical block frame and nontrivial pure
coordinate kernel. This is the full-product route, not the row182 graph
route. Primitive-component and simple-core/top receipts remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row269OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue

abbrev Original := Row269Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 3 → Equiv.Perm (Fin 2) := ![1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 3) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row269Generators j (pointFrame p))).1 = tops j p.1 := by
  decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row269Generators tops frame_checked
def originalGenerator : Fin 3 → Original := originalGeneratedGenerators row269Generators
theorem top_generator (j : Fin 3) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row269Generators tops frame_checked j

def pureKernel : blockFrame.top.ker :=
  ⟨originalGenerator 0, by
    change blockFrame.top (originalGenerator 0) = 1
    rw [top_generator]
    rfl⟩
theorem pure_left : blockFrame.kernelCoordinate 0 pureKernel = 1 := by
  apply Equiv.ext
  decide +kernel
theorem pure_right_ne : blockFrame.kernelCoordinate 1 pureKernel ≠ 1 := by
  decide +kernel

abbrev Left := (blockFrame.kernelCoordinate 0).range
abbrev Right := (blockFrame.kernelCoordinate 1).range
def leftRestriction : blockFrame.top.ker →* Left := (blockFrame.kernelCoordinate 0).rangeRestrict
def rightRestriction : blockFrame.top.ker →* Right := (blockFrame.kernelCoordinate 1).rangeRestrict
def pairMap : blockFrame.top.ker →* Left × Right := leftRestriction.prod rightRestriction
def pairImage : Subgroup (Left × Right) := pairMap.range

theorem pairMap_injective : Function.Injective pairMap := by
  intro x y h
  apply blockFrame.twoKernelMap_injective
  exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
    (congrArg Subtype.val (congrArg Prod.snd h))

theorem pairImage_right_surjective : ∀ r : Right, ∃ l : Left, (l,r) ∈ pairImage := by
  intro r
  obtain ⟨u,hu⟩ := (blockFrame.kernelCoordinate 1).rangeRestrict_surjective r
  refine ⟨leftRestriction u, u, ?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  · exact hu

instance rightPure_normal : (SubdirectPureCoordinateCore.rightPure pairImage).Normal :=
  SubdirectPureCoordinateCore.rightPure_normal pairImage pairImage_right_surjective

theorem selected_pure_mem : ((1 : Left),rightRestriction pureKernel) ∈ pairImage := by
  refine ⟨pureKernel, ?_⟩
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  exact pure_left

theorem rightPure_nontrivial : SubdirectPureCoordinateCore.rightPure pairImage ≠ ⊥ := by
  apply SubdirectPureCoordinateCore.rightPure_ne_bot pairImage
    (rightRestriction pureKernel) selected_pure_mem
  intro h
  exact pure_right_ne (congrArg Subtype.val h)

/-- A proved primitive-six socle containment receipt can now be applied
to the actual opposite pure kernel, without enumerating original normals. -/
theorem right_core_in_pairImage (S : Subgroup Right)
    (hcore : ∀ N : Subgroup Right, N.Normal → N ≠ ⊥ → S ≤ N) :
    ∀ s : Right, s ∈ S → ((1 : Left),s) ∈ pairImage :=
  hcore (SubdirectPureCoordinateCore.rightPure pairImage) rightPure_normal rightPure_nontrivial

end SymmetricSubgroupAsymptotics.Row269OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row278OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row278Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 3 → Equiv.Perm (Fin 2) := ![1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 3) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row278Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row278Generators tops frame_checked
def originalGenerator : Fin 3 → Original := originalGeneratedGenerators row278Generators
theorem top_generator (j : Fin 3) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row278Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row278OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row279OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row279Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 3 → Equiv.Perm (Fin 2) := ![1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 3) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row279Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row279Generators tops frame_checked
def originalGenerator : Fin 3 → Original := originalGeneratedGenerators row279Generators
theorem top_generator (j : Fin 3) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row279Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row279OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row288OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row288Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 3 → Equiv.Perm (Fin 2) := ![1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 3) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row288Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row288Generators tops frame_checked
def originalGenerator : Fin 3 → Original := originalGeneratedGenerators row288Generators
theorem top_generator (j : Fin 3) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row288Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row288OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row296OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row296Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 3 → Equiv.Perm (Fin 2) := ![1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 3) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row296Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row296Generators tops frame_checked
def originalGenerator : Fin 3 → Original := originalGeneratedGenerators row296Generators
theorem top_generator (j : Fin 3) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row296Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row296OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row297OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row297Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 4 → Equiv.Perm (Fin 2) := ![1, 1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 4) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row297Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row297Generators tops frame_checked
def originalGenerator : Fin 4 → Original := originalGeneratedGenerators row297Generators
theorem top_generator (j : Fin 4) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row297Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row297OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row298OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row298Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 4 → Equiv.Perm (Fin 2) := ![1, 1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 4) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row298Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row298Generators tops frame_checked
def originalGenerator : Fin 4 → Original := originalGeneratedGenerators row298Generators
theorem top_generator (j : Fin 4) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row298Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row298OriginalBlockFrame

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Row299OriginalBlockFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoTwelvePairFiniteCatalogue
abbrev Original := Row299Top
def pointFrame : Fin 2 × Fin 6 ≃ Fin 12 :=
  (Equiv.prodComm (Fin 2) (Fin 6)).trans finProdFinEquiv
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def tops : Fin 3 → Equiv.Perm (Fin 2) := ![1, 1, swap]
private theorem frame_checked : ∀ (j : Fin 3) (p : Fin 2 × Fin 6),
    (pointFrame.symm (row299Generators j (pointFrame p))).1 = tops j p.1 := by decide +kernel
def blockFrame : ProductBlockFrame Original (Fin 2) (Fin 6) :=
  ProductBlockFrame.ofGenerators pointFrame row299Generators tops frame_checked
def originalGenerator : Fin 3 → Original := originalGeneratedGenerators row299Generators
theorem top_generator (j : Fin 3) : blockFrame.top (originalGenerator j) = tops j :=
  ProductBlockFrame.ofGenerators_top_generator pointFrame row299Generators tops frame_checked j
end SymmetricSubgroupAsymptotics.Row299OriginalBlockFrame

end

end
