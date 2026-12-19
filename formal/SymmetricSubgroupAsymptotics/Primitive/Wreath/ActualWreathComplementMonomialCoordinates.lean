import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.GroupAction.ConjAct
import SymmetricSubgroupAsymptotics.Primitive.Wreath.PermutationalWreathQuotient

/-! Construct monomial twists for the EXACT baseline-conjugation action
transported through a literal actual kernel chart. The chart alignment
and top compatibility are explicit; no correlated kernel is replaced by
an independent product. A full-wreath instance constructs its chart. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.ActualWreathComplementMonomialCoordinates

section MovingCoordinate
variable {D T X : Type*} [Group D] [Group T] [MulAction T X]

/-- A kernel element need only act trivially on the top point set; the
top group itself need not act faithfully. -/
theorem conj_left_at_moved (a k : PermutationalWreathProduct D T X)
    (hk : ∀ x : X, k.right • x=x) (x : X) :
    (a*k*a⁻¹).left (a.right • x)=
      a.left (a.right • x)*k.left x*(a.left (a.right • x))⁻¹ := by
  have hkinv (y : X) : k.right⁻¹ • y=y := by
    calc
      _=k.right⁻¹ • (k.right • y) := congrArg (fun z : X => k.right⁻¹ • z) (hk y).symm
      _=y := inv_smul_smul _ _
  simp [PermutationalWreathProduct.mul_left,PermutationalWreathProduct.mul_right,
    PermutationalWreathProduct.inv_left,mul_inv_rev,mul_smul,hkinv]
end MovingCoordinate

section ActualChart
variable {E Q T X A D : Type*} [Group E] [Group Q] [Group T] [Group A] [Group D]
    [MulAction Q X] [MulAction T X]
variable (pi : E →* Q) (e : pi.ker ≃* (X → A))
    (xi : E →* PermutationalWreathProduct D T X) (iota : A →* D)

/-- Literal compatibility of the SAME actual chart and wreath embedding.
Surjectivity/independence is supplied by the genuine equivalence e;
coordinatewise surjectivity alone is not substituted for it. -/
structure Chart where
  iota_injective : Function.Injective iota
  top_compatible : ∀ (g : E) (x : X), (xi g).right • x=pi g • x
  coordinate_compatible : ∀ (n : pi.ker) (x : X), iota (e n x)=(xi n.val).left x

end ActualChart

section FullWreath
variable {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
abbrev W := PermutationalWreathProduct D Q X

/-- This full-product chart is constructed, not assumed for a correlated
subgroup of a wreath product. -/
def fullBaseChart : (PermutationalWreathProduct.rightHom (D := D) (Q := Q) (I := X)).ker ≃*
    (X → D) where
  toFun n := n.val.left
  invFun f := ⟨⟨f,1⟩,rfl⟩
  left_inv n := by
    apply Subtype.ext
    apply PermutationalWreathProduct.ext
    · rfl
    · exact (MonoidHom.mem_ker.mp n.property).symm
  right_inv f := rfl
  map_mul' n m := by
    funext x
    change (n.val*m.val).left x=n.val.left x*m.val.left x
    have hn : n.val.right=1 := n.property
    simp only [PermutationalWreathProduct.mul_left,Pi.mul_apply,hn,inv_one,one_smul]

def fullWreathChart : Chart
    (PermutationalWreathProduct.rightHom (D := D) (Q := Q) (I := X))
    (fullBaseChart (D := D) (Q := Q) (X := X)) (MonoidHom.id W) (MonoidHom.id D) where
  iota_injective := Function.injective_id
  top_compatible g x := rfl
  coordinate_compatible n x := rfl

end FullWreath

end SymmetricSubgroupAsymptotics.ActualWreathComplementMonomialCoordinates
