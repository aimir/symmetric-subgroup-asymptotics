import SymmetricSubgroupAsymptotics.TauCetiAxiomNormTwoRootLabels
import SymmetricSubgroupAsymptotics.CFSGExceptionalNormTwoBases
import CFSG.Adapters.TauCetiExceptional.GeckAssembly

/-! Actual E7 native Geck/Axiom root-point matching, using the SAME
uniform norm-two/reflection proof as E6. Pinned root/coroot identities
replace any finite root census or model-name identification. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.TauCetiE7AxiomGeckMatch
open TauCeti CFSG.Blueprint.Chevalley CFSG.TauCetiBridge
open CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGExceptionalCartanPositiveDefinite

theorem cartan_eq : Tag.E7.cartan = CartanMatrix.E 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem tag_symmetric : Tag.E7.cartan.transpose = Tag.E7.cartan := by
  rw [cartan_eq]
  exact CartanMatrix.E_transpose 7

private theorem tag_diagonal (i : Fin Tag.E7.rank) : Tag.E7.cartan i i = 2 := by
  rw [cartan_eq]
  exact CartanMatrix.E_diag 7 i

private theorem tag_positive : (rationalMatrix Tag.E7.cartan).PosDef := by
  rw [cartan_eq]
  exact E7_positive_definite

private theorem tag_offdiag (i j : Fin Tag.E7.rank) (hij : i ≠ j) :
    Tag.E7.cartan i j ≤ 0 := by
  rw [cartan_eq]
  exact CartanMatrix.E_off_diag_nonpos 7 i j hij

theorem native_coroot_isRoot (j : Fin 126) : IsRoot .E7 (DynkinType.e7Coroot j) := by
  letI : Finite (Roots Tag.E7.cartan) := by
    rw [cartan_eq]
    exact CFSGExceptionalNormTwoFinite.rootsE7_finite
  letI : Fintype (Roots Tag.E7.cartan) := Fintype.ofFinite _
  apply (TauCetiAxiomNormTwoRootLabels.native_iff_norm .E7 tag_symmetric tag_diagonal
    tag_positive tag_offdiag (DynkinType.e7Coroot j)).mpr
  rw [cartan_eq]
  have h := DynkinType.e7Root_dotProduct_coroot j
  rw [DynkinType.e7Root_eq_mulVec, dotProduct_comm] at h
  change (CartanMatrix.E 7).toBilin' (DynkinType.e7Coroot j)
    (DynkinType.e7Coroot j) = 2
  rw [Matrix.toBilin'_apply']
  exact h

theorem native_root_coordinates (j : Fin 126) (l : Fin 7) :
    (DynkinType.E7.simplyConnectedRootDatum DynkinType.valid_E7).root j l =
      ∑ k, DynkinType.e7Coroot j k * DynkinType.E7.cartanMatrix k l := by
  rw [DynkinType.simplyConnectedRootDatum_E7, DynkinType.e7SimplyConnectedRootDatum_root]
  change DynkinType.e7Root j l = _
  rw [DynkinType.e7Root_eq_mulVec]
  change (∑ k, CartanMatrix.E 7 l k * DynkinType.e7Coroot j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  change CartanMatrix.E 7 l k * DynkinType.e7Coroot j k =
    DynkinType.e7Coroot j k * CartanMatrix.E 7 k l
  have hs := congrFun (congrFun (CartanMatrix.E_transpose 7) k) l
  change CartanMatrix.E 7 l k = CartanMatrix.E 7 k l at hs
  rw [hs, mul_comm]

def rootData : GeckRoots.RootData .E7 .E7 DynkinType.valid_E7 where
  node := Equiv.refl _
  coord j := DynkinType.e7Coroot j
  root_eq := native_root_coordinates
  isRoot := native_coroot_isRoot
  card := rfl
  cartan i j := by
    change Tag.E7.cartan j i = CartanMatrix.E 7 i j
    rw [cartan_eq]
    exact congrFun (congrFun (CartanMatrix.E_transpose 7) i) j

/-- Exact native root points over every ring, before any projective
or classified finite-group comparison. -/
def geckMatch : GeckMatch .E7 .E7 DynkinType.valid_E7 := rootData.toGeckMatch

end SymmetricSubgroupAsymptotics.TauCetiE7AxiomGeckMatch
