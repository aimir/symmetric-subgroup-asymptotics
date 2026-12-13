import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiAxiomNormTwoRootLabels
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.CFSGExceptionalNormTwoBases
import CFSG.Adapters.TauCetiExceptional.GeckAssembly
section

/-! Actual E6 native Geck-to-Axiom root/operator matching, using the pinned
coroot coordinates and the proved norm-two/reflection-orbit equivalence.
No unknown root coordinate table or group recognition is an input. The
upstream GeckEntries theorem then supplies integral divided-power root
subgroup matching over EVERY commutative ring. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.TauCetiE6AxiomGeckMatch
open TauCeti CFSG.Blueprint.Chevalley CFSG.TauCetiBridge
open CFSGIntegerMatrixPairing CFSGNormTwoRootPairing
open CFSGExceptionalCartanPositiveDefinite

/-- Both actual definitions carry the same numbered integer Cartan table. -/
theorem cartan_eq : Tag.E6.cartan = CartanMatrix.E 6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem tag_symmetric : Tag.E6.cartan.transpose = Tag.E6.cartan := by
  rw [cartan_eq]
  exact CartanMatrix.E_transpose 6

private theorem tag_diagonal (i : Fin Tag.E6.rank) : Tag.E6.cartan i i = 2 := by
  rw [cartan_eq]
  exact CartanMatrix.E_diag 6 i

private theorem tag_positive : (rationalMatrix Tag.E6.cartan).PosDef := by
  rw [cartan_eq]
  exact E6_positive_definite

private theorem tag_offdiag (i j : Fin Tag.E6.rank) (hij : i ≠ j) :
    Tag.E6.cartan i j ≤ 0 := by
  rw [cartan_eq]
  exact CartanMatrix.E_off_diag_nonpos 6 i j hij

/-- Each pinned native E6 coroot is a root of the ACTUAL Axiom reflection
presentation. No correspondence by diagram name is assumed. -/
theorem native_coroot_isRoot (j : Fin 72) : IsRoot .E6 (DynkinType.e6Coroot j) := by
  letI : Finite (Roots Tag.E6.cartan) := by
    rw [cartan_eq]
    exact CFSGExceptionalNormTwoFinite.rootsE6_finite
  letI : Fintype (Roots Tag.E6.cartan) := Fintype.ofFinite _
  apply (TauCetiAxiomNormTwoRootLabels.native_iff_norm .E6 tag_symmetric tag_diagonal
    tag_positive tag_offdiag (DynkinType.e6Coroot j)).mpr
  rw [cartan_eq]
  have h := DynkinType.e6Root_dotProduct_e6Coroot_self j
  rw [DynkinType.e6Root_eq_mulVec, dotProduct_comm] at h
  change (CartanMatrix.E 6).toBilin' (DynkinType.e6Coroot j)
    (DynkinType.e6Coroot j) = 2
  rw [Matrix.toBilin'_apply']
  exact h

/-- The native root datum root is precisely its pinned integer coroot
coordinate combination of the numbered Cartan rows. -/
theorem native_root_coordinates (j : Fin 72) (l : Fin 6) :
    (DynkinType.E6.simplyConnectedRootDatum DynkinType.valid_E6).root j l =
      ∑ k, DynkinType.e6Coroot j k * DynkinType.E6.cartanMatrix k l := by
  rw [DynkinType.simplyConnectedRootDatum_E6, DynkinType.e6SimplyConnectedRootDatum_root]
  change DynkinType.e6Root j l = _
  rw [DynkinType.e6Root_eq_mulVec]
  change (∑ k, CartanMatrix.E 6 l k * DynkinType.e6Coroot j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  change CartanMatrix.E 6 l k * DynkinType.e6Coroot j k =
    DynkinType.e6Coroot j k * CartanMatrix.E 6 k l
  have hs := congrFun (congrFun (CartanMatrix.E_transpose 6) k) l
  change CartanMatrix.E 6 l k = CartanMatrix.E 6 k l at hs
  rw [hs, mul_comm]

/-- The complete actual upstream root/operator matching data are
constructed from literal E6 definitions and proved norm-two roots. -/
def rootData : GeckRoots.RootData .E6 .E6 DynkinType.valid_E6 where
  node := Equiv.refl _
  coord j := DynkinType.e6Coroot j
  root_eq := native_root_coordinates
  isRoot := native_coroot_isRoot
  card := rfl
  cartan i j := by
    change Tag.E6.cartan j i = CartanMatrix.E 6 i j
    rw [cartan_eq]
    exact congrFun (congrFun (CartanMatrix.E_transpose 6) i) j

/-- Native root points match native Axiom xOp/yOp over arbitrary rings;
the integral divided-power comparison is upstream's proved theorem. -/
def geckMatch : GeckMatch .E6 .E6 DynkinType.valid_E6 := rootData.toGeckMatch

end SymmetricSubgroupAsymptotics.TauCetiE6AxiomGeckMatch

end

end

section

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

end

end
