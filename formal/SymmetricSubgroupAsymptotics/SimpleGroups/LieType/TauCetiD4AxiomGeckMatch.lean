import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiAxiomNormTwoRootLabels
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityD4NormTwo
import CFSG.Adapters.TauCetiExceptional.GeckAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeD4RootExpansion

/-! Literal D4 root matching. The source Bourbaki fork has centre 1;
Axiom's D4 fork has centre 2. Every coordinate is reindexed by the pinned
swap (1,2), rather than comparing groups by their Dynkin names. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators Matrix
namespace SymmetricSubgroupAsymptotics.TauCetiD4AxiomGeckMatch
open TauCeti CFSG.Blueprint.Chevalley CFSG.TauCetiBridge
open CFSGIntegerMatrixPairing CFSGNormTwoRootPairing CFSGTrialityD4NormTwo

/-- The same node permutation already proved compatible with native triality. -/
abbrev node : Fin 4 ≃ Fin Tag.D4.rank := Equiv.swap (1 : Fin 4) 2

def valid : (DynkinType.D 4).Valid := DynkinType.valid_D.mpr (by decide)

theorem cartan_eq (i j : Fin 4) :
    Tag.D4.cartan (node i) (node j) = CartanMatrix.D 4 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem tag_symmetric : Tag.D4.cartan.transpose = Tag.D4.cartan := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem tag_diagonal (i : Fin Tag.D4.rank) : Tag.D4.cartan i i = 2 := by
  fin_cases i <;> rfl

theorem tag_positive : (rationalMatrix Tag.D4.cartan).PosDef := by
  have he : rationalMatrix Tag.D4.cartan =
      (rationalMatrix (CartanMatrix.D 4)).submatrix node.symm node.symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  exact D4_positive_definite.submatrix node.symm.injective

theorem tag_offdiag (i j : Fin Tag.D4.rank) (hij : i ≠ j) :
    Tag.D4.cartan i j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide

/-- Symbolic four-coordinate Gram identity, with no root enumeration. -/
theorem norm_reindex (v : Fin 4 → ℤ) :
    integerPairing Tag.D4.cartan (fun a => v (node.symm a))
      (fun a => v (node.symm a)) = integerPairing (CartanMatrix.D 4) v v := by
  calc
    integerPairing Tag.D4.cartan (fun a => v (node.symm a))
        (fun a => v (node.symm a)) =
        ∑ a : Fin Tag.D4.rank, ∑ b : Fin Tag.D4.rank,
          v (node.symm a) * Tag.D4.cartan a b * v (node.symm b) :=
      Matrix.toBilin'_apply _ _ _
    _ = ∑ i : Fin 4, ∑ j : Fin 4, v i * CartanMatrix.D 4 i j * v j := by
      apply Fintype.sum_equiv node.symm _ _
      intro a
      apply Fintype.sum_equiv node.symm _ _
      intro b
      have hc : Tag.D4.cartan a b = CartanMatrix.D 4 (node.symm a) (node.symm b) := by
        simpa only [Equiv.apply_symm_apply] using cartan_eq (node.symm a) (node.symm b)
      exact congrArg (fun x : ℤ => v (node.symm a) * x * v (node.symm b)) hc
    _ = integerPairing (CartanMatrix.D 4) v v := (Matrix.toBilin'_apply _ _ _).symm

def rootsToOriginal (v : Roots Tag.D4.cartan) : Roots (CartanMatrix.D 4) :=
  ⟨fun i => v.val (node i), by
    have h := norm_reindex (fun i => v.val (node i))
    have h' : integerPairing (CartanMatrix.D 4) (fun i => v.val (node i))
        (fun i => v.val (node i)) = integerPairing Tag.D4.cartan v.val v.val := by
      simpa only [Equiv.apply_symm_apply] using h.symm
    exact h'.trans v.property⟩

theorem rootsToOriginal_injective : Function.Injective rootsToOriginal := by
  intro v w h
  apply Subtype.ext
  funext a
  have hi := congrFun (congrArg Subtype.val h) (node.symm a)
  simpa only [rootsToOriginal, Equiv.apply_symm_apply] using hi

instance tag_roots_finite : Finite (Roots Tag.D4.cartan) :=
  Finite.of_injective rootsToOriginal rootsToOriginal_injective

instance tag_roots_fintype : Fintype (Roots Tag.D4.cartan) := Fintype.ofFinite _

/-- Native simple-coroot coordinates, moved through the exact node relabel. -/
def coord (j : Fin 24) (a : Fin Tag.D4.rank) : ℤ :=
  (DynkinType.typeDSimplyConnectedRootDatum 4 (by decide)).coroot j (node.symm a)

theorem native_root_coordinates (j : Fin 24) (l : Fin 4) :
    (DynkinType.typeDSimplyConnectedRootDatum 4 (by decide)).root j l =
      ∑ k, coord j (node k) * CartanMatrix.D 4 k l := by
  have h := congrFun (TauCetiNativeD4RootExpansion.sum_smul_root
    (n := 4) (by decide) j) l
  simp only [coord, Equiv.symm_apply_apply]
  rw [DynkinType.coroot_typeDSimplyConnectedRootDatum]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    DynkinType.root_typeDSimpleIndex] using h.symm

theorem native_coroot_norm (j : Fin 24) :
    integerPairing Tag.D4.cartan (coord j) (coord j) = 2 := by
  let v : Fin 4 → ℤ := (DynkinType.typeDSimplyConnectedRootDatum 4 (by decide)).coroot j
  have hpair : integerPairing Tag.D4.cartan (coord j) (coord j) =
      integerPairing (CartanMatrix.D 4) v v := norm_reindex v
  apply hpair.trans
  have he : (CartanMatrix.D 4).mulVec v =
      (DynkinType.typeDSimplyConnectedRootDatum 4 (by decide)).root j := by
    funext l
    rw [native_root_coordinates]
    change (∑ k, CartanMatrix.D 4 l k * v k) =
      ∑ k, coord j (node k) * CartanMatrix.D 4 k l
    apply Finset.sum_congr rfl
    intro k _
    have hs := congrFun (congrFun (CartanMatrix.D_transpose 4) k) l
    change CartanMatrix.D 4 l k = CartanMatrix.D 4 k l at hs
    simp only [coord, Equiv.symm_apply_apply, hs, v, mul_comm]
  change (CartanMatrix.D 4).toBilin' v v = 2
  rw [Matrix.toBilin'_apply', he, dotProduct_comm]
  exact (DynkinType.typeDSimplyConnectedRootDatum 4 (by decide)).root_coroot_two j

theorem native_coroot_isRoot (j : Fin 24) : IsRoot .D4 (coord j) := by
  letI : DecidableEq (Roots Tag.D4.cartan) := Classical.decEq _
  exact (TauCetiAxiomNormTwoRootLabels.native_iff_norm .D4 tag_symmetric tag_diagonal
    tag_positive tag_offdiag (coord j)).mpr (native_coroot_norm j)

def rootData : GeckRoots.RootData .D4 (.D 4) valid where
  node := node
  coord := coord
  root_eq := native_root_coordinates
  isRoot := native_coroot_isRoot
  card := rfl
  cartan i j := (cartan_eq j i).trans
    (congrFun (congrFun (CartanMatrix.D_transpose 4) i) j)

def geckMatch : GeckMatch .D4 (.D 4) valid := rootData.toGeckMatch

end SymmetricSubgroupAsymptotics.TauCetiD4AxiomGeckMatch
