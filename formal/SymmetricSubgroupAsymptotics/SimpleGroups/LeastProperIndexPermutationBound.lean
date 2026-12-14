import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawSimpleIndex
import Mathlib.GroupTheory.Index

/-! A faithful nontrivial finite permutation representation supplies an
actual proper point stabilizer. Transitivity, simplicity, finite order,
and a tabulated minimal index are unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LeastProperIndexPermutationBound
open PrimitiveSocleRawStructure

theorem le_degree {G : Type} [Group G] [Nontrivial G]
    (d : ℕ) (rho : G →* Equiv.Perm (Fin d)) (hinj : Function.Injective rho)
    (ell : ℕ) (hell : LeastProperIndex G ell) : ell ≤ d := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hperm : rho g ≠ 1 := by
    intro h
    exact hg (hinj (h.trans rho.map_one.symm))
  obtain ⟨i, hi⟩ : ∃ i : Fin d, rho g i ≠ i := by
    by_contra h
    apply hperm
    apply Equiv.ext
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  letI : MulAction G (Fin d) := MulAction.compHom (Fin d) rho
  let H := MulAction.stabilizer G i
  have hH : H ≠ ⊤ := by
    intro ht
    have hmem : g ∈ H := by rw [ht]; trivial
    exact hi hmem
  have hindex : H.index ≤ d := by
    simpa only [Nat.card_fin] using
      (MulAction.index_stabilizer G i).trans_le (Set.ncard_le_card _)
  exact (hell.2 H hH).trans hindex

end SymmetricSubgroupAsymptotics.LeastProperIndexPermutationBound
