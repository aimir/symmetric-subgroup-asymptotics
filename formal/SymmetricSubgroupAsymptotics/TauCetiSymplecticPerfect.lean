import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.TorusGeneration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.ChevalleyRelations
import Mathlib.GroupTheory.IsPerfect

/-! Perfectness of the actual classical symplectic group in rank at least3
and characteristic different from2. Uses actual matrix Chevalley relations
and the upstream proved simple-root generation theorem. -/
set_option autoImplicit false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.TauCetiSymplecticPerfect
open TauCeti TauCeti.GLSymplecticFin

variable {K : Type*} [Field K]

theorem commutator_eq_top (m : ℕ) (hm : 3 ≤ m) (hTwo : (2 : K) ≠ 0) :
    commutator (GLSymplecticFin m K) = ⊤ := by
  let r : Fin m := ⟨0, by omega⟩
  let s : Fin m := ⟨1, by omega⟩
  have hrs : r ≠ s := by intro h; have := congrArg Fin.val h; dsimp [r,s] at this; omega
  apply eq_top_of_adjacent_of_long (commutator (GLSymplecticFin m K)) r
  · intro i j hij c _
    obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega : 2<m)
    have he := commutatorElement_differenceShortRootUnit_differenceShortRootUnit
      hki.symm hkj hij c (1 : K)
    rw [mul_one] at he
    rw [←he]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · intro c
    have hscale : (2 : K) * ((2 : K)⁻¹*c) * 1=c := by
      rw [←mul_assoc, mul_inv_cancel₀ hTwo, one_mul, mul_one]
    rw [←hscale,
      ←commutatorElement_differenceShortRootUnit_positiveSumShortRootUnit hrs]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · intro c
    have hscale : -((2 : K) * (-((2 : K)⁻¹*c)) * 1)=c := by
      rw [mul_neg, ←mul_assoc, mul_inv_cancel₀ hTwo, one_mul, mul_one, neg_neg]
    rw [←hscale,
      ←commutatorElement_differenceShortRootUnit_negativeSumShortRootUnit hrs.symm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end SymmetricSubgroupAsymptotics.TauCetiSymplecticPerfect
