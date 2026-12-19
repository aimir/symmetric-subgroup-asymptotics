import SymmetricSubgroupAsymptotics.Analysis.FactorialUniformPolylogSubquadraticCount
import SymmetricSubgroupAsymptotics.Primitive.ImprimitiveTopLogarithmicScaling
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyStrictlySmallerTransitiveActions
import SymmetricSubgroupAsymptotics.Primitive.Wreath.ActualWreathChiefUnitMinimumRate

/-! A constant-parameter ordinary degree induction and its genuine top
transport. No exact Tracey ceiling or global permutation input is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.WeakTransitiveDegreeInduction

def rate (n : ℕ) : ℝ := (n : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))

def SmallerRankBound (C : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → ∀ J : Subgroup (Equiv.Perm (Fin k)), 2 ≤ k →
    MulAction.IsPretransitive J (Fin k) → (MarkedC4.genRank J : ℝ) ≤ C * rate k

theorem rank_of_faithful_transitive_action (C : ℝ) (n : ℕ)
    (hbelow : SmallerRankBound C n)
    (H Y : Type) [Group H] [Finite H] [Finite Y] [MulAction H Y] [FaithfulSMul H Y]
    [MulAction.IsPretransitive H Y] (hY : 2 ≤ Nat.card Y) (hlt : Nat.card Y < n) :
    (MarkedC4.genRank H : ℝ) ≤ C * rate (Nat.card Y) := by
  let ePoint := Finite.equivFin Y
  let f : H →* Equiv.Perm (Fin (Nat.card Y)) :=
    ePoint.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H Y)
  have hf : Function.Injective f :=
    ePoint.permCongrHom.injective.comp MulAction.toPerm_injective
  let e : H ≃* f.range := MonoidHom.ofInjective (f := f) hf
  letI : MulAction.IsPretransitive f.range (Fin (Nat.card Y)) := ⟨by
    intro x y
    obtain ⟨h,hh⟩ := MulAction.exists_smul_eq H (ePoint.symm x) (ePoint.symm y)
    refine ⟨⟨f h,h,rfl⟩,?_⟩
    change ePoint (h • ePoint.symm x) = y
    rw [hh,ePoint.apply_symm_apply]⟩
  rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
  exact hbelow (Nat.card Y) hlt f.range hY inferInstance

end SymmetricSubgroupAsymptotics.WeakTransitiveDegreeInduction
