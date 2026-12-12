module

public import CFSG.LieType.Chevalley.AdjointCenter

@[expose] public section

/-! Direct native root-matrix normalizer solubility. This applies before
any historical Serre-model recognition, including the bad primes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeChevalleyDefiningNormalizerSolvable
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Simplicity

 theorem normalizer_soluble (τ : Tag) (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Group.IsSolvable
      (Subgroup.normalizer ((nativeData τ K).U : Set (adjointGroup τ K))) := by
  let N := Subgroup.normalizer ((nativeData τ K).U : Set (adjointGroup τ K))
  let B := (nativeData τ K).B
  letI : Group.IsSolvable B := isSolvable_B p
  let f : N →* B :=
    { toFun := fun g => ⟨g.val, nativeData_normalizer_U_le_B g.property⟩
      map_one' := Subtype.ext rfl
      map_mul' _ _ := Subtype.ext rfl }
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun b : B => b.val) he)
  exact solvable_of_solvable_injective (f := f) hf

end SymmetricSubgroupAsymptotics.NativeChevalleyDefiningNormalizerSolvable
