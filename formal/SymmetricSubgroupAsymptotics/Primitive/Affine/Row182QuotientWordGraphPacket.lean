import SymmetricSubgroupAsymptotics.Primitive.Affine.Row182QuotientWordGraphData
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet00_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((0 : Fin 12), r))) = sourceCode (finProdFinEquiv ((0 : Fin 12), r)) := by decide +kernel
theorem packet00_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((0 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((0 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet00_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((0 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((0 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet00_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((0 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((0 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet00_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((0 : Fin 12), r))) x = (targetState (finProdFinEquiv ((0 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet01_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((1 : Fin 12), r))) = sourceCode (finProdFinEquiv ((1 : Fin 12), r)) := by decide +kernel
theorem packet01_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((1 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((1 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet01_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((1 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((1 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet01_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((1 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((1 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet01_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((1 : Fin 12), r))) x = (targetState (finProdFinEquiv ((1 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet02_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((2 : Fin 12), r))) = sourceCode (finProdFinEquiv ((2 : Fin 12), r)) := by decide +kernel
theorem packet02_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((2 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((2 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet02_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((2 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((2 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet02_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((2 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((2 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet02_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((2 : Fin 12), r))) x = (targetState (finProdFinEquiv ((2 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet03_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((3 : Fin 12), r))) = sourceCode (finProdFinEquiv ((3 : Fin 12), r)) := by decide +kernel
theorem packet03_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((3 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((3 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet03_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((3 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((3 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet03_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((3 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((3 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet03_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((3 : Fin 12), r))) x = (targetState (finProdFinEquiv ((3 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet04_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((4 : Fin 12), r))) = sourceCode (finProdFinEquiv ((4 : Fin 12), r)) := by decide +kernel
theorem packet04_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((4 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((4 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet04_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((4 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((4 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet04_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((4 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((4 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet04_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((4 : Fin 12), r))) x = (targetState (finProdFinEquiv ((4 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet05_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((5 : Fin 12), r))) = sourceCode (finProdFinEquiv ((5 : Fin 12), r)) := by decide +kernel
theorem packet05_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((5 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((5 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet05_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((5 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((5 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet05_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((5 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((5 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet05_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((5 : Fin 12), r))) x = (targetState (finProdFinEquiv ((5 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet06_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((6 : Fin 12), r))) = sourceCode (finProdFinEquiv ((6 : Fin 12), r)) := by decide +kernel
theorem packet06_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((6 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((6 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet06_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((6 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((6 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet06_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((6 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((6 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet06_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((6 : Fin 12), r))) x = (targetState (finProdFinEquiv ((6 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet07_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((7 : Fin 12), r))) = sourceCode (finProdFinEquiv ((7 : Fin 12), r)) := by decide +kernel
theorem packet07_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((7 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((7 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet07_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((7 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((7 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet07_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((7 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((7 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet07_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((7 : Fin 12), r))) x = (targetState (finProdFinEquiv ((7 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet08_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((8 : Fin 12), r))) = sourceCode (finProdFinEquiv ((8 : Fin 12), r)) := by decide +kernel
theorem packet08_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((8 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((8 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet08_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((8 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((8 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet08_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((8 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((8 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet08_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((8 : Fin 12), r))) x = (targetState (finProdFinEquiv ((8 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet09_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((9 : Fin 12), r))) = sourceCode (finProdFinEquiv ((9 : Fin 12), r)) := by decide +kernel
theorem packet09_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((9 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((9 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet09_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((9 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((9 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet09_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((9 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((9 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet09_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((9 : Fin 12), r))) x = (targetState (finProdFinEquiv ((9 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet10_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((10 : Fin 12), r))) = sourceCode (finProdFinEquiv ((10 : Fin 12), r)) := by decide +kernel
theorem packet10_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((10 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((10 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet10_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((10 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((10 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet10_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((10 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((10 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet10_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((10 : Fin 12), r))) x = (targetState (finProdFinEquiv ((10 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators
namespace SymmetricSubgroupAsymptotics.Row182QuotientWordGraph
theorem packet11_code : ∀ r : Fin 30,
    permutationCode (sourceState (finProdFinEquiv ((11 : Fin 12), r))) = sourceCode (finProdFinEquiv ((11 : Fin 12), r)) := by decide +kernel
theorem packet11_step_source : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    sourceState (step (finProdFinEquiv ((11 : Fin 12), r)) j) x = (sourceState (finProdFinEquiv ((11 : Fin 12), r)) * sourceGenerators j) x := by decide +kernel
theorem packet11_inverse_source : ∀ (r : Fin 30) (x : Fin 6),
    sourceState (inverse (finProdFinEquiv ((11 : Fin 12), r))) x = (sourceState (finProdFinEquiv ((11 : Fin 12), r)))⁻¹ x := by decide +kernel
theorem packet11_step_target : ∀ (r : Fin 30) (j : Fin 9) (x : Fin 6),
    targetState (step (finProdFinEquiv ((11 : Fin 12), r)) j) x = (targetState (finProdFinEquiv ((11 : Fin 12), r)) * targetGenerators j) x := by decide +kernel
theorem packet11_inverse_target : ∀ (r : Fin 30) (x : Fin 6),
    targetState (inverse (finProdFinEquiv ((11 : Fin 12), r))) x = (targetState (finProdFinEquiv ((11 : Fin 12), r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row182QuotientWordGraph

end

end
