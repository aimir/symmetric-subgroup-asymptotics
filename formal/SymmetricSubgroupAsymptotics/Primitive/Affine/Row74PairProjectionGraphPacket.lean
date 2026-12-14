import SymmetricSubgroupAsymptotics.Primitive.Affine.Row74PairProjectionGraphData
import Mathlib.Order.Fin.Basic
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row74PairProjectionGraph
theorem packet00_code : ∀ r : Fin 30,permutationCode (sourceState (finProdFinEquiv ((0 : Fin 4),r)))=rawCode (finProdFinEquiv ((0 : Fin 4),r)) := by decide +kernel
theorem packet00_step_source : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 6),sourceState (embed (step (finProdFinEquiv ((0 : Fin 4),r)) j)) x=(sourceState (finProdFinEquiv ((0 : Fin 4),r))*sourceGenerators j) x := by decide +kernel
theorem packet00_inverse_source : ∀ (r : Fin 30) (x : Fin 6),sourceState (embed (inverse (finProdFinEquiv ((0 : Fin 4),r)))) x=(sourceState (finProdFinEquiv ((0 : Fin 4),r)))⁻¹ x := by decide +kernel
theorem packet00_step_target : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 12),targetState (embed (step (finProdFinEquiv ((0 : Fin 4),r)) j)) x=(targetState (finProdFinEquiv ((0 : Fin 4),r))*targetGenerators j) x := by decide +kernel
theorem packet00_inverse_target : ∀ (r : Fin 30) (x : Fin 12),targetState (embed (inverse (finProdFinEquiv ((0 : Fin 4),r)))) x=(targetState (finProdFinEquiv ((0 : Fin 4),r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row74PairProjectionGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row74PairProjectionGraph
theorem packet01_code : ∀ r : Fin 30,permutationCode (sourceState (finProdFinEquiv ((1 : Fin 4),r)))=rawCode (finProdFinEquiv ((1 : Fin 4),r)) := by decide +kernel
theorem packet01_step_source : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 6),sourceState (embed (step (finProdFinEquiv ((1 : Fin 4),r)) j)) x=(sourceState (finProdFinEquiv ((1 : Fin 4),r))*sourceGenerators j) x := by decide +kernel
theorem packet01_inverse_source : ∀ (r : Fin 30) (x : Fin 6),sourceState (embed (inverse (finProdFinEquiv ((1 : Fin 4),r)))) x=(sourceState (finProdFinEquiv ((1 : Fin 4),r)))⁻¹ x := by decide +kernel
theorem packet01_step_target : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 12),targetState (embed (step (finProdFinEquiv ((1 : Fin 4),r)) j)) x=(targetState (finProdFinEquiv ((1 : Fin 4),r))*targetGenerators j) x := by decide +kernel
theorem packet01_inverse_target : ∀ (r : Fin 30) (x : Fin 12),targetState (embed (inverse (finProdFinEquiv ((1 : Fin 4),r)))) x=(targetState (finProdFinEquiv ((1 : Fin 4),r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row74PairProjectionGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row74PairProjectionGraph
theorem packet02_code : ∀ r : Fin 30,permutationCode (sourceState (finProdFinEquiv ((2 : Fin 4),r)))=rawCode (finProdFinEquiv ((2 : Fin 4),r)) := by decide +kernel
theorem packet02_step_source : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 6),sourceState (embed (step (finProdFinEquiv ((2 : Fin 4),r)) j)) x=(sourceState (finProdFinEquiv ((2 : Fin 4),r))*sourceGenerators j) x := by decide +kernel
theorem packet02_inverse_source : ∀ (r : Fin 30) (x : Fin 6),sourceState (embed (inverse (finProdFinEquiv ((2 : Fin 4),r)))) x=(sourceState (finProdFinEquiv ((2 : Fin 4),r)))⁻¹ x := by decide +kernel
theorem packet02_step_target : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 12),targetState (embed (step (finProdFinEquiv ((2 : Fin 4),r)) j)) x=(targetState (finProdFinEquiv ((2 : Fin 4),r))*targetGenerators j) x := by decide +kernel
theorem packet02_inverse_target : ∀ (r : Fin 30) (x : Fin 12),targetState (embed (inverse (finProdFinEquiv ((2 : Fin 4),r)))) x=(targetState (finProdFinEquiv ((2 : Fin 4),r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row74PairProjectionGraph

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row74PairProjectionGraph
theorem packet03_code : ∀ r : Fin 30,permutationCode (sourceState (finProdFinEquiv ((3 : Fin 4),r)))=rawCode (finProdFinEquiv ((3 : Fin 4),r)) := by decide +kernel
theorem packet03_step_source : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 6),sourceState (embed (step (finProdFinEquiv ((3 : Fin 4),r)) j)) x=(sourceState (finProdFinEquiv ((3 : Fin 4),r))*sourceGenerators j) x := by decide +kernel
theorem packet03_inverse_source : ∀ (r : Fin 30) (x : Fin 6),sourceState (embed (inverse (finProdFinEquiv ((3 : Fin 4),r)))) x=(sourceState (finProdFinEquiv ((3 : Fin 4),r)))⁻¹ x := by decide +kernel
theorem packet03_step_target : ∀ (r : Fin 30) (j : Fin 4) (x : Fin 12),targetState (embed (step (finProdFinEquiv ((3 : Fin 4),r)) j)) x=(targetState (finProdFinEquiv ((3 : Fin 4),r))*targetGenerators j) x := by decide +kernel
theorem packet03_inverse_target : ∀ (r : Fin 30) (x : Fin 12),targetState (embed (inverse (finProdFinEquiv ((3 : Fin 4),r)))) x=(targetState (finProdFinEquiv ((3 : Fin 4),r)))⁻¹ x := by decide +kernel
end SymmetricSubgroupAsymptotics.Row74PairProjectionGraph

end

end
