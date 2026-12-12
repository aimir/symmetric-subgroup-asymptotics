import Mathlib.Algebra.Field.ZMod
import SymmetricSubgroupAsymptotics.BinaryEightOriginalRowActions
import SymmetricSubgroupAsymptotics.BinaryRegularEightSquareCarry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T3State46

open BinaryEightOriginalRowActions
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
theorem count_bound : ∀ v : Fin 8 → ZMod 2, v ∉ BinaryRegularEightSquareCarry.K46 →
  Nat.card {i : Fin 8 // regularRho (regularRow i) v - v ∈ BinaryRegularEightSquareCarry.R46} ≤ 2 := by
  simp only [BinaryRegularEightSquareCarry.K46, BinaryRegularEightSquareCarry.R46, BinaryRegularEightSquareCarry.annihilatorSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel
theorem kernel_le (D : Subgroup regularH) (hD : 2 < Nat.card D)
    (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hfixed : ∀ d : D, ∀ v ∈ K, regularRho (d : regularH) v - v ∈ BinaryRegularEightSquareCarry.R46) :
    K ≤ BinaryRegularEightSquareCarry.K46 :=
  submodule_le_of_small_stabilizer_rows (k := ZMod 2)
    (H := regularH) (V := Fin 8 → ZMod 2) regularRow regularRow_bijective regularRho
    BinaryRegularEightSquareCarry.K46 BinaryRegularEightSquareCarry.R46 K 2 count_bound D hD hfixed

end SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T3State46
