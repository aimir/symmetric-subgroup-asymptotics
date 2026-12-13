import Mathlib.Algebra.Field.ZMod
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightOriginalRowActions
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightSquareCarry
import SymmetricSubgroupAsymptotics.Binary.Heisenberg.BinaryHeisenbergEightSquareCarryData
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T3State45

open BinaryEightOriginalRowActions
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
theorem count_bound : ∀ v : Fin 8 → ZMod 2, v ∉ BinaryRegularEightSquareCarry.K45 →
  Nat.card {i : Fin 8 // regularRho (regularRow i) v - v ∈ BinaryRegularEightSquareCarry.R45} ≤ 2 := by
  simp only [BinaryRegularEightSquareCarry.K45, BinaryRegularEightSquareCarry.R45, BinaryRegularEightSquareCarry.annihilatorSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel
theorem kernel_le (D : Subgroup regularH) (hD : 2 < Nat.card D)
    (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hfixed : ∀ d : D, ∀ v ∈ K, regularRho (d : regularH) v - v ∈ BinaryRegularEightSquareCarry.R45) :
    K ≤ BinaryRegularEightSquareCarry.K45 :=
  submodule_le_of_small_stabilizer_rows (k := ZMod 2)
    (H := regularH) (V := Fin 8 → ZMod 2) regularRow regularRow_bijective regularRho
    BinaryRegularEightSquareCarry.K45 BinaryRegularEightSquareCarry.R45 K 2 count_bound D hD hfixed

end SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T3State45

end

end

section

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

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T22State12

open BinaryEightOriginalRowActions
theorem count_bound : ∀ v : Fin 8 → ZMod 2, v ∉ BinaryHeisenbergEightSquareCarry.K12 →
  Nat.card {i : Fin 32 // heisenbergRho (heisenbergRow i) v - v ∈ BinaryHeisenbergEightSquareCarry.R12} ≤ 8 := by
  simp only [BinaryHeisenbergEightSquareCarry.K12, BinaryHeisenbergEightSquareCarry.R12, BinaryRegularEightSquareCarry.annihilatorSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel
theorem kernel_le (D : Subgroup heisenbergH) (hD : 8 < Nat.card D)
    (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hfixed : ∀ d : D, ∀ v ∈ K, heisenbergRho (d : heisenbergH) v - v ∈ BinaryHeisenbergEightSquareCarry.R12) :
    K ≤ BinaryHeisenbergEightSquareCarry.K12 :=
  submodule_le_of_small_stabilizer_rows heisenbergRow heisenbergRow_bijective heisenbergRho
    BinaryHeisenbergEightSquareCarry.K12 BinaryHeisenbergEightSquareCarry.R12 K 8 count_bound D hD hfixed

end SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T22State12

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T22State13

open BinaryEightOriginalRowActions
theorem count_bound : ∀ v : Fin 8 → ZMod 2, v ∉ BinaryHeisenbergEightSquareCarry.K13 →
  Nat.card {i : Fin 32 // heisenbergRho (heisenbergRow i) v - v ∈ BinaryHeisenbergEightSquareCarry.R13} ≤ 8 := by
  simp only [BinaryHeisenbergEightSquareCarry.K13, BinaryHeisenbergEightSquareCarry.R13, BinaryRegularEightSquareCarry.annihilatorSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel
theorem kernel_le (D : Subgroup heisenbergH) (hD : 8 < Nat.card D)
    (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hfixed : ∀ d : D, ∀ v ∈ K, heisenbergRho (d : heisenbergH) v - v ∈ BinaryHeisenbergEightSquareCarry.R13) :
    K ≤ BinaryHeisenbergEightSquareCarry.K13 :=
  submodule_le_of_small_stabilizer_rows heisenbergRow heisenbergRow_bijective heisenbergRho
    BinaryHeisenbergEightSquareCarry.K13 BinaryHeisenbergEightSquareCarry.R13 K 8 count_bound D hD hfixed

end SymmetricSubgroupAsymptotics.BinaryNaturalEightPointStabilizer8T22State13

end

end
