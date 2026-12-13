import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateFixedTopCardBounds
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightTopEnumeration
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightNaturalRegistryHeads
import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateFixedFactor
section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![6291456,2097152,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart13.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart13 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1048576,5242880,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart16.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart16 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart17.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart17 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1048576,2097152,3145728,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart19.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart19 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,2097152,2097184,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart20.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart20 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,4096,2101248,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart21.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart21 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,1048576,3145728,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart22.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart22.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart22 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K24 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![6291456,2097152,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart24.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart24 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart24.inclusion (Pi.single j 1)) -
      chart24.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart24 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart24 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,6291456,0,4194304,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart13.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart13 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![5242880,1048576,0,4194304,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart16.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart16 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,0,4194304,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart17.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart17 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,1048576,0,3145728,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart19.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart19.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart19 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,2097168,0,16,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart20.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart20 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,2097152,0,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart21.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart21 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1048576,2097152,0,3145728,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart22.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart22 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K25 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,6291456,0,4194304,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart25.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart25 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart25.inclusion (Pi.single j 1)) -
      chart25.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart25 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart25 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![16384,16384,2113536,2113536,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart13.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart13 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![16384,16384,1064960,1064960,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart16.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart16 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![16384,16384,4096,4096,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart17.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart17.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart17 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4096,4096,2101248,2101248,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart19.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart19 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,32,2097184,2097184,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart20.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart20 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,2105344,8192,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart21.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart21 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,2105344,8192,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart22.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart22 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K26 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![16384,16384,2113536,2113536,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart26.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart26 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart26.inclusion (Pi.single j 1)) -
      chart26.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart26 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart26 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K27 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK27Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2097152,2097152,0,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart27.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart27 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart27.inclusion (Pi.single j 1)) -
      chart27.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart27.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart27.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart27 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart27.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart27 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK27Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4194304,0,6291456,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart13.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart13 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4194304,0,1048576,5242880,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart16.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart16.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart16 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4194304,0,4198400,4096,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart17.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart17 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![3145728,0,1048576,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart19.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart19 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,0,2097184,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart20.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart20 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,0,2097152,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart21.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart21 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![3145728,0,2097152,1048576,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart22.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart22 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K28 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4194304,0,6291456,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart28.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart28 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart28.inclusion (Pi.single j 1)) -
      chart28.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart28 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart28 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4210688,16384,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart13.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart13 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4210688,16384,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart16.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart16 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4210688,16384,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart17.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart17 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1052672,4096,1052672,4096,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart19.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart19 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,16,32,16,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart20.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart20.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart20 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,8192,2105344,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart21.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart21 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,8192,2105344,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart22.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart22 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K29 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4210688,16384,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart29.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart29 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart29.inclusion (Pi.single j 1)) -
      chart29.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart29 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart29 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K30 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK30Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4194304,0,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart30.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart30 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart30.inclusion (Pi.single j 1)) -
      chart30.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart30.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart30.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart30 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart30.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart30 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK30Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,16384,4210688,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart13.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart13 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,16384,4210688,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart16.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart16 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,16384,4210688,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart17.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart17 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2101248,4096,4096,2101248,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart19.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart19 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,2097184,2097184,32,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart20.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart20 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![8192,4096,4096,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart21.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart21.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart21 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![8192,1056768,1056768,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart22.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart22 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K31 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,16384,4210688,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart31.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart31 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart31.inclusion (Pi.single j 1)) -
      chart31.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart31 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart31 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis13Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,2097152,6291456,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart13.space} = 4 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart13.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart13.space} ≤
      16 * Nat.card chart13.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart13 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart13.space} ≤ 4 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart13 topRowEquiv (fun _ => True) 4
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis13Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis16Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,5242880,1048576,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart16.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart16.space} ≤
      16 * Nat.card chart16.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart16 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart16.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart16 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis16Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis17Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,4198400,4096,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart17.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart17.space} ≤
      16 * Nat.card chart17.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart17 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart17.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart17 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis17Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis19Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,3145728,2097152,1048576,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart19.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart19.space} ≤
      16 * Nat.card chart19.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart19 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart19.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart19 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis19Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis20Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,2097168,2097152,16,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart20.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart20.space} ≤
      16 * Nat.card chart20.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart20 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart20.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart20 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis20Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis21Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4096,2101248,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart21.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart21.space} ≤
      16 * Nat.card chart21.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart21 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart21.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart21 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis21Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis22Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,3145728,1048576,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart22.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart22.space} ≤
      16 * Nat.card chart22.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart22 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart22.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart22 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis22Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K32 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,2097152,6291456,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart32.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart32 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 6,
    rho (groupElement i) (chart32.inclusion (Pi.single j 1)) -
      chart32.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart32 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ chart23.space} ≤ 1 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart32 chart23 topRowEquiv (fun _ => True) 1
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K33 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK33Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart33.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart33 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart33.inclusion (Pi.single j 1)) -
      chart33.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart33.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart33.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart33 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart33.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart33 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK33Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K34 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK34Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4194304,0,0,4194304,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart34.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart34 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart34.inclusion (Pi.single j 1)) -
      chart34.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart34.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart34.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart34 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart34.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart34 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK34Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K35 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK35Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,4194304,0,4194304,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart35.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart35 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart35.inclusion (Pi.single j 1)) -
      chart35.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart35.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart35.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart35 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart35.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart35 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK35Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K36 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK36Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![0,0,2097152,2097152,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart36.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart36 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart36.inclusion (Pi.single j 1)) -
      chart36.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart36.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart36.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart36 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart36.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart36 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK36Axis23Center

end

end

section

/-! Selected sparse pilot for the original regular-eight K37 action.
The complete fixed preimage modulo zero is certified on retained bases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK37Axis23Center
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![16384,16384,16384,16384,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart37.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart37 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 5,
    rho (groupElement i) (chart37.inclusion (Pi.single j 1)) -
      chart37.inclusion (Pi.single j 1) ∈ chart23.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // v ∈ chart37.space ∧ ∀ t : H, rho t v-v ∈ chart23.space} *
      Nat.card {t : H // ∀ v, v ∈ chart37.space → rho t v-v ∈ chart23.space} ≤
      16 * Nat.card chart23.space := by
  have hf := BinaryCoordinateFixedTopCardBounds.fixed_card_le rho chart37 chart23 fixed generators complete_fixed
  have ht : Nat.card {t : H // ∀ v, v ∈ chart37.space → rho t v-v ∈ chart23.space} ≤ 2 := by
    simpa only [true_and] using!
      BinaryCoordinateFixedTopCardBounds.top_card_le rho chart37 chart23 topRowEquiv (fun _ => True) 2
        (by simpa only [Nat.card_eq_fintype_card,true_and] using! top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK37Axis23Center

end

end
