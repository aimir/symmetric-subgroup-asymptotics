import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularFortyFiveCoordinateTemplate
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightNaturalRegistryHeads
import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateFixedFactor
section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis0
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 1 :=
  binaryCoordinateSpaceOfMasks 8 1
    (![255]) (![128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![128,32768,10502272,8388608,14680192,2129920,14696576,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart0.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart0 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart0.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart0 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart0 t} ≤
      8 * Nat.card chart0.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart0 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart0 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart0.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis0

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis13
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,6307840,2113536,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart13.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart13 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart13.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart13 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart13 t} ≤
      8 * Nat.card chart13.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart13 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart13 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart13.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis13

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis16
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,1064960,5259264,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart16.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart16 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart16.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart16 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart16 t} ≤
      8 * Nat.card chart16.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart16 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart16 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart16.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis16

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis17
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4198400,4096,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart17.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart17 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart17.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart17 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart17 t} ≤
      8 * Nat.card chart17.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart17 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart17 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart17.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis17

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis19
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![3149824,4096,1052672,2101248,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart19.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart19 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart19.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart19 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart19 t} ≤
      8 * Nat.card chart19.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart19 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart19 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart19.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis19

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis20
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,2097168,2097184,16,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart20.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart20 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart20.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart20 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart20 t} ≤
      8 * Nat.card chart20.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart20 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart20 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart20.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis20

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis21
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,4096,2101248,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart21.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart21 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart21.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart21 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart21 t} ≤
      8 * Nat.card chart21.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart21 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart21 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart21.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis21

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis22
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,1056768,3153920,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart22.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart22 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart22.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart22 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart22 t} ≤
      8 * Nat.card chart22.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart22 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart22 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart22.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis22

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis23
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 4 :=
  binaryCoordinateSpaceOfMasks 8 4
    (![30,45,75,135]) (![16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,6307840,2113536,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart23.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart23 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart23.space} = 1 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart23 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart23 t} ≤
      8 * Nat.card chart23.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart23 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart23 1
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart23.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis23

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis38
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![12,18,33,71,135]) (![8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![4210688,16384,4194304,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart38.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart38 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart38.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart38 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart38 t} ≤
      8 * Nat.card chart38.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart38 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart38 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart38.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis38

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis39
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![10,20,39,65,135]) (![8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![32,2097152,2097184,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart39.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart39 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart39.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart39 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart39 t} ≤
      8 * Nat.card chart39.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart39 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart39 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart39.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis39

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis40
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![6,24,43,75,129]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![2105344,2097152,0,8192,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart40.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart40 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart40.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart40 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart40 t} ≤
      8 * Nat.card chart40.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart40 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart40 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart40.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis40

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis41
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![9,23,36,66,135]) (![8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1048576,4096,1052672,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart41.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart41 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart41.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart41 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart41 t} ≤
      8 * Nat.card chart41.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart41 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart41 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart41.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis41

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis42
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![5,27,40,75,130]) (![4,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1048576,1048592,0,16,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart42.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart42 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart42.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart42 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart42 t} ≤
      8 * Nat.card chart42.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart42 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart42 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart42.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis42

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis43
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![3,29,45,72,132]) (![2,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![1048576,0,1052672,4096,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart43.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart43 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart43.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart43 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart43 t} ≤
      8 * Nat.card chart43.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart43 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart43 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart43.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis43

end

end

section

/-! Selected sparse pilot for the original regular-eight K45 action.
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
namespace SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis44
open BinaryRegularEightNaturalRegistry
def fixed : BinaryCoordinateSpace 8 5 :=
  binaryCoordinateSpaceOfMasks 8 5
    (![15,17,34,68,135]) (![8,16,32,64,128]) (by decide +kernel)
def factorMasks : Fin 8 → ℕ := ![16,4096,4112,0,0,0,0,0]

def factor : (Fin 3 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := {
  toFun := fun z i => ∑ j : Fin 3, ∑ k : Fin 8,
    (if (factorMasks i).testBit (8*j.val+k.val) then 1 else 0) * z j k
  map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; ext i; simp [Finset.mul_sum, mul_left_comm] }
theorem complete_fixed (v : V) : v ∈ fixed.space ↔
    v ∈ chart45.space ∧ ∀ j, rho (generators j) v - v ∈ chart44.space := by
  apply binaryCoordinate_fixed_of_factor chart45 chart44 fixed rho generators factor
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem top_count : Fintype.card {i : Fin 8 // ∀ j : Fin 7,
    rho (groupElement i) (chart45.inclusion (Pi.single j 1)) -
      chart45.inclusion (Pi.single j 1) ∈ chart44.space} = 2 := by
  decide +kernel

theorem coordinate_capacity :
    Nat.card {v : V // BinaryRegularFortyFiveCoordinateTemplate.fixedPredicate chart44 v} *
      Nat.card {t : H // BinaryRegularFortyFiveCoordinateTemplate.topPredicate chart44 t} ≤
      8 * Nat.card chart44.space := by
  have hf := BinaryRegularFortyFiveCoordinateTemplate.fixed_card_le chart44 fixed complete_fixed
  have ht := BinaryRegularFortyFiveCoordinateTemplate.top_card_le chart44 2
    (by rw [Nat.card_eq_fintype_card]; exact top_count)
  have hc := Nat.mul_le_mul hf ht
  exact hc.trans (by rw [chart44.card]; decide)

end SymmetricSubgroupAsymptotics.BinaryRegularFortyFiveFixedAxis44

end

end
