module

public import SymmetricSubgroupAsymptotics.Binary.BinaryPermutationClassBound
public import SymmetricSubgroupAsymptotics.Binary.BinaryTransitivePowerSevenCriterion
public import SymmetricSubgroupAsymptotics.Binary.BinaryOrderSevenCharacterFusion
public import SymmetricSubgroupAsymptotics.Binary.BinaryOrderPrunedCoverage

@[expose] public section

/-!
# Installing the actual binary class theorem in the new character envelope

The finite-base/block-induction class theorem supplies the specific integer
input required by the separate 5^(2/7) interface. Consequently these original
epimorphism, survival and power-boundary physical bounds have no class-count
premise. This neither proves nor modifies the distinct old 38/25 input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.BinarySevenCharacterInstalled

theorem class_input : BinarySevenPermutationClassInput := by
  intro b P hP
  simpa only [Nat.card_fin] using!
    BinaryPermutationClassBound.literal_class_card_pow_seven_le (Fin b) P hP

/-- Arbitrary exterior, actual binary target and original automorphism factor. -/
theorem original_envelope {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))) :
    (Nat.card (GroupEpimorphism J Q):ℝ) ≤ (Nat.card (Q≃*Q):ℝ)*
      (2:ℝ)^(binarySevenCharacterSlope
        (Module.finrank (ZMod 2) (Additive (binaryCentralOmega Q)))*(b:ℝ)) :=
  binarySeven_groupEpimorphism_original_envelope class_input hQ b J

theorem survival_envelope {Q : Type} [Group Q] [Finite Q] {w : ℕ}
    (C : BinarySevenCharacterCriterion Q w) (hQ : IsPGroup 2 Q)
    (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b)))
    (S : GroupEpimorphism J Q → Prop) :
    (Nat.card {f : GroupEpimorphism J Q // S f}:ℝ) ≤ (Nat.card (Q≃*Q):ℝ)*
      (2:ℝ)^(binarySevenCharacterSlope C.dimension*(b:ℝ)) :=
  C.survival_envelope class_input hQ b J S

end SymmetricSubgroupAsymptotics.BinarySevenCharacterInstalled

end
