module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Orbit counts from stabilizers

For a finite group `A` acting on a finite set `X`, the number of orbits times `|A|` is the sum of
the stabilizer orders (`card_orbits_mul_card_eq_sum_stabilizer`). So a set of elements that fix
every point of a set `S` gives a lower bound (`card_mul_le_card_orbits_mul`), and a condition satisfied
by every stabilizer gives an upper bound by double counting (`card_orbits_mul_le_sum`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open MulAction

variable {A X : Type*} [Group A] [MulAction A X] [Finite A]

/-- The orbits times the group order is the sum of the stabilizer orders. -/
theorem card_orbits_mul_card_eq_sum_stabilizer [Fintype X] :
    Nat.card (orbitRel.Quotient A X) * Nat.card A = ∑ x : X, Nat.card (stabilizer A x) := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  let e₁ : (Σ x : X, stabilizer A x) ≃ (Σ g : A, fixedBy X g) :=
    calc
      (Σ x : X, stabilizer A x) ≃ {ba : X × A // ba.2 • ba.1 = ba.1} :=
        (Equiv.subtypeProdEquivSigmaSubtype fun (b : X) a => a ∈ stabilizer A b).symm
      _ ≃ {ab : A × X // ab.1 • ab.2 = ab.2} :=
        (Equiv.prodComm X A).subtypeEquiv fun _ => Iff.rfl
      _ ≃ Σ g : A, fixedBy X g := Equiv.subtypeProdEquivSigmaSubtype fun (g : A) (x : X) => g • x = x
  rw [← Nat.card_prod, ← Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup A X),
    ← Nat.card_congr e₁, Nat.card_sigma]

/-- If every element of `T` fixes every point of `S`, then `|S| |T| ≤ (number of orbits) |A|`. -/
theorem card_mul_le_card_orbits_mul [Fintype X] (S : Finset X) (T : Finset A)
    (hT : ∀ x ∈ S, ∀ a ∈ T, a • x = x) :
    S.card * T.card ≤ Nat.card (orbitRel.Quotient A X) * Nat.card A := by
  rw [card_orbits_mul_card_eq_sum_stabilizer]
  calc
    S.card * T.card = ∑ _x ∈ S, T.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, Nat.card (stabilizer A x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, hT x hx a.1 a.2⟩)
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    _ ≤ ∑ x, Nat.card (stabilizer A x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.zero_le _

/-- If every element of the stabilizer of `x` satisfies `P a x`, then
`(number of orbits) |A| ≤ ∑_a #{x : P a x}`. -/
theorem card_orbits_mul_le_sum [Fintype X] [Fintype A] (P : A → X → Prop)
    [∀ a x, Decidable (P a x)] (hP : ∀ x, ∀ a ∈ stabilizer A x, P a x) :
    Nat.card (orbitRel.Quotient A X) * Nat.card A ≤
      ∑ a : A, (Finset.univ.filter (P a)).card := by
  classical
  rw [card_orbits_mul_card_eq_sum_stabilizer]
  calc
    ∑ x, Nat.card (stabilizer A x) ≤
        ∑ x, (Finset.univ.filter (fun a ↦ P a x)).card := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, hP x a.1 a.2⟩)
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    _ = ∑ a, (Finset.univ.filter (P a)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm

end SymmetricSubgroupAsymptotics
