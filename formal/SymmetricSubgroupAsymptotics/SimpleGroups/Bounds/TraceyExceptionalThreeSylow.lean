import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.PermutationHeadSubgroupRestriction
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceySolublePermutationFormulaProof
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceySylowIndices

/-! The binary head bound `16 · dim Hom_G(M, 𝔽₂) ≤ 5 |X|` for transitive groups of degree
`3 · 2^m ≥ 96`, without Tracey's Corollary 3.12.

Restricting to a soluble subgroup `N` does not decrease the head, and the head of a submodule of
`𝔽₂[X]` over `N` is at most the sum of the proved soluble bounds over the orbits of `N`
(`head_le_sum_of_soluble_subgroup`). For a Sylow 2-subgroup every orbit has size `2^j` with
`j ≥ m`, and for `j ≥ 5` the middle binomial coefficient is at most `5/16 · 2^j`. So only the degrees
24 and 48 remain (`TraceyBinaryExceptionalSmallInput`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped BigOperators Classical
attribute [local instance] Fintype.ofFinite
namespace SymmetricSubgroupAsymptotics

/-- The head over `G` is at most the sum over the orbits of a soluble subgroup `N` of any numbers
bounding the proved soluble formula on these orbits. -/
theorem head_le_sum_of_soluble_subgroup
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (N : Subgroup G) [Group.IsSolvable N]
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X))
    (cap : MulAction.orbitRel.Quotient N X → ℕ)
    (hcap : ∀ (o : MulAction.orbitRel.Quotient N X) (d : ℕ),
      TraceyBinarySolubleFormulaBounds (Nat.card o.orbit) d → d ≤ cap o) :
    Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
      (Representation.trivial (ZMod 2) G (ZMod 2))) ≤ ∑ o, cap o := by
  apply (permutationHead_finrank_le_subgroup N M).trans
  apply permutationSubrepresentationHead_le_orbit_caps
  intro o S
  letI : MulAction.IsPretransitive N o.orbit := ⟨by
    intro x y
    exact MulAction.exists_smul_eq N x y⟩
  exact hcap o _ (traceySolublePermutation_head_formula
    traceySolublePermutationFormulaRawInput_proved N o.orbit S)

/-- If the soluble formula gives density `5/16` on every orbit of a soluble subgroup, then the head
over `G` has density at most `5/16`. -/
theorem head_five_sixteenths_of_soluble_subgroup
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (N : Subgroup G) [Group.IsSolvable N]
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X))
    (h : ∀ (o : MulAction.orbitRel.Quotient N X) (d : ℕ),
      TraceyBinarySolubleFormulaBounds (Nat.card o.orbit) d → 16 * d ≤ 5 * Nat.card o.orbit) :
    16 * Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
      (Representation.trivial (ZMod 2) G (ZMod 2))) ≤ 5 * Nat.card X := by
  have hsum : ∑ o : MulAction.orbitRel.Quotient N X, Nat.card o.orbit = Nat.card X := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (MulAction.selfEquivSigmaOrbits' N X).symm
  have hhead := head_le_sum_of_soluble_subgroup N M (fun o => 5 * Nat.card o.orbit / 16)
    (fun o d hd => (Nat.le_div_iff_mul_le (by decide)).mpr (by have := h o d hd; omega))
  calc
    _ ≤ 16 * ∑ o : MulAction.orbitRel.Quotient N X, 5 * Nat.card o.orbit / 16 :=
      Nat.mul_le_mul_left 16 hhead
    _ = ∑ o : MulAction.orbitRel.Quotient N X, 16 * (5 * Nat.card o.orbit / 16) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ o : MulAction.orbitRel.Quotient N X, 5 * Nat.card o.orbit :=
      Finset.sum_le_sum fun o _ => Nat.mul_div_le _ _
    _ = 5 * Nat.card X := by rw [← Finset.mul_sum, hsum]

/-- On a 2-power degree the soluble formula is the middle binomial coefficient. -/
theorem traceySolubleFormula_two_pow {j d : ℕ}
    (h : TraceyBinarySolubleFormulaBounds (2 ^ j) d) : d ≤ j.choose (j / 2) := by
  have h2 := h.2
  rw [traceyBinaryK_two_pow] at h2
  exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by decide) j)

/-- A soluble transitive subgroup gives the bound in degree `3 · 2^m ≥ 24`. -/
theorem head_five_sixteenths_of_soluble_transitive
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (N : Subgroup G) [Group.IsSolvable N] [MulAction.IsPretransitive N X]
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X))
    (m : ℕ) (hm : 3 ≤ m) (hX : Nat.card X = 3 * 2 ^ m) :
    16 * Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
      (Representation.trivial (ZMod 2) G (ZMod 2))) ≤ 5 * Nat.card X := by
  have hf := traceySolublePermutation_head_formula
    traceySolublePermutationFormulaRawInput_proved N X (permutationSubrepresentationRestrict N M)
  rw [hX] at hf
  have hs : 24 ≤ 3 * 2 ^ m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  rw [hX]
  exact (Nat.mul_le_mul_left 16 (permutationHead_finrank_le_subgroup N M)).trans
    (traceySolubleFormula_three_five_sixteenths hs hf)

/-- The bound for transitive groups whose degree is divisible by 32, from a Sylow 2-subgroup. -/
theorem head_five_sixteenths_of_thirtyTwo_dvd
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [MulAction.IsPretransitive G X]
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X))
    (hX : 5 ≤ (Nat.card X).factorization 2) :
    16 * Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
      (Representation.trivial (ZMod 2) G (ZMod 2))) ≤ 5 * Nat.card X := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  haveI : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
  haveI : Group.IsSolvable (P : Subgroup G) := inferInstance
  apply head_five_sixteenths_of_soluble_subgroup (P : Subgroup G) M
  intro o d hd
  induction o using Quotient.inductionOn' with
  | h x =>
    obtain ⟨j, hj, hle⟩ := traceySylow_orbit_card 2 P x
    have hcard : Nat.card (MulAction.orbitRel.Quotient.orbit
        (Quotient.mk'' x : MulAction.orbitRel.Quotient (P : Subgroup G) X)) = 2 ^ j := by
      rw [MulAction.orbitRel.Quotient.orbit_mk, Nat.card_coe_set_eq]
      exact hj
    rw [hcard] at hd ⊢
    exact (Nat.mul_le_mul_left 16 (traceySolubleFormula_two_pow hd)).trans
      (binary_middle_le_five_sixteenths j (hX.trans hle))

/-- What remains of Tracey's exceptional input: the head bound in the degrees 24 and 48. -/
def TraceyBinaryExceptionalSmallInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G]
    (X : Type) [Finite X] [MulAction G X] [FaithfulSMul G X] [MulAction.IsPretransitive G X]
    (M : Subrepresentation (permutationFunctionRepresentation (ZMod 2) G X)),
    Nat.card X = 24 ∨ Nat.card X = 48 →
      16 * Module.finrank (ZMod 2) (M.toRepresentation.IntertwiningMap
        (Representation.trivial (ZMod 2) G (ZMod 2))) ≤ 5 * Nat.card X

/-- The exceptional input follows from its cases of degree 24 and 48. -/
theorem traceyBinaryExceptionalThree_of_small (h : TraceyBinaryExceptionalSmallInput) :
    TraceyBinaryExceptionalThreeInput := by
  intro G _ _ X _ _ _ _ M hs ho
  have hsize : Nat.card X = 2 ^ (Nat.card X).factorization 2 * 3 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (Nat.card X) 2
    rw [ho] at this
    exact this.symm
  by_cases hm : 5 ≤ (Nat.card X).factorization 2
  · exact head_five_sixteenths_of_thirtyTwo_dvd M hm
  · apply h G X M
    generalize (Nat.card X).factorization 2 = m at hsize hm
    have hm' : m ≤ 4 := by omega
    interval_cases m <;> omega

end SymmetricSubgroupAsymptotics
