import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetNumerics
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineBinaryParabolicClassBound
import SymmetricSubgroupAsymptotics.Primitive.Affine.AffineDegreeNineSubgroupClassGap
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimeDegreeAffineAllSubgroupsClassBound
import SymmetricSubgroupAsymptotics.Primitive.Affine.AffinePrimePowerOrderBound
import SymmetricSubgroupAsymptotics.Binary.BinarySixtyFourElementSemidirectClassBound
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryTwentySevenParabolicSubgroupClassBound
import SymmetricSubgroupAsymptotics.Primitive.Affine.AffineTopLowDimensionSmallFibreNumerics
import SymmetricSubgroupAsymptotics.Primitive.Affine.AffineTopSmallFibreOrderNumerics

/-! Primitive groups with an elementary abelian regular normal subgroup satisfy the budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical IsMulCommutative
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineBudget
open StrongClassBoundPrimitiveReduction PrimitiveBudgetNumerics

theorem prime_budget {n : ℕ} (hn : 5 ≤ n) : Budget n n := by
  constructor
  · intro h8
    have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · intro h9
    induction n, h9 using Nat.le_induction with
    | base => decide
    | succ n h9 ih =>
      have h1 := ih (by omega)
      have h2 : 2 * (n + 1 + 2) ^ 3 ≤ 3 * (n + 2) ^ 3 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h9
        have e : 3 * (9 + d + 2) ^ 3 = 2 * (9 + d + 1 + 2) ^ 3 + (d ^ 3 + 27 * d ^ 2 + 225 * d + 537) := by ring
        omega
      have h3 := Nat.mul_le_mul_right (8 ^ n) h2
      rw [pow_succ 8 n, pow_succ 25 n]
      have e1 : (n + 1 + 2) ^ 3 * (8 ^ n * 8) = 4 * (2 * (n + 1 + 2) ^ 3 * 8 ^ n) := by ring
      have e2 : 3 * (n + 2) ^ 3 * 8 ^ n = 3 * ((n + 2) ^ 3 * 8 ^ n) := by ring
      omega

/-- Transport of a module structure along an equality of the characteristic. -/
abbrev moduleCast {p q : ℕ} (h : p = q) {M : Type} [AddCommGroup M] (m : Module (ZMod p) M) :
    Module (ZMod q) M := by
  subst h; exact m

local instance finiteSemidirect {N G : Type} [Group N] [Group G] [Finite N] [Finite G]
    (φ : G →* MulAut N) : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G) SemidirectProduct.equivProd.symm

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
  (P : PrimitiveAffineProfile G X)

theorem class_top (c : ℕ) (h : ∀ H : Subgroup G, Nat.card (ConjClasses H) ≤ c) :
    Nat.card (ConjClasses G) ≤ c :=
  (conjugacyClass_card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)).ge.trans (h ⊤)

include P in
theorem class_card_twentySeven (hprimitive : MulAction.IsPreprimitive G X) (x : X)
    (hdegree : Nat.card X = 27) : Nat.card (ConjClasses G) ≤ 12247 := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hp : P.p = 3 := by
    have : Fact P.p.Prime := ⟨P.p_prime⟩
    obtain ⟨k, hk⟩ := P.V_pgroup.exists_card_eq
    rw [P.card_eq x, hdegree] at hk
    have h1 : P.p ∣ 3 ^ 3 := by
      rw [show (3 : ℕ) ^ 3 = P.p ^ k by rw [← hk]; norm_num]
      exact dvd_pow_self _ (by rintro rfl; norm_num at hk)
    exact (Nat.prime_dvd_prime_iff_eq P.p_prime Nat.prime_three).mp (P.p_prime.dvd_of_dvd_pow h1)
  let : IsMulCommutative P.V := P.isMulCommutative hprimitive
  let : CommGroup P.V := inferInstance
  let C := P.elementaryChart hprimitive
  let : Fact P.p.Prime := C.primeFact
  let : AddCommGroup C.V := C.addCommGroup
  let : Module (ZMod P.p) C.V := C.module
  let a : Additive P.V ≃+ C.V := C.equiv.toAdditive
  let : Module (ZMod 3) (Additive P.V) := moduleCast hp (a.module (ZMod P.p))
  have hc := conjugacyClass_card_congr (P.semidirectEquiv x)
  rw [← hc]
  exact TernaryTwentySevenParabolicSubgroupClassBound.class_card_le_twelveTwoFortySeven
    ((P.card_eq x).trans hdegree) (P.complementAction x) (P.complementAction_injective x)

include P in
theorem class_card_sixtyFour (hprimitive : MulAction.IsPreprimitive G X) (x : X)
    (hdegree : Nat.card X = 64) :
    Nat.card (ConjClasses G) ≤ BinarySixtyFourElementSemidirectClassBound.classBudget := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hp : P.p = 2 := PrimitiveAffineBinarySmallClassBound.profile_prime_eq_two_of_degree_pow P x 6
    (by rw [hdegree]; norm_num)
  let : IsMulCommutative P.V := P.isMulCommutative hprimitive
  let : CommGroup P.V := inferInstance
  let C := P.elementaryChart hprimitive
  let : Fact P.p.Prime := C.primeFact
  let : AddCommGroup C.V := C.addCommGroup
  let : Module (ZMod P.p) C.V := C.module
  let a : Additive P.V ≃+ C.V := C.equiv.toAdditive
  let : Module (ZMod P.p) (Additive P.V) := a.module (ZMod P.p)
  have hc := conjugacyClass_card_congr (P.semidirectEquiv x)
  rw [← hc]
  exact class_top _ fun L => BinarySixtyFourElementSemidirectClassBound.subgroup_class_card_le hp
    ((P.card_eq x).trans hdegree) (P.complementAction x) (P.complementAction_injective x) L

theorem budget_numbers : Budget 8 24 ∧ Budget 16 772 ∧ Budget 32 351240 ∧ Budget 9 39 ∧
    Budget 27 12247 ∧ Budget 64 BinarySixtyFourElementSemidirectClassBound.classBudget ∧ Budget 25 15625 := by
  unfold Budget BinarySixtyFourElementSemidirectClassBound.classBudget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;>
    first
    | exact absurd h (by decide)
    | decide +kernel

include P in
/-- The affine case of the budget. -/
theorem affine_budget (hprimitive : MulAction.IsPreprimitive G X) (hn : 5 ≤ Nat.card X) :
    Budget (Nat.card X) (Nat.card (ConjClasses G)) := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hk1 : 1 ≤ Nat.card (ConjClasses G) := Nat.card_pos
  have hkG : Nat.card (ConjClasses G) ≤ Nat.card G :=
    Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective
  obtain ⟨b8, b16, b32, b9, b27, b64, b25⟩ := budget_numbers
  by_cases h128 : 128 ≤ Nat.card X
  · refine budget_of_gap (by omega) hk1 (AffineTopSmallFibreOrderNumerics.binary_product_cube_le _ _ h128 ?_)
    refine hkG.trans ((P.card_le_domain_pow_log x).trans_eq ?_)
    rw [pow_succ, Nat.mul_comm]
  by_cases hprime : (Nat.card X).Prime
  · exact budget_mono (class_top _ fun H =>
      PrimeDegreeAffineAllSubgroupsClassBound.subgroup_class_card_le_degree P x hprime H) (prime_budget hn)
  have : Fact P.p.Prime := ⟨P.p_prime⟩
  obtain ⟨d, hd⟩ := P.V_pgroup.exists_card_eq
  rw [P.card_eq x] at hd
  have hlog : Nat.log P.p (Nat.card X) = d := by rw [hd, Nat.log_pow P.p_prime.one_lt]
  have horder : Nat.card (ConjClasses G) ≤ Nat.card X ^ (d + 1) := by
    have h1 := AffinePrimePowerOrderBound.card_le_degree_mul_prime_log_power P x
    rw [hlog] at h1
    exact hkG.trans (h1.trans_eq (by rw [pow_succ, Nat.mul_comm]))
  have hp2 := P.p_prime.two_le
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · rw [pow_zero] at hd; omega
    · rw [pow_one] at hd; exact hprime (hd ▸ P.p_prime)
  have hd6 : d ≤ 6 := by
    by_contra hlt
    have h1 := (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ d by omega)).trans
      (Nat.pow_le_pow_left hp2 d)
    rw [← hd] at h1
    exact h128 h1
  have hp11 : P.p ≤ 11 := by
    by_contra hlt
    have h1 := (Nat.pow_le_pow_left (show 12 ≤ P.p by omega) 2).trans
      (Nat.pow_le_pow_right (show 0 < P.p by omega) hd2)
    rw [← hd] at h1
    omega
  have hpp := P.p_prime
  have small : Nat.card X = 8 ∨ Nat.card X = 16 ∨ Nat.card X = 32 ∨ Nat.card X = 9 ∨ Nat.card X = 27 ∨
      Nat.card X = 64 ∨ (Nat.card X = 25 ∧ d = 2) ∨ (49 ≤ Nat.card X ∧ d ≤ 3) ∨
      (64 ≤ Nat.card X ∧ d ≤ 4) := by
    generalize Nat.card X = n at *
    generalize P.p = p at *
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      interval_cases p <;> first | decide | (exfalso; revert hpp; decide)
    rcases this with rfl | rfl | rfl | rfl | rfl <;> interval_cases d <;> norm_num at hd <;> omega
  rcases small with h | h | h | h | h | h | ⟨h, rfl⟩ | ⟨h, hd3⟩ | ⟨h, hd4⟩
  · have h1 := class_top _ fun H =>
      PrimitiveAffineBinaryParabolicClassBound.subgroup_class_card_le P hprimitive x (Or.inl h) H
    rw [h] at h1 ⊢
    exact budget_mono h1 b8
  · have h1 := class_top _ fun H =>
      PrimitiveAffineBinaryParabolicClassBound.subgroup_class_card_le P hprimitive x (Or.inr (Or.inl h)) H
    rw [h] at h1 ⊢
    exact budget_mono h1 b16
  · have h1 := class_top _ fun H =>
      PrimitiveAffineBinaryParabolicClassBound.subgroup_class_card_le P hprimitive x (Or.inr (Or.inr h)) H
    rw [h] at h1 ⊢
    exact budget_mono h1 b32
  · have h1 := class_top _ fun H => AffineDegreeNineSubgroupClassGap.subgroup_class_card_le_thirtyNine P x h H
    rw [h]
    exact budget_mono h1 b9
  · have h1 := class_card_twentySeven P hprimitive x h
    rw [h]
    exact budget_mono h1 b27
  · have h1 := class_card_sixtyFour P hprimitive x h
    rw [h]
    exact budget_mono h1 b64
  · rw [h] at horder ⊢
    exact budget_mono horder b25
  · exact budget_of_gap (by omega) hk1 (AffineTopLowDimensionSmallFibreNumerics.binary_fourth_order _ _ h
      (horder.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  · exact budget_of_gap (by omega) hk1 (AffineTopLowDimensionSmallFibreNumerics.binary_fifth_order _ _ h
      (horder.trans (Nat.pow_le_pow_right (by omega) (by omega))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineBudget
