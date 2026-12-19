import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryThreeInvariantSubspaceClassBound
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryThreeFunctionalStabilizerClassBound
import SymmetricSubgroupAsymptotics.GroupTheory.AbelianSemidirectDualStabilizerClassBound
import SymmetricSubgroupAsymptotics.GroupTheory.AbelianSemidirectPlaneKernelClassBound
import SymmetricSubgroupAsymptotics.GroupTheory.OrderNineAutomorphismClassBound

/-! A uniform actual ternary27 subgroup bound. Full translation
intersection uses the SAME nonzero dual stabilizers. A nontrivial proper
intersection is an actual line or plane and its projected complement
retains the scalar quotient; a trivial intersection keeps the original
linear-group order bound. No subgroup splitting or subgroup census is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TernaryTwentySevenParabolicSubgroupClassBound
open SemidirectSubgroupOverKernel
open OrderNineAutomorphismClassBound (automorphismLinear automorphismLinear_injective)
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {N G : Type} [CommGroup N] [Group G] [Finite N] [Finite G]
    [Module (ZMod 3) (Additive N)]

private theorem complement_class_card_le (hN : Nat.card N=27)
    (φ : G →* MulAut N) (hφ : Function.Injective φ) :
    Nat.card (ConjClasses G)≤11232 := by
  let ρ := (automorphismLinear (N:=N)).comp φ
  have hρ : Function.Injective ρ := (automorphismLinear_injective (N:=N)).comp hφ
  letI : Finite (Additive N ≃ₗ[ZMod 3] Additive N) := Finite.of_injective
    (fun f : Additive N ≃ₗ[ZMod 3] Additive N => (f : Additive N → Additive N))
    DFunLike.coe_injective
  exact (Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective).trans
    ((Nat.card_le_card_of_injective ρ hρ).trans_eq
      (TernaryThreeInvariantSubspaceClassBound.linearEquiv_card_eq_elevenTwoThirtyTwo
        (K:=ZMod 3) (V:=Additive N) (Nat.card_zmod 3) hN))

omit [Module (ZMod 3) (Additive N)] in
private theorem proper_subgroup_card_le_nine (hN : Nat.card N=27)
    (C : Subgroup N) (hC : C≠⊤) : Nat.card C≤9 := by
  have hd : Nat.card C∣(3:ℕ)^3 := by
    simpa only [hN,show (3:ℕ)^3=27 by decide] using! C.card_subgroup_dvd_card
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have hi2 : i≤2 := by
    by_contra h
    have hi3 : i=3 := by omega
    apply hC
    apply C.eq_top_of_card_eq
    simpa only [he,hi3,show (3:ℕ)^3=27 by decide] using! hN.symm
  exact he.le.trans (by
    calc
      (3:ℕ)^i≤3^2 := Nat.pow_le_pow_right (by decide) hi2
      _=9 := by decide)

theorem class_card_le_twelveTwoFortySeven (hN : Nat.card N=27)
    (φ : G →* MulAut N) (hφ : Function.Injective φ) :
    Nat.card (ConjClasses (N ⋊[φ] G))≤12247 := by
  letI : FiniteDimensional (ZMod 3) (Additive N) := Module.Finite.of_finite
  let ρ := (automorphismLinear (N:=N)).comp φ
  have hcompat (g : G) (n : N) : ρ g (Additive.ofMul n)=Additive.ofMul (φ g n) := rfl
  have hdual : Nat.card (Module.Dual (ZMod 3) (Additive N))=27 := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 3),Subspace.dual_finrank_eq,
      ←Module.natCard_eq_pow_finrank (K:=ZMod 3) (V:=Additive N)]
    exact hN
  have hs := AbelianSemidirectDualStabilizerClassBound.class_card_le_add_punctured_bound
    φ ρ hcompat 39 (TernaryThreeFunctionalStabilizerClassBound.class_card_le_thirtyNine
      (Nat.card_zmod 3) hN φ hφ ρ hcompat)
  have ht := complement_class_card_le hN φ hφ
  rw [hdual] at hs
  omega

end SymmetricSubgroupAsymptotics.TernaryTwentySevenParabolicSubgroupClassBound
