module

public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoThreeOuterOrder
public import CFSG.LieType.Chevalley.EvenF4AutomorphismNormalForm
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenAutomorphisms
public import CFSG.LocalAnalysis.ComponentInitial.DiagonalSemilinear

@[expose] public section

/-! All-characteristic native G2/F4 outer-order bounds from genuine upstream
normal forms. Ordinary cases have outer order f; the exceptional G2/3 and
F4/2 cases have outer order 2f. No historical-model premise occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourOuterOrder
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.UnbalancedCatalog CFSG.LocalAnalysis.ComponentInitial

 def quotientEquiv {G A : Type} [Group G] [Group A]
    (Θ : MulAut G →* A) (hs : Function.Surjective Θ) (hk : Θ.ker = inner G) :
    Outer G ≃* A :=
  (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Θ hs)

 theorem g2_card_le (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = p ^ f)
    (hthree : 3 ≤ p ^ f) : Nat.card (Outer (adjointGroup .G2 K)) ≤ 2 * f := by
  by_cases h3 : p = 3
  · subst p
    letI : CharP K 3 := finite_field_prime_power_characteristic hp hf hK
    exact le_of_eq (TauCetiNativeGTwoThreeOuterOrder.outer_card K f hf hK)
  · have hdata : ∃ Θ : MulAut (adjointGroup .G2 K) →* (K ≃+* K),
        Function.Surjective Θ ∧ Θ.ker = inner (adjointGroup .G2 K) := by
      by_cases h2 : p = 2
      · subst p
        have hf2 : 2 ≤ f := by
          by_contra hh
          have hf1 : f = 1 := by omega
          norm_num [hf1] at hthree
        obtain ⟨Θ, _, hs, hk, _⟩ := (even_G2_exact_automorphism_normal_form hf2 K hK).2
        exact ⟨Θ, hs, hk⟩
      · obtain ⟨Θ, _, hs, hk, _⟩ :=
          (odd_F4_and_nonexceptional_G2_automorphism_normal_form hp h2 hf K hK .G2
            (Or.inr ⟨rfl, h3⟩)).2
        exact ⟨Θ, hs, hk⟩
    obtain ⟨Θ, hs, hk⟩ := hdata
    have hc : Nat.card (Outer (adjointGroup .G2 K)) = f := by
      rw [Nat.card_congr (quotientEquiv Θ hs hk).toEquiv]
      exact (card_ringAut_and_isCyclic hp K hK).1
    omega

 theorem f4_card_le (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = p ^ f) :
    Nat.card (Outer (adjointGroup .F4 K)) ≤ 2 * f := by
  by_cases h2 : p = 2
  · subst p
    letI : CharP K 2 := finite_field_prime_power_characteristic hp hf hK
    obtain ⟨Θ, _, hs, hk⟩ := (even_F4_exact_automorphism_normal_form hf K hK).2.2.1
    have hc : Nat.card (Outer (adjointGroup .F4 K)) = 2 * f := by
      change Nat.card (Outer (adjointGroup ReeTag.F4.tag K)) = 2 * f
      rw [Nat.card_congr (quotientEquiv Θ hs hk).toEquiv]
      change Nat.card (ZMod (2 * f)) = 2 * f
      exact Nat.card_zmod _
    exact le_of_eq hc
  · obtain ⟨Θ, _, hs, hk, _⟩ :=
      (odd_F4_and_nonexceptional_G2_automorphism_normal_form hp h2 hf K hK .F4
        (Or.inl rfl)).2
    have hc : Nat.card (Outer (adjointGroup .F4 K)) = f := by
      rw [Nat.card_congr (quotientEquiv Θ hs hk).toEquiv]
      exact (card_ringAut_and_isCyclic hp K hK).1
    omega

end SymmetricSubgroupAsymptotics.NativeGTwoFFourOuterOrder
