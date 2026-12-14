import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoKrylovActualCertificate
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.OddGeneratorNormalizerConjugates
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerPairTransport

/-! Closed source endpoint, pending the primary's literal and generic
kernel gates. Every field is constructed; no cyclicity, old-recognition,
normalizer-solubility or generation callback occurs in the signature. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoTwentyThreeNormalizerPair
open CFSG.Sporadic.SmallF2 CoTwoActualWordBinding

def nativeEquiv : CFSG.Blueprint.NativeSporadic.Co2 ≃* Model :=
  seedEquiv CFSG.Sporadic.Co2.co2Facts.toBaseFacts

theorem card_model : Nat.card Model = 42305421312000 :=
  (Nat.card_congr nativeEquiv.toEquiv).symm.trans CFSG.Sporadic.Co2.card_Co2

theorem product_order : orderOf r = 23 :=
  orderOf_r01 CFSG.Sporadic.Co2.co2Facts (by decide)

theorem valuation : (Nat.card Model).factorization 23 = 1 := by
  rw [card_model]
  have hp : Nat.Prime 23 := by decide
  have hz : (42305421312000 : ℕ) ≠ 0 := by decide
  have h1 := (hp.pow_dvd_iff_le_factorization hz).1
    (by norm_num : 23 ^ 1 ∣ 42305421312000)
  have h2 : ¬ 2 ≤ (42305421312000 : ℕ).factorization 23 := by
    intro h
    have hd := (hp.pow_dvd_iff_le_factorization hz).2 h
    norm_num at hd
  omega

theorem matrix_model_installation :
    ∃ P : Sylow 23 Model,
      Group.IsSolvable (Subgroup.normalizer (P : Set Model)) ∧
        ∃ g : Model, Subgroup.normalizer (P : Set Model) ⊔
          (Subgroup.normalizer (P : Set Model)).map
            (MulAut.conj g).toMonoidHom = ⊤ := by
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  let Q : Subgroup Model := Subgroup.zpowers r
  have hc : Nat.card Q = 23 ^ (Nat.card Model).factorization 23 := by
    rw [Nat.card_zpowers, product_order, valuation, pow_one]
  let P : Sylow 23 Model := Sylow.ofCard Q hc
  have h0 : orderOf (r0 D) = 2 :=
    orderOf_r0 CFSG.Sporadic.Co2.co2Facts (by decide)
  have h1 : orderOf (r1 D) = 5 :=
    orderOf_r1 CFSG.Sporadic.Co2.co2Facts (by decide)
  have ha : r0 D ^ 2 = 1 := by simpa only [h0] using pow_orderOf_eq_one (r0 D)
  have hb : r1 D ^ (2 * 2 + 1) = 1 := by simpa only [h1] using pow_orderOf_eq_one (r1 D)
  have hg := OddGeneratorNormalizerConjugates.normalizer_join_of_mem
    (r0 D) (r1 D) 2 ha hb (closure_r CFSG.Sporadic.Co2.co2Facts) Q
    (OddGeneratorNormalizerConjugates.mem_normalizer_of_le_zpowers r Q le_rfl)
  exact ⟨P, CoTwoKrylovActualCertificate.normalizer_soluble, (r1 D)⁻¹, hg⟩

theorem actual_native :
    ∃ P : Sylow 23 CFSG.Blueprint.NativeSporadic.Co2,
      Group.IsSolvable (Subgroup.normalizer (P : Set CFSG.Blueprint.NativeSporadic.Co2)) ∧
        ∃ g : CFSG.Blueprint.NativeSporadic.Co2,
          Subgroup.normalizer (P : Set CFSG.Blueprint.NativeSporadic.Co2) ⊔
            (Subgroup.normalizer (P : Set CFSG.Blueprint.NativeSporadic.Co2)).map
              (MulAut.conj g).toMonoidHom = ⊤ := by
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨P, hs, g, hg⟩ := matrix_model_installation
  exact SylowNormalizerPairTransport.map (G := Model)
    (H := CFSG.Blueprint.NativeSporadic.Co2) (p := 23) nativeEquiv.symm P hs g hg
end SymmetricSubgroupAsymptotics.CoTwoTwentyThreeNormalizerPair
