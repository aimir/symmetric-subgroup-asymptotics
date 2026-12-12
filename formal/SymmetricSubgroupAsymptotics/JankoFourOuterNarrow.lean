module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Blueprint.Catalog
public import CFSG.Sporadic.J4
public import CFSG.LocalAnalysis.ComponentInitial.SelfCentralizingCoreAutomorphisms
public import CFSG.Sporadic.Schreier.J4SSylowBase1
public import CFSG.Sporadic.Schreier.J4SThree
public import CFSG.Sporadic.Schreier.J4SCatalogU
public import CFSG.Sporadic.Schreier.J4SOuter
public import CFSG.Sporadic.Schreier.J4SOuterBase
public import CFSG.Sporadic.Schreier.J4SLocalNodes
public import CFSG.Sporadic.Schreier.J4SAut
public import CFSG.Sporadic.Schreier.J4SSylow
public import CFSG.Sporadic.Schreier.J4SKernelBase1

/- |Out(J4)| = 1 with J4-only imports (2026-12-06, Erdős 1162 port to Lean 4.35).

`CFSG.AGLEmbedding.card_outer_J4` (in `CFSG.LocalAnalysis.AGLEmbedding.SporadicBetaSmall2`) uses
`CFSG.RankThree.PartTwo.Sec4.inputs47Core_outJ4` (in `Item47CoreOut`), whose module also imports
`CFSG.Sporadic.ONOddCore.OuterOrder` for O'Nan; the O'Nan data modules there exceed the
3600 s compiler wall limit. The three declarations below are verbatim copies of those two proofs
and of `Item47CoreOut.not_three_dvd_card_outer_J`, with the J4 lemmas imported directly. -/

public section

namespace SymmetricSubgroupAsymptotics.JankoFourOuterNarrow

open CFSG CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.LocalAnalysis.ComponentInitial in
theorem not_three_dvd_card_outer_J :
    ¬ 3 ∣ Nat.card (Outer J) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hCp : ¬ 3 ∣ Nat.card (pointwiseFixingAut H) := by
    intro h
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp
      CTU_J4_pointwise_local_binary_subgroup_automorphism_kernel_is_two_group.2
    rw [hk] at h
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h) (by norm_num)
  exact not_dvd_card_outer_of_sylow_bound (by norm_num : 3 ≠ 2) S0Sylow N H
    (by rw [S0Sylow_coe]; exact N_le_S0) (by rw [S0Sylow_coe]; exact S0_le_H) isPGroup_N
    normalizer_N QT_unique_J4_local_normal_module_irreducible.2.2.2.2.2.2.2.2.2.le hCp
    (R3E_J4_Sylow_two_automorphism_group_is_two_group S0Sylow).2

theorem inputs47Core_outJ4 :
    ¬ 3 ∣ Nat.card (Outer (Blueprint.NativeSporadic.Carrier .J4)) := by
  have h := @CFSG.Sporadic.J4Schreier.card_outer_congr NativeSporadic.J4 CFSG.Sporadic.J4.J _
    (Subgroup.toGroup CFSG.Sporadic.J4.J)
    (CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat)
  change ¬ 3 ∣ Nat.card (Outer NativeSporadic.J4)
  rw [h]
  exact not_three_dvd_card_outer_J

open CFSG.ComponentClassification.OuterAutomorphisms

theorem card_outer_J4 :
    Nat.card (Outer (NativeSporadic.Carrier .J4)) = 1 := by
  have hodd := CFSG.Sporadic.J4Schreier.outer_carrier_J4_odd
  have h3 := inputs47Core_outJ4
  have hT : Nonempty (NativeSporadic.Carrier .J4 ≃* NativeSporadic.J4) := ⟨MulEquiv.refl _⟩
  have h23 := (CFSG.Sporadic.J4Schreier.R3E_J4_outer_automorphism_group_no_large_primes hT).1
  by_contra hne
  have hd := Nat.minFac_dvd (Nat.card (Outer (NativeSporadic.Carrier .J4)))
  rcases h23 _ (Nat.minFac_prime hne) hd with h | h <;> rw [h] at hd
  · exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 hd)
  · exact h3 hd

end SymmetricSubgroupAsymptotics.JankoFourOuterNarrow
