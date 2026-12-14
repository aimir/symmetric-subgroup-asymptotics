import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowTwoNormalizerSoluble
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime
set_option autoImplicit false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.TwoPSubgroupsNormalizer
open SolubleSylowNormalizerGeneration

theorem of_subgroups {G : Type*} [Group G] [Finite G]
    (U V : Subgroup G) (hU : IsPGroup 2 U) (hV : IsPGroup 2 V)
    (hgen : U ⊔ V = ⊤) : SolubleSylowNormalizerPrime G 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hUP⟩ := hU.exists_le_sylow
  obtain ⟨Q, hVQ⟩ := hV.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have hPQ : (P : Subgroup G).map (MulAut.conj g).toMonoidHom = Q := by
    have h := congrArg (fun S : Sylow 2 G => (S : Subgroup G)) hg
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
    exact h
  let N := Subgroup.normalizer (P : Set G)
  have hUN : U ≤ N := hUP.trans Subgroup.le_normalizer
  have hVN : V ≤ N.map (MulAut.conj g).toMonoidHom := by
    apply hVQ.trans
    rw [← hPQ]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have htop : N ⊔ N.map (MulAut.conj g).toMonoidHom = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact sup_le (hUN.trans le_sup_left) (hVN.trans le_sup_right)
  refine ⟨Nat.prime_two, P, g, SylowTwoNormalizerSoluble.soluble P, ?_⟩
  simpa only [Subgroup.closure_union, Subgroup.closure_eq] using htop
end SymmetricSubgroupAsymptotics.TwoPSubgroupsNormalizer
