import SymmetricSubgroupAsymptotics.Binary.BinaryKernelSingleEvenTopSocleTwo
import SymmetricSubgroupAsymptotics.Binary.OriginalKernelPrimeSectionUniform
import SymmetricSubgroupAsymptotics.Binary.OriginalKernelSectionOddRestriction
import SymmetricSubgroupAsymptotics.GroupTheory.NormalGeneratorExtension

/-! The ternary/single-cubic-top sharing theorem applies to EVERY
original normal quotient through its literal retained kernel section. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelSingleEvenTopOriginalQuotientSocles
open OriginalKernelModuleChart

theorem quotientSocle {G B : Type} [Group G] [Finite G] [Group.IsSolvable G]
    [Group B] [Finite B] (pi : G →* B) (hpi : Function.Surjective pi)
    (A : Rep.{0} (ZMod 2) B) [FiniteDimensional (ZMod 2) A]
    (E : OriginalKernelModuleChart pi A)
    (hu : UniformSubrepresentationGeneratorBound A.ρ 1)
    (k : ℕ) (hcard : Nat.card B∣3^k*2)
    (hB : ∀ M : Subgroup B, M.Normal →
      ∃ x : Fin 2 → B, Subgroup.normalClosure (Set.range x)=M)
    (N : Subgroup G) [N.Normal] : SocleNormalGeneratorBound (G ⧸ N) 2 := by
  letI : Group.IsSolvable (G ⧸ N) := solvable_of_surjective (QuotientGroup.mk'_surjective N)
  let K := E.sectionRepresentation pi A N
  letI : FiniteDimensional (ZMod 2) K := by
    change FiniteDimensional (ZMod 2) (E.sectionModule pi A N)
    infer_instance
  let s := sectionTop pi N hpi
  have hs : Function.Surjective s := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (pi.ker ⊔ N) x
    exact ⟨pi g,sectionTop_apply pi N hpi g⟩
  have hDcard : Nat.card (G ⧸ (pi.ker ⊔ N))∣3^k*2 :=
    (Subgroup.card_dvd_of_surjective (f := s) hs).trans hcard
  have hD : SocleNormalGeneratorBound (G ⧸ (pi.ker ⊔ N)) 2 :=
    normal_generating_tuples_of_surjective s hs hB (finiteGroupSocle _) inferInstance
  exact BinaryKernelSingleEvenTopSocleTwo.socle_two (base pi N) (base_surjective pi N)
    K (E.quotientChart pi A N) (E.sectionUniform_prime pi A N hpi hu) k hDcard hD

end SymmetricSubgroupAsymptotics.BinaryKernelSingleEvenTopOriginalQuotientSocles
