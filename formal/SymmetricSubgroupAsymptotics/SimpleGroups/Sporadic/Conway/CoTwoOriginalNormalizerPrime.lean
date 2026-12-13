import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoOriginalNormalizerTwentyThree
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime

/-! Exact old-callback predicate attachment, with the same inherited
source simplicity and no other theorem parameter. No T1/frontier change. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoOriginalNormalizerPrime
theorem prime_twentyThree [IsSimpleGroup CFSG.Models.Presentations.Co2.Model] :
    SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime
      CFSG.Models.Presentations.Co2.Model 23 := by
  obtain ⟨P, hs, g, hg⟩ := CoTwoOriginalNormalizerTwentyThree.original_closure
  exact ⟨by decide, P, g, (show IsSolvable _ from hs), hg⟩
end SymmetricSubgroupAsymptotics.CoTwoOriginalNormalizerPrime
