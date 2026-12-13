import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1TwoGroups
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoPSubgroupsNormalizer
namespace SymmetricSubgroupAsymptotics.Co1TwoNormalizerRow
open Co1TwoGroupsRelations Co1TwoGroups SolubleSylowNormalizerGeneration
/-- Only finiteness is inherited from the original callback; there is no
recognition, simple-group, normalizer, order, or generation input. -/
theorem fixed [Finite G] : SolubleSylowNormalizerPrime G 2 :=
  TwoPSubgroupsNormalizer.of_subgroups U V U_two V_two sup_eq_top
end SymmetricSubgroupAsymptotics.Co1TwoNormalizerRow
