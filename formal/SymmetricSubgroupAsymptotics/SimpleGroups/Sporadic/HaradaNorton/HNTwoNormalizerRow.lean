import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNTwoSubgroups
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoPSubgroupsNormalizer
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HNTwoNormalizerRow
open SolubleSylowNormalizerGeneration

theorem fixed [Finite HNTwoGroupsRelations.G] :
    SolubleSylowNormalizerPrime HNTwoGroupsRelations.G 2 :=
  TwoPSubgroupsNormalizer.of_subgroups HNTwoSubgroups.V HNTwoSubgroups.Ut
    HNTwoSubgroups.V_two HNTwoSubgroups.Ut_two HNTwoSubgroups.sup_eq_top

end SymmetricSubgroupAsymptotics.HNTwoNormalizerRow
