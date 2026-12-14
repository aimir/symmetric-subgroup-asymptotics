import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3TwoSubgroups
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3CfFourSound
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoPSubgroupsNormalizer
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co3TwoNormalizerRow
open SolubleSylowNormalizerGeneration

theorem fixed [Finite Co3TwoGroupsRelations.G] :
    SolubleSylowNormalizerPrime Co3TwoGroupsRelations.G 2 :=
  TwoPSubgroupsNormalizer.of_subgroups Co3TwoSubgroups.U Co3TwoSubgroups.V
    Co3TwoSubgroups.U_two (Co3TwoSubgroups.V_two Co3CfFourSound.cf_four)
    Co3TwoSubgroups.sup_eq_top

end SymmetricSubgroupAsymptotics.Co3TwoNormalizerRow
