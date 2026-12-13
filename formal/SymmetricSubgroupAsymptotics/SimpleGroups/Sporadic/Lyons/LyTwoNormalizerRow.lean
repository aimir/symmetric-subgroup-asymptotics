import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyTwoSubgroups
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoPSubgroupsNormalizer
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.LyTwoNormalizerRow
open SolubleSylowNormalizerGeneration

theorem fixed [Finite LyTwoGroupsRelations.G] :
    SolubleSylowNormalizerPrime LyTwoGroupsRelations.G 2 :=
  TwoPSubgroupsNormalizer.of_subgroups LyTwoSubgroups.V LyTwoSubgroups.Uc
    LyTwoSubgroups.V_two LyTwoSubgroups.Uc_two LyTwoSubgroups.sup_eq_top

end SymmetricSubgroupAsymptotics.LyTwoNormalizerRow
