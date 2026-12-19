import SymmetricSubgroupAsymptotics.Markers.MarkedC4ActualEarlierNumerical
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveCatalogueClassificationAssembly

/-! Conditional T1 catalogue composition using the proved marked moment,
without a project-owned RDT reduction input. The literal primitive catalogue
and affine-source construction remain explicit, unchanged obligations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

def PreE7RankTailSourceOrYonedaTopData.toResidualChoiceMarked
    (lit : PreE7CharacterLiterature) (hgen : PermutationSubgroupGeneratorBound)
    (hM4 : GlobalMarkedC4MomentBound) {w : ℕ} {U : PreE7NonPairActionClass w}
    (D : PreE7RankTailSourceOrYonedaTopData w U) :
    PreE7NumericalRankTailResidualChoice w U :=
  match D with
  | .inl source => .emptyOfActionOwner U (source.toActionOwnerMarked lit hgen hM4)
  | .inr (.inl cells) => .ofNumericalResidualJointTopCells cells.toJointTopCellSourceData
  | .inr (.inr residual) => residual

end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
