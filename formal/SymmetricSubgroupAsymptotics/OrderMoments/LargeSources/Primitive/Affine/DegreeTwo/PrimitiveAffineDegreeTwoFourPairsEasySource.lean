
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsEasySource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7SmallAdditiveTemplate
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairQuotientPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairSummedSource
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoSmallAdditiveRawEnvelope
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoY1RawEnvelope

/-!
# Weighted sources: `PrimitiveAffineDegreeTwoFourPairsEasySource`

The weighted large residual sector needs the classification sources of `PrimitiveAffineDegreeTwoFourPairsEasySource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffineDegreeTwoFourPairsEasySource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffineDegreeTwoFourPairsEasySource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding CertifiedFourPairEasyModel CertifiedFourPairEasyModel.quotientSummedEnvelope CertifiedFourPairEasyModel.quotientSummedPackage CertifiedFourPairEasyModel.source PreE7AbstractS4Source PreE7AbstractS4Source.toRankTailOwnerSource PreE7CompleteSourceNumericalData PreE7DegreeTwoPairQuotientSummedEnvelope PreE7DegreeTwoPairQuotientSummedEnvelope.R PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.coldCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.comapEquiv PreE7DegreeTwoPairQuotientSummedEnvelope.eta PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw PreE7DegreeTwoPairQuotientSummedEnvelope.exceptionalRaw_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.finiteR PreE7DegreeTwoPairQuotientSummedEnvelope.groupR PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient PreE7DegreeTwoPairQuotientSummedEnvelope.mainCoefficient_nonneg PreE7DegreeTwoPairQuotientSummedEnvelope.summed PreE7DegreeTwoPairQuotientSummedEnvelope.theta PreE7DegreeTwoPairQuotientSummedPackage PreE7DegreeTwoPairQuotientSummedPackage.action PreE7DegreeTwoPairQuotientSummedPackage.action_injective PreE7DegreeTwoPairQuotientSummedPackage.comapEquiv PreE7DegreeTwoPairQuotientSummedPackage.envelope PreE7DegreeTwoPairQuotientSummedPackage.v PreE7DegreeTwoPairSummedSource PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_le_D PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.T_nonneg PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.delta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.eta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.parameters PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.summed PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.theta PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.AdditiveNumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.NumericalMargin PreE7DegreeTwoPairSummedSource.NumericalMargin.D PreE7DegreeTwoPairSummedSource.NumericalMargin.D_nonneg PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha PreE7DegreeTwoPairSummedSource.NumericalMargin.alpha_eq PreE7DegreeTwoPairSummedSource.NumericalMargin.combinedEta PreE7DegreeTwoPairSummedSource.NumericalMargin.combined_summed PreE7DegreeTwoPairSummedSource.NumericalMargin.cutoff PreE7DegreeTwoPairSummedSource.NumericalMargin.delta PreE7DegreeTwoPairSummedSource.NumericalMargin.exceptional PreE7DegreeTwoPairSummedSource.NumericalMargin.parameters PreE7DegreeTwoPairSummedSource.NumericalMargin.total_growth PreE7DegreeTwoPairSummedSource.NumericalMargin.width_upper PreE7DegreeTwoPairSummedSource.R PreE7DegreeTwoPairSummedSource.action PreE7DegreeTwoPairSummedSource.action_injective PreE7DegreeTwoPairSummedSource.coldCoefficient PreE7DegreeTwoPairSummedSource.eta PreE7DegreeTwoPairSummedSource.exceptionalRaw PreE7DegreeTwoPairSummedSource.exceptionalScalar PreE7DegreeTwoPairSummedSource.finiteR PreE7DegreeTwoPairSummedSource.groupR PreE7DegreeTwoPairSummedSource.mainCoefficient PreE7DegreeTwoPairSummedSource.summed PreE7DegreeTwoPairSummedSource.theta PreE7DegreeTwoPairSummedSource.toResidualChoice PreE7DegreeTwoPairSummedSource.toResidualChoiceAdditive PreE7DegreeTwoPairSummedSource.v PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleDirectCompleteSourceData PreE7SmallAdditiveData PreE7SmallAdditiveData.quotientSummedEnvelope PreE7Y1ActionCertificate.quotientSummedEnvelope
/-- The old type `CertifiedFourPairEasyModel`. Its weighted methods live in this namespace. -/
abbrev CertifiedFourPairEasyModel := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel

namespace CertifiedFourPairEasyModel
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.CertifiedFourPairEasyModel hiding quotientSummedEnvelope quotientSummedPackage source
open Equiv
/-- The compressed literal complete-quotient envelope underlying each easy
owner.  LIN and `S4` use their small comparator; Y1 retains its cold/hot
rank-tail split. -/
noncomputable def quotientSummedEnvelope
    (lit : PreE7CharacterLiterature)
    {U : PreE7NonPairActionClass 8}
    (M : CertifiedFourPairEasyModel U) :
    PreE7DegreeTwoPairQuotientSummedEnvelope (preE7NonPairAction 8 U) :=
  match M with
  | .linear (.gl e h) => _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData.quotientSummedEnvelope (D := (linGLModel U e h).toData)
  | .linear (.sl e h) => _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData.quotientSummedEnvelope (D := (linSLModel U e h).toData)
  | .abstractSymmetricFour e =>
      _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData.quotientSummedEnvelope (D := (abstractS4Model e).toData)
  | .repeatedNaturalA4 S => _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7Y1ActionCertificate.quotientSummedEnvelope (S := S) lit

/-- The compressed raw row together with its actual faithful comparator
action.  In the Y1 rank-tail row the comparator is trivial, so its faithful
action is padded to two fixed points for the common growing-comparator
interface. -/
noncomputable def quotientSummedPackage
    (lit : PreE7CharacterLiterature)
    {U : PreE7NonPairActionClass 8}
    (M : CertifiedFourPairEasyModel U) :
    PreE7DegreeTwoPairQuotientSummedPackage
      (preE7NonPairAction 8 U) := by
  cases M with
  | linear S =>
      cases S with
      | gl e h =>
          let D := (linGLModel U e h).toData
          exact
            { envelope := _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData.quotientSummedEnvelope (D := D)
              v := D.degree
              action := D.action
              action_injective := D.action_injective }
      | sl e h =>
          let D := (linSLModel U e h).toData
          exact
            { envelope := _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData.quotientSummedEnvelope (D := D)
              v := D.degree
              action := D.action
              action_injective := D.action_injective }
  | abstractSymmetricFour e =>
      let D := (abstractS4Model e).toData
      exact
        { envelope := _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData.quotientSummedEnvelope (D := D)
          v := D.degree
          action := D.action
          action_injective := D.action_injective }
  | repeatedNaturalA4 S =>
      exact
        { envelope := _root_.SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7Y1ActionCertificate.quotientSummedEnvelope (S := S) lit
          v := 2
          action := (1 : PUnit →* Equiv.Perm (Fin 2))
          action_injective := by
            change Function.Injective (1 : PUnit →* Equiv.Perm (Fin 2))
            intro x y _
            exact Subsingleton.elim x y }

/-- Dispatch only to owner constructors whose numerical packages are
already checked independently of the four-pair classification. -/
noncomputable def source
    {U : PreE7NonPairActionClass 8}
    (M : CertifiedFourPairEasyModel U) :
    PreE7RankTailSourceOrYonedaTopData 8 U :=
  match M with
  | .linear S =>
      .inl (.ordinary .lin (.small (preE7_lin_numericalData 8 U S)))
  | .abstractSymmetricFour e =>
      .inl (.ordinary .s4 (.small (abstractS4NumericalData e)))
  | .repeatedNaturalA4 S => .inl (.y1 S)

end CertifiedFourPairEasyModel
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
