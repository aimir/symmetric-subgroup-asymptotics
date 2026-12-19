import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientPrimitiveTernaryWeights
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineSmallTernaryConsumers
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScottProof

/-! The unchanged final primitive chief-weight and three-tenths interfaces
from the sufficient internal simple-index boundary. The large composition
length tail and the actual affine alternatives are exactly the existing
proved consumers; every original chief series is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics
open PrimitiveSocleRawStructure


theorem primitiveDegreeNine_chiefWeight_oneThird_of_sufficient
    (hindex : SufficientSimpleIndexBounds)
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [MulAction.IsPreprimitive G X] [Nontrivial X]
    (h9 : Nat.card X=9) (c : ActualChiefSeries G) :
    3*actualChiefSeriesTernaryWeight c≤Nat.card X := by
  cases Classical.choice (publishedONanScottStructure G X) with
  | inl D =>
      have h := D.small_ternaryChiefWeight_threeTenths_of_sufficient hindex (by omega) c
      omega
  | inr P => exact P.degreeNine_ternaryChiefWeight_oneThird inferInstance h9 c


end SymmetricSubgroupAsymptotics
