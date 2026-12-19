import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzSelectedProductPrimeThirteen
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRuPrimeThirteenBoundedSharp

/-! The literal Suz AB/e0 prime-period certificate supplies13 dividing
the SAME original matrix model. Its checked actual two-generator theorem
then feeds the generic normalizer consumer; no whole matrix/group order
or outer budget is assumed. This extends the large-prime tag internally. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp
open PrimitiveSocleRawStructure CFSGReduction TraceySharpHalfDegreeNumerics

-- The checked Co3 installer uses this same opacity boundary: this file
-- transports group data, so array decoding must not enter group-instance
-- comparison. These remain the original literal definitions.
attribute [local irreducible] CFSG.Models.MatrixData.matrix
  CFSG.Models.MatrixData.generators CFSG.Models.MatrixGroups.Suz.rows1
  CFSG.Models.MatrixGroups.Suz.rows2

private theorem noncommutative_transport {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hn : ¬IsMulCommutative A) : ¬IsMulCommutative B := by
  intro hc
  apply hn
  apply IsMulCommutative.of_comm
  intro a b
  apply e.injective
  rw [map_mul,map_mul]
  exact hc.is_comm.comm (e a) (e b)

private theorem pair_head_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (hpair : CFSGGeneration.TwoGenerated B) : MarkedC4.genRank A ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := CFSGGeneration.of_mulEquiv e.symm hpair
  exact (MarkedC4.genRank_le hS).trans hcard

def ExpandedLargePrimePairTag (s : CFSG.Sporadic) : Prop :=
  PrimitiveSocleRuPrimeThirteenBoundedSharp.ExpandedLargePrimePairTag s ∨ s=.suz

theorem not_suz_of_degree_le_ten
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (D : NonaffineData G X) (hsmall : Nat.card X ≤ 10)
    (e : D.Simple ≃* CFSG.Models.MatrixGroups.Suz.Model) : False := by
  have hn : ¬IsMulCommutative CFSG.Models.MatrixGroups.Suz.Model :=
    @noncommutative_transport D.Simple CFSG.Models.MatrixGroups.Suz.Model D.group
      (inferInstance : Group CFSG.Models.MatrixGroups.Suz.Model) e D.noncommutative
  have hd := PrimitiveSocleElevenPointTitsExclusion.simple_card_dvd_degree_factorial D
  rw [Nat.card_congr e.toEquiv] at hd
  have h13 : 13 ≤ Nat.card X := (show Nat.Prime 13 by decide).dvd_factorial.mp
    ((CFSGSuzSelectedProductPrimeThirteen.thirteen_dvd_card hn).trans hd)
  omega

end SymmetricSubgroupAsymptotics.PrimitiveSocleSuzPrimeThirteenBoundedSharp
