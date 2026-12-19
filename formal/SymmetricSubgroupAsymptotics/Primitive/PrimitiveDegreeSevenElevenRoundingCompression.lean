import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSevenSocleQuotient
import SymmetricSubgroupAsymptotics.Primitive.CoprimeCosetPermutationCompression
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveOuterOrderRoundingGap
import SymmetricSubgroupAsymptotics.GroupTheory.LocalSemisimpleRoundingCompression

/-! The actual degree-seven and degree-eleven semisimple quotients admit
strict rounding compression. The boundary orders6 and10 use disjoint
coprime coset actions of degrees5 and7, respectively. No small abstract
group model or primitive correspondence is supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
open OuterWreathPermutationCompression

variable {G : Type} [Group G] [Finite G]

def NonaffineData.degreeSeven_roundingCompression [MulAction G (Fin 7)]
    [FaithfulSMul G (Fin 7)] (D : NonaffineData G (Fin 7)) :
    LocalSemisimpleRoundingCompressionData G 7 := by
  apply Classical.choice
  have hq := D.degreeSeven_quotient_card_le_six
  by_cases h6 : Nat.card (G ⧸ finiteGroupSocle G) = 6
  · obtain ⟨d,hd,hd6,_,f,hf⟩ :=
      CoprimeCosetPermutationCompression.order_six_or_ten_faithful_action (Or.inl h6)
    exact ⟨{
      E := finiteGroupSocle G
      chart := D.chart
      quotientDegree := d
      quotientDegree_pos := hd
      quotientAction := f
      quotientAction_injective := hf
      degree_bound := by decide
      quotientDegree_gap := by rw [hd6 h6]; decide }⟩
  · exact ⟨{
      E := finiteGroupSocle G
      chart := D.chart
      quotientDegree := Nat.card (G ⧸ finiteGroupSocle G)
      quotientDegree_pos := Nat.card_pos
      quotientAction := regularAction _
      quotientAction_injective := regularAction_injective _
      degree_bound := by decide
      quotientDegree_gap := by
        have he : evenWidth 7 = 6 := by decide
        rw [he]
        omega }⟩

end SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
