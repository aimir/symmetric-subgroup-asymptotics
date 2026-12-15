import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourConsumerInstallers
import SymmetricSubgroupAsymptotics.Assembly.NativeGTwoFFourLeastIndexThirteen
import SymmetricSubgroupAsymptotics.Assembly.OriginalEightHeadBinaryOuterOrdinaryStep
import SymmetricSubgroupAsymptotics.Primitive.OriginalNonaffineSmallPairBlockOrdinaryStep

/-! Native local factors in the ORIGINAL imprimitive source. The selected
component D, arbitrary root i, actual top, fibre and strict induction are
retained. No original-model recognition or universal rank-two premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OriginalNativeGTwoFFourOrdinaryStep
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]
    (D : NonaffineData block.Component block.Fibre)

private theorem from_pair {M : Type} [Group M]
    (e : D.Simple ≃* M) (hpair : CFSGGeneration.TwoGenerated M)
    (hpacket : ∀ ell : ℕ, LeastProperIndex M ell →
      ell^2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)))
    (hmin : ∀ ell : ℕ, LeastProperIndex M ell → 13 ≤ ell)
    (i : block.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  by_cases hr : 25 ≤ Nat.card block.Fibre
  · exact OriginalNonaffineDisplayedPairBlockOrdinaryStep.genRank_le_ceiling_of_model
      J block D e hpair hpacket i hr hbelow
  · classical
    obtain ⟨S,hS,hcard⟩ := hpair
    let U := S.image e.symm
    have hU : Subgroup.closure (U : Set D.Simple)=⊤ := by
      rw [Finset.coe_image]
      change Subgroup.closure (e.symm.toMonoidHom '' (S : Set M))=⊤
      rw [← MonoidHom.map_closure,hS]
      exact Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective
    have hUc : U.card ≤ 2 := Finset.card_image_le.trans hcard
    obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
    have hactual := CFSGReduction.sufficientSimpleIndexBounds_of_mulEquiv e hpacket ell hell
    have h13 := (hmin ell (CFSGReduction.leastProperIndex_of_mulEquiv e ell hell)).trans
      (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)
    exact OriginalNonaffineSmallPairBlockOrdinaryStep.genRank_le_ceiling_of_degree_band
      J block D i (by omega) (by omega) U hU hUc hbelow ell hell hactual.1 hactual.2

theorem g2_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)
    (i : block.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := e.symm.isSimpleGroup
  exact from_pair J block D e (TauCetiNativeGTwoTwoGeneration.twoGenerated q hv)
    (TauCetiNativeGTwoFFourLeastIndexSquare.g2_sufficient_index q hv)
    (NativeGTwoFFourLeastIndexThirteen.actual_g2_least_index q hv) i hbelow

theorem f4_binary_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid) (hq : q.card=2)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)
    (i : block.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let ea := e.trans (TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK)
  letI := finite_modGL (τ := Tag.F4) (K := d.fixedField)
  letI : IsSimpleGroup (adjointGroup .F4 d.fixedField) := ea.symm.isSimpleGroup
  have hs : MarkedC4.genRank D.Simple ≤ 8 := by
    rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv ea]
    exact NativeFFourFieldTwoOrdinaryCoarse.genRank_le_eight d.fixedField (hK.trans hq)
  have ho : Nat.card (Outer D.Simple) ≤ 2 := by
    rw [CFSGReduction.outer_card_congr ea]
    exact NativeFFourFieldTwoOrdinaryCoarse.outer_card_le_two d.fixedField (hK.trans hq)
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have ha := TauCetiNativeGTwoFFourLeastIndexSquare.transport_least ea ell hell
  have h28 := NativeFFourFieldTwoOrdinaryCoarse.least_index_ge_twenty_eight d.fixedField
    (hK.trans hq) ell ha
  have horder : ell^2 < Nat.card D.Simple := by
    simpa only [Nat.card_congr ea.toEquiv] using!
      NativeGTwoFFourLeastIndexSquare.f4_square d.fixedField ell ha
  exact OriginalEightHeadBinaryOuterOrdinaryStep.genRank_le_ceiling
    J block D i hs ho ell hell h28 horder hbelow

theorem f4_genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)
    (i : block.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n := by
  by_cases hq : q.card=2
  · exact f4_binary_genRank_le_ceiling J block D q hv hq e i hbelow
  · let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
    have hK : Nat.card d.fixedField = q.card :=
      d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
    letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
      rw [hK, TauCeti.PrimePower.card_def]
      exact pow_ne_zero _ q.prime_p.ne_zero)
    have h3 : 3 ≤ q.card := by have hh := Finite.one_lt_card (α := d.fixedField); omega
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := e.symm.isSimpleGroup
    exact from_pair J block D e (TauCetiNativeFFourTwoGenerationExceptTwo.twoGenerated q hv h3)
      (TauCetiNativeGTwoFFourLeastIndexSquare.f4_sufficient_index q hv)
      (NativeGTwoFFourLeastIndexThirteen.actual_f4_least_index q hv h3) i hbelow

end SymmetricSubgroupAsymptotics.OriginalNativeGTwoFFourOrdinaryStep
