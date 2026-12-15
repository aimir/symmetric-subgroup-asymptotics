import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairModelPayload
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour
import SymmetricSubgroupAsymptotics.Assembly.NativeGTwoFFourBoundedSharp
import SymmetricSubgroupAsymptotics.Assembly.NativeGTwoFFourRankBudgets
import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomMonsterY443SmallAction
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleNonpairDegreeTwentyFour

/-! Native small-action cases are paid directly, never identified with an
old pair-family tag. The original small finite menu and each actual e remain
unchanged. Below13 the native cases are genuinely impossible. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueSmallDegreeModels
open PrimitiveSocleRawStructure CFSGReduction
open OriginalNonaffinePairFamiliesBlockOrdinaryStep (PairFamily)
open PrimitiveSocleLargeOneFactorOrdinaryCFSGReduction (RemainingModel)
open TraceySharpHalfDegreeNumerics
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

def PairOrRemaining : Prop :=
  (∃ j : CFSG.Index,PairFamily j ∧ Nonempty (D.Simple≃*j.Model)) ∨
    ∃ j : CFSG.Index,RemainingModel j ∧ Nonempty (D.Simple≃*j.Model)

private theorem old_funnel (i : CFSGCatalogueWithAxiomMonster.Index)
    (e : D.Simple ≃* CFSGCatalogueWithAxiomMonster.Model i) (hr : Nat.card X < 24) :
    PairOrRemaining D := by
  cases i with
  | inl i =>
    let e0 : D.Simple ≃* i.val.Model := e
    by_cases hp : PairFamily i.val
    · exact Or.inl ⟨i.val,hp,⟨e0⟩⟩
    by_cases hf : RemainingModel i.val
    · exact Or.inr ⟨i.val,hf,⟨e0⟩⟩
    have hd := PrimitiveSocleNonpairDegreeTwentyFour.degree_ge_twenty_four_of_nonpair D i.val e0 hp hf
    omega
  | inr u =>
    have hd := CFSGAxiomMonsterY443SmallAction.degree_ge_twentySeven D e
    omega

theorem native_degree_ge_thirteen (j : CFSGNativeGTwoFFourConsumerInstallers.Index)
    (e : D.Simple ≃* CFSGNativeGTwoFFourConsumerInstallers.Model j) : 13 ≤ Nat.card X := by
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hd := PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell
  cases j with
  | finite k => exact NativeFinitePairModelPayload.degree_ge_thirteen D k e
  | g2 q hv =>
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := e.symm.isSimpleGroup
    exact (NativeGTwoFFourLeastIndexThirteen.actual_g2_least_index q hv ell
      (leastProperIndex_of_mulEquiv e ell hell)).trans hd
  | f4 q hv =>
    let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
    have hK : Nat.card d.fixedField = q.card :=
      d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
    letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
      rw [hK, TauCeti.PrimePower.card_def]
      exact pow_ne_zero _ q.prime_p.ne_zero)
    by_cases hq : q.card=2
    · let ea := e.trans (TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK)
      letI : IsSimpleGroup (CFSG.Blueprint.Chevalley.adjointGroup .F4 d.fixedField) := ea.symm.isSimpleGroup
      have h28 := NativeFFourFieldTwoOrdinaryCoarse.least_index_ge_twenty_eight d.fixedField
        (hK.trans hq) ell (TauCetiNativeGTwoFFourLeastIndexSquare.transport_least ea ell hell)
      omega
    · have h3 : 3 ≤ q.card := by have hh := Finite.one_lt_card (α := d.fixedField); omega
      letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := e.symm.isSimpleGroup
      exact (NativeGTwoFFourLeastIndexThirteen.actual_f4_least_index q hv h3 ell
        (leastProperIndex_of_mulEquiv e ell hell)).trans hd

theorem pair_family_or_actual_remaining_of_degree_below_thirteen
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hr : Nat.card X < 13) :
    PairOrRemaining D := by
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass D.Simple D.noncommutative
  cases i with
  | inl i => exact old_funnel D i e (by omega)
  | inr j => have hd := native_degree_ge_thirteen D j e; omega

theorem pair_family_or_actual_remaining_or_paid_of_degree_below_twenty_four
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hr : Nat.card X < 24) :
    PairOrRemaining D ∨ MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass D.Simple D.noncommutative
  cases i with
  | inl i => exact Or.inl (old_funnel D i e hr)
  | inr j =>
    right
    cases j with
    | finite k => exact NativeFinitePairModelPayload.boundedSharp D k e (by omega)
    | g2 q hv => exact NativeGTwoFFourBoundedSharp.g2_genRank_le_sharpFloor D q hv e (by omega)
    | f4 q hv => exact NativeGTwoFFourBoundedSharp.f4_genRank_le_sharpFloor D q hv e (by omega)

theorem factor_packet_or_actual_remaining_of_degree_below_twentySeven
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (hr : Nat.card X<27) :
    (∀ ell : ℕ,LeastProperIndex D.Simple ell → ell^2<Nat.card D.Simple ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer D.Simple))) ∨
      ∃ j : CFSG.Index,RemainingModel j ∧ Nonempty (D.Simple≃*j.Model) := by
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass D.Simple D.noncommutative
  cases i with
  | inl old =>
    cases old with
    | inl i =>
      let e0 : D.Simple ≃* i.val.Model := e
      letI : Finite i.val.Model := Finite.of_equiv D.Simple e0.toEquiv
      letI : IsSimpleGroup i.val.Model := e0.symm.isSimpleGroup
      have hn : ¬IsMulCommutative i.val.Model :=
        fun hc => D.noncommutative ((isMulCommutative_congr e0).mpr hc)
      rcases CFSGSimpleIndexPacketOrTitsSporadic.model_packet_or_remaining i.val hn with hp | hi
      · exact Or.inl (sufficientSimpleIndexBounds_of_mulEquiv e0 hp)
      · exact Or.inr ⟨i.val,hi,⟨e0⟩⟩
    | inr u => have hd := CFSGAxiomMonsterY443SmallAction.degree_ge_twentySeven D e; omega
  | inr j => exact Or.inl (NativeGTwoFFourRankBudgets.factor_packet D j e)

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueSmallDegreeModels
