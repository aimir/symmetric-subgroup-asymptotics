import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour
import SymmetricSubgroupAsymptotics.SimpleGroups.ExtendedCatalogueClosedNormalizerModels
import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomOddOrderBridge
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourConsumerInstallers

/-! Native G2/F4 route actual defining Sylows into Suzuki's induction.
The genuine upstream FT adapter handles old binary model closures and rawM;
no odd-order or generation theorem is accepted as a new public input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueSolubleGeneration
open CFSGReduction SolubleSylowNormalizerGeneration
open CFSGAxiomMonsterY443ElevenGenerators

variable (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (remaining : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p,SolubleSylowNormalizerPrime i.Model p)

include hclass remaining in
theorem simple_normalizerPairs (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬IsMulCommutative T) : ∃ p,SolubleSylowNormalizerPrime T p := by
  obtain ⟨i,e⟩ := CFSGCatalogueWithNativeGTwoFFour.modelWitness hclass T hn
  cases i with
  | inl old =>
    cases old with
    | inl i =>
      let e0 : T ≃* i.val.Model := e
      letI : Finite i.val.Model := Finite.of_equiv T e0.toEquiv
      letI : IsSimpleGroup i.val.Model := e0.symm.isSimpleGroup
      have hnon : ¬IsMulCommutative i.val.Model :=
        fun hc => hn ((isMulCommutative_congr e0).mpr hc)
      obtain ⟨p,hp⟩ := ExtendedCatalogueClosedNormalizerModels.models_of_remaining
        CFSGAxiomOddOrderBridge.oddOrderSolvability remaining i.val hnon
      exact ⟨p,SolubleSylowNormalizerGeneration.map e0.symm hp⟩
    | inr u =>
      let e0 : T ≃* MonsterY443Derived := e
      letI : Finite MonsterY443Derived := Finite.of_equiv T e0.toEquiv
      exact ⟨2,SolubleSylowNormalizerGeneration.map e0.symm
        (of_goodSylowPrime CFSGAxiomOddOrderBridge.rawDerived_goodSylowPrime)⟩
  | inr j =>
    letI : Finite (CFSGNativeGTwoFFourConsumerInstallers.Model j) := Finite.of_equiv T e.toEquiv
    letI : Finite (CFSGCatalogueWithNativeGTwoFFour.Model (Sum.inr j)) := Finite.of_equiv T e.toEquiv
    obtain ⟨p,hp⟩ := CFSGNativeGTwoFFourConsumerInstallers.goodSylow j
    exact ⟨p,SolubleSylowNormalizerGeneration.map e.symm (of_goodSylowPrime hp)⟩

include hclass remaining in
theorem aschbacherGuralnick : MarkedC4.PublishedAschbacherGuralnickSolubleGeneration :=
  aschbacherGuralnick_of_simple_normalizerPairs (simple_normalizerPairs hclass remaining)

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueSolubleGeneration
