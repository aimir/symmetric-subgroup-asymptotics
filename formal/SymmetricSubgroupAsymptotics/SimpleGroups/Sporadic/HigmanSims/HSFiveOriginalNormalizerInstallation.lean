import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HSFiveActualNormalizerGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HigmanSimsActualNativeEquivalenceLegacy
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.HSFiveNativeTransport

/-! Actual native and original HS installation, using the existing exact
carrier equivalences. Source-only until the primary serialized checks pass. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HSFiveOriginalNormalizerInstallation
open SolubleSylowNormalizerGeneration HSFiveActualNormalizerGeneration

theorem permutation_model : SolubleSylowNormalizerPrime H 5 := by
  obtain ⟨g, hg⟩ := normalizer_two_conjugates
  refine ⟨Nat.prime_five, sylow, g, soluble_normalizer, ?_⟩
  simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hg

-- The transport along `hs100Equiv` is done in the module file `HSFiveNativeTransport`: here it
-- times out in every form tried (named carriers, an opaque equivalence, 2M heartbeats).
theorem actual_native : SolubleSylowNormalizerPrime CFSG.Blueprint.NativeSporadic.HS 5 :=
  ⟨Nat.prime_five, HSFiveNativeTransport.native_of_hs100 permutation_model.2⟩

-- As in `HigmanSimsActualNumericalPayload`: the original model is a presented group and the native
-- HS is the units of a seed monoid; block needless relator and matrix reduction locally. No
-- carrier, seed or group instance is replaced.
attribute [local irreducible] CFSG.Models.Presentations.HS.relators
  HigmanSimsActualNativeEquivalenceLegacy.equiv
  CFSG.Blueprint.NativeSporadic.seedMonoid CFSG.Blueprint.NativeSporadic.decode
  CFSG.Blueprint.NativeSporadic.HSSeed1 CFSG.Blueprint.NativeSporadic.HSSeed2

/-- From the native HS to every group isomorphic to it (a variable carrier, as in
`HigmanSimsActualNumericalPayload.polymorphic_bounds`). -/
theorem of_native {G : Type} [Group G] (e : G ≃* CFSG.Blueprint.NativeSporadic.HS) :
    SolubleSylowNormalizerPrime G 5 := by
  have hfin : Finite CFSG.Blueprint.NativeSporadic.HS :=
    Finite.of_equiv H CFSG.RankThree.Native.hs100Equiv.symm.toEquiv
  -- The native group instance is given explicitly (`Units.instGroup`), as in
  -- `CFSG.Sporadic.HN.Local.Main.isConj_hnEquiv_iff`; left to unification it times out.
  exact ⟨Nat.prime_five, @HSFiveNativeTransport.comap_body G CFSG.Blueprint.NativeSporadic.HS _
    Units.instGroup hfin e 5 Nat.prime_five actual_native.2⟩

/-- Applied as in `CFSGReduction.higmanSims_modelBounds`. -/
theorem original_model : SolubleSylowNormalizerPrime CFSG.Models.Presentations.HS.Model 5 :=
  of_native (G := CFSG.Models.Presentations.HS.Model) HigmanSimsActualNativeEquivalenceLegacy.equiv

end SymmetricSubgroupAsymptotics.HSFiveOriginalNormalizerInstallation
