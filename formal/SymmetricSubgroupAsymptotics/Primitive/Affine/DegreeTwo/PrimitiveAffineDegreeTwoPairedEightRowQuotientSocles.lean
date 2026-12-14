import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow1To16NormalStates
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightTop
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRowNaturalModule
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairTopStructuralAnchor
import SymmetricSubgroupAsymptotics.GroupTheory.NormalChainSocleGenerators
import Mathlib.Order.Fin.Basic
import SymmetricSubgroupAsymptotics.Primitive.SocleNormalGeneratorNumber
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameRow0To9NormalCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.NormalChainCoverSocleGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.FiniteNormalStateSocleTable
import SymmetricSubgroupAsymptotics.Primitive.Affine.FiniteNormalJoinTwoGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop8To10NormalCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop17NormalCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow19To21NormalStates
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameRow20To29NormalCertificate
section

/-!
# Quotient socles and Schur data for paired-eight row 1

The shared row-0 normal-word registry has six states.  This file checks the
relative minimal-normal lattice and a uniformly padded two-position normal
generator for the socle above each state.  It transports those data to the
literal degree-eight top and combines them with the independently checked
natural-module generator theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoPairedEightRow1QuotientSocles


abbrev Source := SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0TopCertificate.Source
local instance sourceGroup : Group Source := SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0TopCertificate.group

private def rowState (i : Fin 6) : Subgroup Source :=
  Subgroup.closure (Set.range (SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0NormalCertificate.stateGenerators i))

private theorem rowState_injective : Function.Injective rowState :=
  SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NormalStates.state_injective

noncomputable def rowRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0NormalCertificate.topConjugacy.toCardinalCover SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0NormalCertificate.topAmbient
    SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0NormalCertificate.stateGenerators SymmetricSubgroupAsymptotics.PrimitiveAffineEightFrameRow0NormalCertificate.data rowState_injective

noncomputable def topRegistry : FiniteNormalStateRegistry SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.Top :=
  rowRegistry.mapEquiv SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.actionEquiv

private abbrev RR := rowRegistry

private theorem rowRegistry_state (i : Fin 6) :
    RR.state i = rowState i := rfl

private def RowIsMinimalStateAbove (base j : Fin 6) : Prop :=
  rowState base < rowState j ∧
    ∀ k : Fin 6, rowState base < rowState k →
      rowState k ≤ rowState j → rowState k = rowState j

private abbrev MaskLE (i j : Fin 6) : Prop :=
  SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NormalStates.MaskLE i j

private theorem rowState_le_iff_maskLE (i j : Fin 6) :
    rowState i ≤ rowState j ↔ MaskLE i j :=
  SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NormalStates.state_le_iff_maskLE i j

private abbrev MaskMinimalStateAbove (base j : Fin 6) : Prop :=
  MaskLE base j ∧ ¬ MaskLE j base ∧
    ∀ k : Fin 6, (MaskLE base k ∧ ¬ MaskLE k base) →
      MaskLE k j → k = j

private theorem rowMinimal_iff_maskMinimal (base j : Fin 6) :
    RowIsMinimalStateAbove base j ↔ MaskMinimalStateAbove base j := by
  constructor
  · rintro ⟨hstrict, hminimal⟩
    refine ⟨(rowState_le_iff_maskLE base j).mp hstrict.1, ?_, ?_⟩
    · intro hback
      exact hstrict.2 ((rowState_le_iff_maskLE j base).mpr hback)
    · intro k hk hkj
      apply rowState_injective
      apply hminimal k
      · exact ⟨(rowState_le_iff_maskLE base k).mpr hk.1,
          fun h ↦ hk.2 ((rowState_le_iff_maskLE k base).mp h)⟩
      · exact (rowState_le_iff_maskLE k j).mpr hkj
  · rintro ⟨hforward, hback, hminimal⟩
    refine ⟨⟨(rowState_le_iff_maskLE base j).mpr hforward,
        fun h ↦ hback ((rowState_le_iff_maskLE j base).mp h)⟩, ?_⟩
    intro k hk hkj
    exact congrArg rowState (hminimal k
      ⟨(rowState_le_iff_maskLE base k).mp hk.1,
        fun h ↦ hk.2 ((rowState_le_iff_maskLE k base).mpr h)⟩
      ((rowState_le_iff_maskLE k j).mp hkj))

private theorem rowRegistry_minimal_iff (base j : Fin 6) :
    RR.IsMinimalStateAbove base j ↔ RowIsMinimalStateAbove base j := by
  rfl

private def carrierState (i : Fin 6) : Fin 6 :=
  ![3, 3, 5, 5, 5, 5] i

private theorem carrier_components_le : ∀ i : Fin 6,
    MaskLE i (carrierState i) ∧
      ∀ j : Fin 6, MaskMinimalStateAbove i j →
        MaskLE j (carrierState i) := by
  decide +kernel

private theorem carrier_le_of_components : ∀ i k : Fin 6,
    MaskLE i k →
      (∀ j : Fin 6, MaskMinimalStateAbove i j → MaskLE j k) →
        MaskLE (carrierState i) k := by
  decide +kernel

private def state0Generators : Fin 2 → Source := ![⟨4⟩, ⟨3⟩]
private def state1Generators : Fin 2 → Source := ![⟨2⟩, ⟨0⟩]
private def state2Generators : Fin 2 → Source := ![⟨12⟩, ⟨7⟩]
private def state3Generators : Fin 2 → Source := ![⟨7⟩, ⟨0⟩]
private def state4Generators : Fin 2 → Source := ![⟨4⟩, ⟨0⟩]
private def state5Generators : Fin 2 → Source := ![⟨0⟩, ⟨0⟩]

private def rowGenerator (i : Fin 6) : Fin 2 → Source :=
  ![state0Generators, state1Generators, state2Generators,
    state3Generators, state4Generators, state5Generators] i

private abbrev GeneratorIn (i k : Fin 6) : Prop :=
  ∀ j : Fin 2, SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NormalStates.normalMask k (rowGenerator i j).index = true

private theorem carrier_generator_facts : ∀ i : Fin 6,
    MaskLE i (carrierState i) ∧ GeneratorIn i (carrierState i) := by
  decide +kernel

private theorem carrier_le_of_generator : ∀ i k : Fin 6,
    MaskLE i k → GeneratorIn i k → MaskLE (carrierState i) k := by
  decide +kernel

private theorem row_carrier_eq_checked : ∀ i : Fin 6,
    rowState (carrierState i) = rowState i ⊔
      ⨆ j : {j : Fin 6 // RowIsMinimalStateAbove i j},
        rowState j.1 := by
  intro i
  let K : Subgroup Source := rowState i ⊔
    ⨆ j : {j : Fin 6 // RowIsMinimalStateAbove i j}, rowState j.1
  letI : (rowState i).Normal := RR.state_normal i
  letI (j : {j : Fin 6 // RowIsMinimalStateAbove i j}) :
      (rowState j.1).Normal := RR.state_normal j.1
  letI : (⨆ j : {j : Fin 6 // RowIsMinimalStateAbove i j},
      rowState j.1).Normal := ⟨by
    intro n hn g
    refine Subgroup.iSup_induction
      (fun j : {j : Fin 6 // RowIsMinimalStateAbove i j} ↦ rowState j.1)
      (C := fun x ↦ g * x * g⁻¹ ∈
        ⨆ j : {j : Fin 6 // RowIsMinimalStateAbove i j}, rowState j.1)
      hn ?_ ?_ ?_
    · intro j x hx
      exact Subgroup.mem_iSup_of_mem j
        ((show (rowState j.1).Normal from inferInstance).conj_mem x hx g)
    · simp
    · intro x y hx hy
      simpa [mul_assoc] using! mul_mem hx hy⟩
  letI : K.Normal := by
    dsimp [K]
    infer_instance
  obtain ⟨k, hk⟩ := RR.complete K
  have hk' : rowState k = K := (rowRegistry_state k).symm.trans hk
  change rowState (carrierState i) = K
  apply le_antisymm
  · rw [← hk']
    apply (rowState_le_iff_maskLE (carrierState i) k).mpr
    apply carrier_le_of_components i k
    · apply (rowState_le_iff_maskLE i k).mp
      rw [hk']
      exact le_sup_left
    · intro j hj
      apply (rowState_le_iff_maskLE j k).mp
      rw [hk']
      exact le_sup_of_le_right (le_iSup
        (fun z : {z : Fin 6 // RowIsMinimalStateAbove i z} ↦ rowState z.1)
        ⟨j, (rowMinimal_iff_maskMinimal i j).mpr hj⟩)
  · dsimp [K]
    apply sup_le
    · exact (rowState_le_iff_maskLE i (carrierState i)).mpr
        (carrier_components_le i).1
    · apply iSup_le
      rintro ⟨j, hj⟩
      exact (rowState_le_iff_maskLE j (carrierState i)).mpr
        ((carrier_components_le i).2 j
          ((rowMinimal_iff_maskMinimal i j).mp hj))

private theorem row_generated_checked : ∀ i : Fin 6,
    Subgroup.normalClosure (Set.range (rowGenerator i)) ⊔ rowState i =
      rowState (carrierState i) := by
  intro i
  let L : Subgroup Source :=
    Subgroup.normalClosure (Set.range (rowGenerator i)) ⊔ rowState i
  letI : (rowState i).Normal := RR.state_normal i
  letI : L.Normal := by
    dsimp [L]
    infer_instance
  obtain ⟨k, hk⟩ := RR.complete L
  have hk' : rowState k = L := (rowRegistry_state k).symm.trans hk
  change L = rowState (carrierState i)
  apply le_antisymm
  · dsimp [L]
    apply sup_le
    · letI : (rowState (carrierState i)).Normal :=
        RR.state_normal (carrierState i)
      apply Subgroup.normalClosure_le_normal
      rintro x ⟨j, rfl⟩
      apply (SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NormalStates.normalMask_mem
        (carrierState i) (rowGenerator i j)).mp
      exact (carrier_generator_facts i).2 j
    · exact (rowState_le_iff_maskLE i (carrierState i)).mpr
        (carrier_generator_facts i).1
  · rw [← hk']
    apply (rowState_le_iff_maskLE (carrierState i) k).mpr
    apply carrier_le_of_generator i k
    · apply (rowState_le_iff_maskLE i k).mp
      rw [hk']
      exact le_sup_right
    · intro j
      have hmemL : rowGenerator i j ∈ L :=
        Subgroup.mem_sup_left
          (Subgroup.subset_normalClosure (Set.mem_range_self j))
      have hmemk : rowGenerator i j ∈ rowState k := by
        rw [hk']
        exact hmemL
      exact (SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NormalStates.normalMask_mem k (rowGenerator i j)).mpr hmemk

noncomputable def rowStateData (i : Fin 6) :
    FiniteRelativeSocleGeneratorData Source (RR.state i) 2 :=
  RR.relativeSocleGeneratorDataOfStates i (carrierState i) 2
    {j : Fin 6 // RowIsMinimalStateAbove i j}
    Subtype.val
    (fun j ↦ (rowRegistry_minimal_iff i j).2 j.property)
    (fun j hj ↦ ⟨⟨j, (rowRegistry_minimal_iff i j).1 hj⟩, rfl⟩)
    (by simpa only [rowRegistry_state] using! row_carrier_eq_checked i)
    (rowGenerator i)
    (by simpa only [rowRegistry_state] using! row_generated_checked i)

noncomputable def topStateData (i : Fin 6) :
    FiniteRelativeSocleGeneratorData SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.Top (topRegistry.state i) 2 :=
  (rowStateData i).mapEquiv SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.actionEquiv

/-- The shared literal-top normal registry, indexed however it chooses,
inherits the checked two-position quotient-socle family from the six-state
source registry by semantic completeness. -/
noncomputable def family :
    (SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top1.normalRegistry).QuotientSocleGeneratorFamily 2 where
  data := by
    intro i
    let N := SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top1.normalRegistry.state i
    letI : N.Normal := SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top1.normalRegistry.state_normal i
    let j := (topRegistry.complete N).choose
    have hj : topRegistry.state j = N := (topRegistry.complete N).choose_spec
    exact cast
      (congrArg
        (fun M : Subgroup SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.Top ↦
          FiniteRelativeSocleGeneratorData SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.Top M 2) hj)
      (topStateData j)

/-- Concrete row-1 Schur data.  The realization is arbitrary because both
finite inputs depend only on the literal top selected by the catalogue. -/
noncomputable def schurData
    {p : PreE7PairActionClass 8}
    {R : DegreeTwoPairTopRealization SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top1 p} :
    DegreeTwoPairTopSchurData SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top1 p R :=
  DegreeTwoPairTopSchurData.ofUniform 2 2 family (by
    change UniformSubrepresentationGeneratorBound SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.representation 2
    exact SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow1NaturalModule.uniform)

end DegreeTwoPairedEightRow1QuotientSocles
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# Quotient socles for paired-eight row two

Three inclusions from the existing normal-join word registry establish a
chain containing every normal subgroup. The general normal-chain theorem
then handles all quotient socles at once. No second group table or separate
normal-generating tuple for each quotient is needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow2QuotientSocles

abbrev Source := PrimitiveAffineEightFrameRow1TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow1TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameRow1TopCertificate.generators)

private def state (i : Fin 4) : Subgroup Source :=
  Subgroup.closure (Set.range (PrimitiveAffineEightFrameRow1NormalCertificate.stateGenerators i))

private theorem state_total (i j : Fin 4) : state i ≤ state j ∨ state j ≤ state i := by
  have h01 : state 0 ≤ state 1 :=
    (PrimitiveAffineEightFrameRow1NormalCertificate.transition 0 2).parentToChild.closure_le
  have h12 : state 1 ≤ state 2 :=
    (PrimitiveAffineEightFrameRow1NormalCertificate.transition 1 1).parentToChild.closure_le
  have h23 : state 2 ≤ state 3 :=
    (PrimitiveAffineEightFrameRow1NormalCertificate.transition 2 3).parentToChild.closure_le
  have hmono : Monotone state := Fin.monotone_iff_le_succ.mpr (by
    intro k
    fin_cases k
    · exact h01
    · exact h12
    · exact h23)
  exact (le_total i j).elim (fun h ↦ Or.inl (hmono h)) (fun h ↦ Or.inr (hmono h))

theorem source_normal_total (N M : Subgroup Source) (hN : N.Normal) (hM : M.Normal) :
    N ≤ M ∨ M ≤ N := by
  letI := hN
  letI := hM
  obtain ⟨i, rfl⟩ := PrimitiveAffineEightFrameRow1NormalCertificate.complete N
  obtain ⟨j, rfl⟩ := PrimitiveAffineEightFrameRow1NormalCertificate.complete M
  exact state_total i j

/-- Normal-chain coverage is transported to the literal eight-point action. -/
theorem top_normal_total (N M : Subgroup Top) (hN : N.Normal) (hM : M.Normal) :
    N ≤ M ∨ M ≤ N :=
  normalSubgroups_total_of_surjective
    PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.surjective
    source_normal_total N M hN hM

/-- Every normal quotient of this literal top has a one-generator socle. -/
theorem quotientSocle_one (N : Subgroup Top) [N.Normal] :
    SocleNormalGeneratorBound (Top ⧸ N) 1 :=
  quotientSocleNormalGeneratorBound_one_of_normal_total top_normal_total N

/-- Padded two-position form consumed by the shared paired-eight package. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact (quotientSocle_one N.1).mono (by decide)

end PrimitiveAffineDegreeTwoPairedEightRow2QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# All quotient socles for paired-eight row three

The existing seven-state normal registry is covered by two chains. Its
normal-join inclusions certify these chains, and the shared chain-cover
theorem gives a two-generator socle for every quotient of the literal top.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow3QuotientSocles

abbrev Source := PrimitiveAffineEightFrameRow2TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow2TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameRow2TopCertificate.generators)

private def state (i : Fin 7) : Subgroup Source :=
  Subgroup.closure (Set.range (PrimitiveAffineEightFrameRow2NormalCertificate.stateGenerators i))

private def chainIndex : Fin 2 → Fin 5 → Fin 7 :=
  ![![0, 1, 2, 4, 6], ![0, 1, 3, 5, 6]]

private theorem chains_monotone (i : Fin 2) :
    Monotone (fun j ↦ state (chainIndex i j)) := by
  have h01 : state 0 ≤ state 1 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 0 6).parentToChild.closure_le
  have h12 : state 1 ≤ state 2 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 1 3).parentToChild.closure_le
  have h24 : state 2 ≤ state 4 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 2 2).parentToChild.closure_le
  have h46 : state 4 ≤ state 6 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 4 1).parentToChild.closure_le
  have h13 : state 1 ≤ state 3 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 1 2).parentToChild.closure_le
  have h35 : state 3 ≤ state 5 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 3 1).parentToChild.closure_le
  have h56 : state 5 ≤ state 6 :=
    (PrimitiveAffineEightFrameRow2NormalCertificate.transition 5 3).parentToChild.closure_le
  apply Fin.monotone_iff_le_succ.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact h01
  · exact h12
  · exact h24
  · exact h46
  · exact h01
  · exact h13
  · exact h35
  · exact h56

/-- The two chains cover the complete literal normal registry. -/
noncomputable def sourceChainCover : NormalSubgroupChainCover Source 2 :=
  NormalSubgroupChainCover.ofFiniteChains (fun i j ↦ state (chainIndex i j))
    chains_monotone (by
      intro N hN
      letI := hN
      obtain ⟨s, rfl⟩ := PrimitiveAffineEightFrameRow2NormalCertificate.complete N
      have h : ∀ s : Fin 7, ∃ i j, chainIndex i j = s := by decide +kernel
      obtain ⟨i, j, h⟩ := h s
      exact ⟨i, j, congrArg state h⟩)

/-- Transport the chains through the checked equivalence with the literal action. -/
noncomputable def topChainCover : NormalSubgroupChainCover Top 2 :=
  sourceChainCover.ofSurjective
    PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.surjective

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact topChainCover.quotientSocleBound N.1

end PrimitiveAffineDegreeTwoPairedEightRow3QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow4QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow3TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow3TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow3TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow3NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow3NormalCertificate.topAmbient PrimitiveAffineEightFrameRow3NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow3NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow4NormalStates.state_injective

private def leTest (i j : Fin 7) : Bool :=
  ((#[#[true, true, true, true, true, true, true], #[false, true, false, false, true, true, true], #[false, false, true, false, true, true, true], #[false, false, false, true, true, true, true], #[false, false, false, false, true, true, true], #[false, false, false, false, false, true, true], #[false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 7,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow4NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 7) : Fin 7 :=
  (#[4, 4, 4, 4, 5, 6, 6] : Array (Fin 7))[i.val]!

private def generator (i : Fin 7) (j : Fin 2) : Source :=
  ⟨((#[#[0, 2], #[0, 2], #[0, 2], #[0, 2], #[0, 1], #[0, 6], #[0, 0]] : Array (Array (Fin 96)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 7) : Bool :=
  ((#[#[false, false, false, false, true, true, true], #[false, false, false, false, true, true, true], #[false, false, false, false, true, true, true], #[false, false, false, false, true, true, true], #[false, false, false, false, false, true, true], #[false, false, false, false, false, false, true], #[true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 7,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow4NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 7,
    leTest i (carrier i) = true ∧ ∀ j : Fin 7,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 7, leTest i k = true →
    (∀ j : Fin 7, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 7,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 7,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow4NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow4NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow4QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow5QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow4TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow4TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow4TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow4NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow4NormalCertificate.topAmbient PrimitiveAffineEightFrameRow4NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow4NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow5NormalStates.state_injective

private def leTest (i j : Fin 7) : Bool :=
  ((#[#[true, true, true, true, true, true, true], #[false, true, true, true, true, true, true], #[false, false, true, false, false, true, true], #[false, false, false, true, true, true, true], #[false, false, false, false, true, false, true], #[false, false, false, false, false, true, true], #[false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 7,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow5NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 7) : Fin 7 :=
  (#[1, 5, 5, 6, 6, 6, 6] : Array (Fin 7))[i.val]!

private def generator (i : Fin 7) (j : Fin 2) : Source :=
  ⟨((#[#[0, 2], #[0, 1], #[0, 1], #[0, 28], #[0, 1], #[0, 7], #[0, 0]] : Array (Array (Fin 288)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 7) : Bool :=
  ((#[#[false, true, true, true, true, true, true], #[false, false, false, false, false, true, true], #[false, false, false, false, false, true, true], #[false, false, false, false, false, false, true], #[false, false, false, false, false, true, true], #[false, false, false, false, true, false, true], #[true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 7,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow5NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 7,
    leTest i (carrier i) = true ∧ ∀ j : Fin 7,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 7, leTest i k = true →
    (∀ j : Fin 7, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 7,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 7,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow5NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow5NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow5QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow6QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow8TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow8TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow8TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow8NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow8NormalCertificate.topAmbient PrimitiveAffineEightFrameRow8NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow8NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow6NormalStates.state_injective

private def leTest (i j : Fin 9) : Bool :=
  ((#[#[true, true, true, true, true, true, true, true, true], #[false, true, false, true, false, false, true, false, true], #[false, false, true, true, true, true, true, true, true], #[false, false, false, true, false, false, true, false, true], #[false, false, false, false, true, true, true, true, true], #[false, false, false, false, false, true, false, false, true], #[false, false, false, false, false, false, true, false, true], #[false, false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 9,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow6NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 9) : Fin 9 :=
  (#[3, 3, 6, 6, 8, 8, 8, 8, 8] : Array (Fin 9))[i.val]!

private def generator (i : Fin 9) (j : Fin 2) : Source :=
  ⟨((#[#[0, 17], #[0, 3], #[0, 14], #[0, 2], #[1, 5], #[0, 5], #[0, 1], #[0, 1], #[0, 0]] : Array (Array (Fin 48)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 9) : Bool :=
  ((#[#[false, false, false, true, false, false, true, false, true], #[false, false, true, true, true, true, true, true, true], #[false, false, false, false, false, false, true, false, true], #[false, false, false, false, true, true, true, true, true], #[false, false, false, false, false, false, false, false, true], #[false, true, false, true, false, false, true, false, true], #[false, false, false, false, false, true, false, false, true], #[false, false, false, false, false, true, false, false, true], #[true, true, true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 9,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow6NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 9,
    leTest i (carrier i) = true ∧ ∀ j : Fin 9,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 9, leTest i k = true →
    (∀ j : Fin 9, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 9,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 9,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow6NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow6NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow6QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow7QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow9TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow9TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow9TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow9NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow9NormalCertificate.topAmbient PrimitiveAffineEightFrameRow9NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow9NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow7NormalStates.state_injective

private def leTest (i j : Fin 10) : Bool :=
  ((#[#[true, true, true, true, true, true, true, true, true, true], #[false, true, true, true, true, true, true, true, true, true], #[false, false, true, false, true, false, false, true, false, true], #[false, false, false, true, true, true, true, true, true, true], #[false, false, false, false, true, false, false, true, false, true], #[false, false, false, false, false, true, true, true, true, true], #[false, false, false, false, false, false, true, false, false, true], #[false, false, false, false, false, false, false, true, false, true], #[false, false, false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 10,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow7NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 10) : Fin 10 :=
  (#[1, 4, 4, 7, 7, 9, 9, 9, 9, 9] : Array (Fin 10))[i.val]!

private def generator (i : Fin 10) (j : Fin 2) : Source :=
  ⟨((#[#[0, 23], #[0, 32], #[0, 3], #[0, 20], #[0, 2], #[1, 7], #[0, 7], #[0, 1], #[0, 1], #[0, 0]] : Array (Array (Fin 192)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 10) : Bool :=
  ((#[#[false, true, true, true, true, true, true, true, true, true], #[false, false, false, false, true, false, false, true, false, true], #[false, false, false, true, true, true, true, true, true, true], #[false, false, false, false, false, false, false, true, false, true], #[false, false, false, false, false, true, true, true, true, true], #[false, false, false, false, false, false, false, false, false, true], #[false, false, true, false, true, false, false, true, false, true], #[false, false, false, false, false, false, true, false, false, true], #[false, false, false, false, false, false, true, false, false, true], #[true, true, true, true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 10,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow7NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 10,
    leTest i (carrier i) = true ∧ ∀ j : Fin 10,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 10, leTest i k = true →
    (∀ j : Fin 10, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 10,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 10,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow7NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow7NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow7QuotientSocles
end

end

section

/-!
# Quotient socles for paired-eight row 8

Every one of the 11 checked normal states is reached from bottom by two
class-representative transitions. Their existing word certificates give
two ambient normal generators. Mapping generators of the preimage of each
quotient socle proves the uniform two-generator bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow8QuotientSocles

abbrev Source := PrimitiveAffineEightFrameTop8TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop8TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameTop8TopCertificate.generators)

/-- Only the finite state transition indices are reduced here. -/
private theorem two_steps (i : Fin 11) :
    ∃ a b : Fin 16,
      PrimitiveAffineEightFrameTop8NormalCertificate.child
        (PrimitiveAffineEightFrameTop8NormalCertificate.child 0 a) b = i := by
  fin_cases i
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 3, rfl⟩
  · exact ⟨0, 7, rfl⟩
  · exact ⟨0, 15, rfl⟩
  · exact ⟨0, 6, rfl⟩
  · exact ⟨0, 4, rfl⟩
  · exact ⟨0, 2, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨0, 9, rfl⟩
  · exact ⟨0, 12, rfl⟩
  · exact ⟨1, 4, rfl⟩

theorem source_normal_generators (N : Subgroup Source) (hN : N.Normal) :
    ∃ x : Fin 2 → Source, Subgroup.normalClosure (Set.range x) = N := by
  letI := hN
  exact PrimitiveAffineEightFrameTop8NormalCertificate.data.toRegistry.normal_generating_pair
    two_steps N

theorem top_normal_generators (N : Subgroup Top) (hN : N.Normal) :
    ∃ x : Fin 2 → Top, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.surjective
    source_normal_generators N hN

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

end PrimitiveAffineDegreeTwoPairedEightRow8QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# Quotient socles for paired-eight row nine

The five normal states form a chain, using four existing normal-join word
certificates. The chain theorem handles every quotient without new group
membership tables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow9QuotientSocles

abbrev Source := PrimitiveAffineEightFrameTop9TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop9TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameTop9TopCertificate.generators)

private def state (i : Fin 5) : Subgroup Source :=
  Subgroup.closure (Set.range (PrimitiveAffineEightFrameTop9NormalCertificate.stateGenerators i))

private theorem state_total (i j : Fin 5) : state i ≤ state j ∨ state j ≤ state i := by
  have h01 : state 0 ≤ state 1 :=
    (PrimitiveAffineEightFrameTop9NormalCertificate.transition 0 3).parentToChild.closure_le
  have h12 : state 1 ≤ state 2 :=
    (PrimitiveAffineEightFrameTop9NormalCertificate.transition 1 2).parentToChild.closure_le
  have h23 : state 2 ≤ state 3 :=
    (PrimitiveAffineEightFrameTop9NormalCertificate.transition 2 1).parentToChild.closure_le
  have h34 : state 3 ≤ state 4 :=
    (PrimitiveAffineEightFrameTop9NormalCertificate.transition 3 4).parentToChild.closure_le
  have hmono : Monotone state := Fin.monotone_iff_le_succ.mpr (by
    intro k
    fin_cases k
    · exact h01
    · exact h12
    · exact h23
    · exact h34)
  exact (le_total i j).elim (fun h ↦ Or.inl (hmono h)) (fun h ↦ Or.inr (hmono h))

theorem source_normal_total (N M : Subgroup Source) (hN : N.Normal) (hM : M.Normal) :
    N ≤ M ∨ M ≤ N := by
  letI := hN
  letI := hM
  obtain ⟨i, rfl⟩ := PrimitiveAffineEightFrameTop9NormalCertificate.complete N
  obtain ⟨j, rfl⟩ := PrimitiveAffineEightFrameTop9NormalCertificate.complete M
  exact state_total i j

theorem top_normal_total (N M : Subgroup Top) (hN : N.Normal) (hM : M.Normal) :
    N ≤ M ∨ M ≤ N :=
  normalSubgroups_total_of_surjective
    PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.surjective
    source_normal_total N M hN hM

theorem quotientSocle_one (N : Subgroup Top) [N.Normal] :
    SocleNormalGeneratorBound (Top ⧸ N) 1 :=
  quotientSocleNormalGeneratorBound_one_of_normal_total top_normal_total N

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact SocleNormalGeneratorBound.mono (quotientSocle_one N.1) (by decide)

end PrimitiveAffineDegreeTwoPairedEightRow9QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-!
# Quotient socles for paired-eight row 10

Every one of the 8 checked normal states is reached from bottom by two
class-representative transitions. Their existing word certificates give
two ambient normal generators. Mapping generators of the preimage of each
quotient socle proves the uniform two-generator bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow10QuotientSocles

abbrev Source := PrimitiveAffineEightFrameTop10TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop10TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameTop10TopCertificate.generators)

/-- Only the finite state transition indices are reduced here. -/
private theorem two_steps (i : Fin 8) :
    ∃ a b : Fin 20,
      PrimitiveAffineEightFrameTop10NormalCertificate.child
        (PrimitiveAffineEightFrameTop10NormalCertificate.child 0 a) b = i := by
  fin_cases i
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 2, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨0, 13, rfl⟩
  · exact ⟨0, 3, rfl⟩
  · exact ⟨0, 4, rfl⟩
  · exact ⟨0, 14, rfl⟩
  · exact ⟨3, 4, rfl⟩

theorem source_normal_generators (N : Subgroup Source) (hN : N.Normal) :
    ∃ x : Fin 2 → Source, Subgroup.normalClosure (Set.range x) = N := by
  letI := hN
  exact PrimitiveAffineEightFrameTop10NormalCertificate.data.toRegistry.normal_generating_pair
    two_steps N

theorem top_normal_generators (N : Subgroup Top) (hN : N.Normal) :
    ∃ x : Fin 2 → Top, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.surjective
    source_normal_generators N hN

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

end PrimitiveAffineDegreeTwoPairedEightRow10QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow11QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow20TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow20TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow20TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow20NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow20NormalCertificate.topAmbient PrimitiveAffineEightFrameRow20NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow20NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow11NormalStates.state_injective

private def leTest (i j : Fin 4) : Bool :=
  ((#[#[true, true, true, true], #[false, true, true, true], #[false, false, true, true], #[false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 4,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow11NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 4) : Fin 4 :=
  (#[1, 2, 3, 3] : Array (Fin 4))[i.val]!

private def generator (i : Fin 4) (j : Fin 2) : Source :=
  ⟨((#[#[0, 1], #[0, 3], #[0, 2], #[0, 0]] : Array (Array (Fin 24)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 4) : Bool :=
  ((#[#[false, true, true, true], #[false, false, true, true], #[false, false, false, true], #[true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 4,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow11NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 4,
    leTest i (carrier i) = true ∧ ∀ j : Fin 4,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 4, leTest i k = true →
    (∀ j : Fin 4, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 4,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 4,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow11NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow11NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow11QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow12QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow21TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow21TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow21TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow21NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow21NormalCertificate.topAmbient PrimitiveAffineEightFrameRow21NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow21NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow12NormalStates.state_injective

private def leTest (i j : Fin 9) : Bool :=
  ((#[#[true, true, true, true, true, true, true, true, true], #[false, true, true, true, true, true, true, true, true], #[false, false, true, false, false, false, false, true, true], #[false, false, false, true, false, false, false, true, true], #[false, false, false, false, true, false, false, true, true], #[false, false, false, false, false, true, false, true, true], #[false, false, false, false, false, false, true, true, true], #[false, false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 9,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow12NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 9) : Fin 9 :=
  (#[1, 7, 7, 7, 7, 7, 7, 8, 8] : Array (Fin 9))[i.val]!

private def generator (i : Fin 9) (j : Fin 2) : Source :=
  ⟨((#[#[0, 7], #[1, 5], #[0, 5], #[0, 1], #[0, 1], #[0, 1], #[0, 1], #[0, 4], #[0, 0]] : Array (Array (Fin 96)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 9) : Bool :=
  ((#[#[false, true, true, true, true, true, true, true, true], #[false, false, false, false, false, false, false, true, true], #[false, false, false, true, false, false, false, true, true], #[false, false, true, false, false, false, false, true, true], #[false, false, true, false, false, false, false, true, true], #[false, false, true, false, false, false, false, true, true], #[false, false, true, false, false, false, false, true, true], #[false, false, false, false, false, false, false, false, true], #[true, true, true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 9,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow12NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 9,
    leTest i (carrier i) = true ∧ ∀ j : Fin 9,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 9, leTest i k = true →
    (∀ j : Fin 9, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 9,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 9,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow12NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow12NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow12QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow13QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameTop13TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop13TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop13TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameTop13NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameTop13NormalCertificate.topAmbient PrimitiveAffineEightFrameTop13NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameTop13NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow13NormalStates.state_injective

private def leTest (i j : Fin 8) : Bool :=
  ((#[#[true, true, true, true, true, true, true, true], #[false, true, true, true, true, true, true, true], #[false, false, true, true, true, true, true, true], #[false, false, false, true, false, true, false, true], #[false, false, false, false, true, true, true, true], #[false, false, false, false, false, true, false, true], #[false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 8,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow13NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 8) : Fin 8 :=
  (#[1, 2, 5, 5, 7, 7, 7, 7] : Array (Fin 8))[i.val]!

private def generator (i : Fin 8) (j : Fin 2) : Source :=
  ⟨((#[#[0, 56], #[0, 7], #[0, 15], #[0, 6], #[0, 14], #[0, 5], #[0, 1], #[0, 0]] : Array (Array (Fin 192)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 8) : Bool :=
  ((#[#[false, true, true, true, true, true, true, true], #[false, false, true, true, true, true, true, true], #[false, false, false, false, false, true, false, true], #[false, false, false, false, true, true, true, true], #[false, false, false, false, false, false, false, true], #[false, false, false, false, false, false, true, true], #[false, false, false, true, false, true, false, true], #[true, true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 8,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow13NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 8,
    leTest i (carrier i) = true ∧ ∀ j : Fin 8,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 8, leTest i k = true →
    (∀ j : Fin 8, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 8,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 8,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow13NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow13NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow13QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow14QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow23TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow23TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow23TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow23NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow23NormalCertificate.topAmbient PrimitiveAffineEightFrameRow23NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow23NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow14NormalStates.state_injective

private def leTest (i j : Fin 5) : Bool :=
  ((#[#[true, true, true, true, true], #[false, true, true, true, true], #[false, false, true, true, true], #[false, false, false, true, true], #[false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 5,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow14NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 5) : Fin 5 :=
  (#[1, 2, 3, 4, 4] : Array (Fin 5))[i.val]!

private def generator (i : Fin 5) (j : Fin 2) : Source :=
  ⟨((#[#[0, 1], #[0, 6], #[0, 8], #[0, 2], #[0, 0]] : Array (Array (Fin 48)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 5) : Bool :=
  ((#[#[false, true, true, true, true], #[false, false, true, true, true], #[false, false, false, true, true], #[false, false, false, false, true], #[true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 5,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow14NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 5,
    leTest i (carrier i) = true ∧ ∀ j : Fin 5,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 5, leTest i k = true →
    (∀ j : Fin 5, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 5,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 5,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow14NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow14NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow14QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow15QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameTop15TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop15TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop15TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameTop15NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameTop15NormalCertificate.topAmbient PrimitiveAffineEightFrameTop15NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameTop15NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow15NormalStates.state_injective

private def leTest (i j : Fin 8) : Bool :=
  ((#[#[true, true, true, true, true, true, true, true], #[false, true, true, true, true, true, true, true], #[false, false, true, false, false, true, true, true], #[false, false, false, true, false, true, true, true], #[false, false, false, false, true, true, true, true], #[false, false, false, false, false, true, true, true], #[false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 8,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow15NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 8) : Fin 8 :=
  (#[1, 5, 5, 5, 5, 6, 7, 7] : Array (Fin 8))[i.val]!

private def generator (i : Fin 8) (j : Fin 2) : Source :=
  ⟨((#[#[0, 7], #[0, 32], #[0, 16], #[0, 1], #[0, 1], #[0, 19], #[0, 4], #[0, 0]] : Array (Array (Fin 192)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 8) : Bool :=
  ((#[#[false, true, true, true, true, true, true, true], #[false, false, false, false, false, true, true, true], #[false, false, false, true, false, true, true, true], #[false, false, true, false, false, true, true, true], #[false, false, true, false, false, true, true, true], #[false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, true], #[true, true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 8,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow15NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 8,
    leTest i (carrier i) = true ∧ ∀ j : Fin 8,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 8, leTest i k = true →
    (∀ j : Fin 8, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 8,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 8,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow15NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow15NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow15QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow16QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameTop16TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop16TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop16TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameTop16NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameTop16NormalCertificate.topAmbient PrimitiveAffineEightFrameTop16NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameTop16NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow16NormalStates.state_injective

private def leTest (i j : Fin 8) : Bool :=
  ((#[#[true, true, true, true, true, true, true, true], #[false, true, true, true, true, true, true, true], #[false, false, true, false, false, true, true, true], #[false, false, false, true, false, true, true, true], #[false, false, false, false, true, true, true, true], #[false, false, false, false, false, true, true, true], #[false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 8,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow16NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 8) : Fin 8 :=
  (#[1, 5, 5, 5, 5, 6, 7, 7] : Array (Fin 8))[i.val]!

private def generator (i : Fin 8) (j : Fin 2) : Source :=
  ⟨((#[#[0, 7], #[0, 32], #[0, 16], #[0, 1], #[0, 1], #[0, 19], #[0, 4], #[0, 0]] : Array (Array (Fin 192)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 8) : Bool :=
  ((#[#[false, true, true, true, true, true, true, true], #[false, false, false, false, false, true, true, true], #[false, false, false, false, true, true, true, true], #[false, false, true, false, false, true, true, true], #[false, false, true, false, false, true, true, true], #[false, false, false, false, false, false, true, true], #[false, false, false, false, false, false, false, true], #[true, true, true, true, true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 8,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow16NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 8,
    leTest i (carrier i) = true ∧ ∀ j : Fin 8,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 8, leTest i k = true →
    (∀ j : Fin 8, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 8,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 8,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow16NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow16NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow16QuotientSocles
end

end

section

/-!
# Quotient socles for paired-eight row 17

Every one of the 11 checked normal states is reached from bottom by two
class-representative transitions. Their existing word certificates give
two ambient normal generators. Mapping generators of the preimage of each
quotient socle proves the uniform two-generator bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow17QuotientSocles

abbrev Source := PrimitiveAffineEightFrameTop17TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameTop17TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameTop17TopCertificate.generators)

/-- Only the finite state transition indices are reduced here. -/
private theorem two_steps (i : Fin 11) :
    ∃ a b : Fin 20,
      PrimitiveAffineEightFrameTop17NormalCertificate.child
        (PrimitiveAffineEightFrameTop17NormalCertificate.child 0 a) b = i := by
  fin_cases i
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 16, rfl⟩
  · exact ⟨0, 4, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨0, 8, rfl⟩
  · exact ⟨0, 12, rfl⟩
  · exact ⟨0, 9, rfl⟩
  · exact ⟨0, 13, rfl⟩
  · exact ⟨0, 2, rfl⟩
  · exact ⟨0, 5, rfl⟩
  · exact ⟨1, 2, rfl⟩

theorem source_normal_generators (N : Subgroup Source) (hN : N.Normal) :
    ∃ x : Fin 2 → Source, Subgroup.normalClosure (Set.range x) = N := by
  letI := hN
  exact PrimitiveAffineEightFrameTop17NormalCertificate.data.toRegistry.normal_generating_pair
    two_steps N

theorem top_normal_generators (N : Subgroup Top) (hN : N.Normal) :
    ∃ x : Fin 2 → Top, Subgroup.normalClosure (Set.range x) = N :=
  normal_generating_tuples_of_surjective
    PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.surjective
    source_normal_generators N hN

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact quotientSocleNormalGeneratorBound_of_normal_generating_tuples
    top_normal_generators N.1

end PrimitiveAffineDegreeTwoPairedEightRow17QuotientSocles
end SymmetricSubgroupAsymptotics

end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow19QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow27TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow27TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow27TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow27NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow27NormalCertificate.topAmbient PrimitiveAffineEightFrameRow27NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow27NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow19NormalStates.state_injective

private def leTest (i j : Fin 4) : Bool :=
  ((#[#[true, true, true, true], #[false, true, true, true], #[false, false, true, true], #[false, false, false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 4,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow19NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 4) : Fin 4 :=
  (#[1, 2, 3, 3] : Array (Fin 4))[i.val]!

private def generator (i : Fin 4) (j : Fin 2) : Source :=
  ⟨((#[#[0, 3], #[0, 1], #[0, 2], #[0, 0]] : Array (Array (Fin 168)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 4) : Bool :=
  ((#[#[false, true, true, true], #[false, false, true, true], #[false, false, false, true], #[true, true, true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 4,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow19NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 4,
    leTest i (carrier i) = true ∧ ∀ j : Fin 4,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 4, leTest i k = true →
    (∀ j : Fin 4, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 4,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 4,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow19NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow19NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow19QuotientSocles
end

end

section

/-! One selected table instantiates the uniform quotient-socle theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow21QuotientSocles
open Non2UnipotentPrefixFiniteMenu
abbrev Source := PrimitiveAffineEightFrameRow28TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow28TopCertificate.group
abbrev Top := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow28TopCertificate.generators)

noncomputable def normalRegistry : FiniteNormalStateRegistry Source :=
  FiniteNormalStateRegistry.ofWordRegistry
    PrimitiveAffineEightFrameRow28NormalCertificate.topConjugacy.toCardinalCover
    PrimitiveAffineEightFrameRow28NormalCertificate.topAmbient PrimitiveAffineEightFrameRow28NormalCertificate.stateGenerators
    PrimitiveAffineEightFrameRow28NormalCertificate.data PrimitiveAffineDegreeTwoPairedEightRow21NormalStates.state_injective

private def leTest (i j : Fin 2) : Bool :=
  ((#[#[true, true], #[false, true]] : Array (Array Bool))[i.val]!)[j.val]!

private theorem leTest_checked : ∀ i j : Fin 2,
    leTest i j = true ↔ PrimitiveAffineDegreeTwoPairedEightRow21NormalStates.MaskLE i j := by decide +kernel

private def carrier (i : Fin 2) : Fin 2 :=
  (#[1, 1] : Array (Fin 2))[i.val]!

private def generator (i : Fin 2) (j : Fin 2) : Source :=
  ⟨((#[#[0, 1], #[0, 0]] : Array (Array (Fin 168)))[i.val]!)[j.val]!⟩

private def generatorIn (i k : Fin 2) : Bool :=
  ((#[#[false, true], #[true, true]] : Array (Array Bool))[i.val]!)[k.val]!

private theorem generatorIn_checked : ∀ i k : Fin 2,
    generatorIn i k = true ↔ ∀ j : Fin 2,
      PrimitiveAffineDegreeTwoPairedEightRow21NormalStates.normalMask k (generator i j).index = true := by decide +kernel

private theorem carrier_upper_checked : ∀ i : Fin 2,
    leTest i (carrier i) = true ∧ ∀ j : Fin 2,
      finiteNormalTableMinimal leTest i j → leTest j (carrier i) = true := by decide +kernel

private theorem carrier_least_checked : ∀ i k : Fin 2, leTest i k = true →
    (∀ j : Fin 2, finiteNormalTableMinimal leTest i j → leTest j k = true) →
      leTest (carrier i) k = true := by decide +kernel

private theorem generator_mem_checked : ∀ i : Fin 2,
    generatorIn i (carrier i) = true := by decide +kernel

private theorem generator_generates_checked : ∀ i k : Fin 2,
    leTest i k = true → generatorIn i k = true → leTest (carrier i) k = true := by decide +kernel

noncomputable def socleTable : FiniteNormalStateSocleTable normalRegistry 2 where
  leTest := leTest
  le_iff i j := (PrimitiveAffineDegreeTwoPairedEightRow21NormalStates.state_le_iff_maskLE i j).trans (leTest_checked i j).symm
  carrier := carrier
  carrier_upper := carrier_upper_checked
  carrier_least := carrier_least_checked
  generator := generator
  generatorIn := generatorIn
  generatorIn_iff i k := (generatorIn_checked i k).trans
    (forall_congr' (fun j ↦ PrimitiveAffineDegreeTwoPairedEightRow21NormalStates.normalMask_mem k (generator i j)))
  generator_mem := generator_mem_checked
  generator_generates := generator_generates_checked

/-- All literal normal axes are discharged by the same checked table. -/
theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 :=
  FiniteNormalStateRegistry.QuotientSocleGeneratorFamily.dispatch
    (normalRegistry.mapEquiv PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv)
    (socleTable.mapFamily PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv) N

end SymmetricSubgroupAsymptotics.PrimitiveAffineDegreeTwoPairedEightRow21QuotientSocles
end

end

section

/-!
# Quotient socles for paired-eight row twenty-two

The three normal states form a chain, using two existing normal-join word
certificates. The chain theorem handles every quotient without new group
membership tables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoPairedEightRow22QuotientSocles

abbrev Source := PrimitiveAffineEightFrameRow29TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineEightFrameRow29TopCertificate.group

abbrev Top := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameRow29TopCertificate.generators)

private def state (i : Fin 3) : Subgroup Source :=
  Subgroup.closure (Set.range (PrimitiveAffineEightFrameRow29NormalCertificate.stateGenerators i))

private theorem state_total (i j : Fin 3) : state i ≤ state j ∨ state j ≤ state i := by
  have h01 : state 0 ≤ state 1 :=
    (PrimitiveAffineEightFrameRow29NormalCertificate.transition 0 1).parentToChild.closure_le
  have h12 : state 1 ≤ state 2 :=
    (PrimitiveAffineEightFrameRow29NormalCertificate.transition 1 2).parentToChild.closure_le
  have hmono : Monotone state := Fin.monotone_iff_le_succ.mpr (by
    intro k
    fin_cases k
    · exact h01
    · exact h12)
  exact (le_total i j).elim (fun h ↦ Or.inl (hmono h)) (fun h ↦ Or.inr (hmono h))

theorem source_normal_total (N M : Subgroup Source) (hN : N.Normal) (hM : M.Normal) :
    N ≤ M ∨ M ≤ N := by
  letI := hN
  letI := hM
  obtain ⟨i, rfl⟩ := PrimitiveAffineEightFrameRow29NormalCertificate.complete N
  obtain ⟨j, rfl⟩ := PrimitiveAffineEightFrameRow29NormalCertificate.complete M
  exact state_total i j

theorem top_normal_total (N M : Subgroup Top) (hN : N.Normal) (hM : M.Normal) :
    N ≤ M ∨ M ≤ N :=
  normalSubgroups_total_of_surjective
    PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.toMonoidHom
    PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.surjective
    source_normal_total N M hN hM

theorem quotientSocle_one (N : Subgroup Top) [N.Normal] :
    SocleNormalGeneratorBound (Top ⧸ N) 1 :=
  quotientSocleNormalGeneratorBound_one_of_normal_total top_normal_total N

theorem topSocle (N : {N : Subgroup Top // N.Normal}) :
    SocleNormalGeneratorBound (Top ⧸ N.1) 2 := by
  letI := N.2
  exact SocleNormalGeneratorBound.mono (quotientSocle_one N.1) (by decide)

end PrimitiveAffineDegreeTwoPairedEightRow22QuotientSocles
end SymmetricSubgroupAsymptotics

end

end
