import SymmetricSubgroupAsymptotics.Pairs.FourPairY1AllNormalSource
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineEightTransitiveMatch
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsClassification
import SymmetricSubgroupAsymptotics.Pairs.FourPairY2CentralMonolith
import SymmetricSubgroupAsymptotics.Pairs.FourPairYTFImage
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoFourPairsRetainedChain
import SymmetricSubgroupAsymptotics.Pairs.FourPairY345CanonicalMatches
import SymmetricSubgroupAsymptotics.Pairs.TFXgExistingQuotientSocles
import SymmetricSubgroupAsymptotics.Pairs.TFXsRetainedCharacterModel
section

/-! Actual canonical Y1/index11. The all-normal scalar-headed certificate
retains every original quotient under the match's point relabelling and
conjugator. The only extra argument is the existing explicit Zmud theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY1CanonicalRow
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

def sourceEquivOfMatch (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index=(11 : Fin 24)) :
    preE7PairAction 4 p ≃* FourPairY1ActualFrame.Original := by
  have heq : (DegreeTwoPairedEightSharedTops.interface M.index).top =
      FourPairY1ActualFrame.Original := by
    rw [hindex]
    rfl
  exact (PermutationStabilizerTransport.groupEquiv _ _ M.points M.conjugator M.matched).trans
    (MulEquiv.subgroupCongr heq)

def rowOfMatch (hZmud : ZmudFaithfulCharacterTupleInput)
    (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index=(11 : Fin 24)) :
    PublishedDegreeTwoFourPairRow (preE7FourPairNonPairAction p) := by
  let e := sourceEquivOfMatch p M hindex
  let C := FourPairY1AllNormalSource.actionCertificate hZmud
  let S : PreE7Y1SourceData 8 (preE7FourPairNonPairAction p) := {
    width_eq := rfl
    quotient N := by
      letI : N.1.Normal := N.2
      let K := N.1.map e.toMonoidHom
      have hK : K.Normal := N.2.map e.toMonoidHom e.surjective
      letI : K.Normal := hK
      exact (C.quotient ⟨K,hK⟩).comapEquiv (QuotientGroup.congr N.1 K e rfl) }
  exact .easy (.repeatedNaturalA4 S)

end SymmetricSubgroupAsymptotics.FourPairY1CanonicalRow
end

end

section

/-! The selected Y2 row at its actual canonical position.
Its six original generators are exactly retained top13, canonical entry
(8,38). Existing TF Xc covers supply the second retained interval. No new
certificate callback or classification of Y2 as a TF action is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.FourPairY2CanonicalRow
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open FourPairY2GraphPilot TwoFourDiagonal

private theorem literal_generators_checked : ∀ (j : Fin 6) (x : Fin 8),
    sourceGenerators j x = PrimitiveAffineEightFrameTop13TopCertificate.generators j x := by
  decide +kernel

/-- The selected generated source is the actual retained top13, not merely
an abstract group of the same order. -/
theorem original_eq_top13 : Original =
    Subgroup.closure (Set.range PrimitiveAffineEightFrameTop13TopCertificate.generators) := by
  have h : sourceGenerators = PrimitiveAffineEightFrameTop13TopCertificate.generators :=
    funext (fun j => Equiv.ext (literal_generators_checked j))
  change Subgroup.closure (Set.range sourceGenerators) = _
  rw [h]

private def diagonal : Xc :=
  ⟨SemidirectProduct.inl (NaturalS4.c1,NaturalS4.c1),
    inl_mem_X VW_le_Xc (by decide +kernel) (by decide +kernel)⟩

private theorem diagonal_mem : diagonal ∈ projC.ker := by
  apply MonoidHom.mem_ker.mpr
  apply Prod.ext
  · apply Subtype.ext
    change pi0Fun NaturalS4.c1 NaturalS4.c1 = 1
    exact (pi0_ker_pair _ _ rfl).mpr ⟨by decide +kernel,rfl⟩
  · rfl

private theorem projC_ne_bot : projC.ker ≠ ⊥ := by
  intro hz
  have he : diagonal = 1 := Subgroup.mem_bot.mp (hz ▸ diagonal_mem)
  have h := congrArg (fun x : Xc => (x : W4).left.1 0) he
  change NaturalS4.c1 0 = 0 at h
  exact (by decide +kernel : NaturalS4.c1 0 ≠ 0) h

private def smallAction : Xc →* Equiv.Perm (Fin 6) :=
  LinearThree.a4c2Action.comp projC

private theorem smallAction_ker : smallAction.ker = projC.ker := by
  apply Subgroup.ext
  intro x
  change LinearThree.a4c2Action (projC x) = 1 ↔ projC x = 1
  constructor
  · intro h
    exact LinearThree.a4c2Action_injective
      (h.trans LinearThree.a4c2Action.map_one.symm)
  · intro h
    rw [h, map_one]

private def centralProjection : Original →* Xc :=
  FourPairY2TFImage.imageEquiv.toMonoidHom.comp projection

private theorem centralProjection_ker : centralProjection.ker = projection.ker := by
  apply Subgroup.ext
  intro g
  change FourPairY2TFImage.imageEquiv (projection g) = 1 ↔ projection g = 1
  constructor
  · intro h
    exact FourPairY2TFImage.imageEquiv.injective
      (h.trans FourPairY2TFImage.imageEquiv.map_one.symm)
  · intro h
    rw [h, map_one]

/-- A real four-pair row constructor after exact original-action recognition.
Its only recognition datum is the group equivalence proved below from the
canonical match; all normal-axis and lower-interval facts are internal. -/
def characterModel {U : PreE7NonPairActionClass 8}
    (e : preE7NonPairAction 8 U ≃* Original) : CertifiedFourPairCharacterModel U := by
  let q := centralProjection.comp e.toMonoidHom
  have hq : Function.Surjective q :=
    FourPairY2TFImage.imageEquiv.surjective.comp (projection_surjective.comp e.surjective)
  have hfne : centralProjection.ker ≠ ⊥ := by
    rw [centralProjection_ker]
    exact FourPairY2CentralMonolith.firstStage.1
  have hfcover : ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → centralProjection.ker ≤ N := by
    intro N hN hne
    rw [centralProjection_ker]
    exact FourPairY2CentralMonolith.firstStage.2 N hN hne
  have hqne : q.ker ≠ ⊥ := by
    intro hz
    apply hfne
    apply le_antisymm _ bot_le
    intro x hx
    have hm : e.symm x ∈ q.ker := by
      change centralProjection (e (e.symm x)) = 1
      simpa only [e.apply_symm_apply] using! hx
    rw [hz] at hm
    have he := congrArg e (Subgroup.mem_bot.mp hm)
    exact Subgroup.mem_bot.mpr (by simpa only [e.apply_symm_apply,e.map_one] using! he)
  have hqcover : ∀ N : Subgroup (preE7NonPairAction 8 U),
      N.Normal → N ≠ ⊥ → q.ker ≤ N := by
    intro N hN hne x hx
    let M := N.map e.toMonoidHom
    have hM : M.Normal := hN.map e.toMonoidHom e.surjective
    have hMne : M ≠ ⊥ := by
      intro hz
      apply hne
      apply le_antisymm _ bot_le
      intro n hn
      have hm : e n ∈ M := ⟨n,hn,rfl⟩
      rw [hz] at hm
      exact Subgroup.mem_bot.mpr
        (e.injective ((Subgroup.mem_bot.mp hm).trans e.map_one.symm))
    obtain ⟨n,hn,he⟩ := hfcover M hM hMne (show e x ∈ centralProjection.ker from hx)
    exact e.injective he ▸ hn
  apply FourPairRetainedChain.characterModel q hq hqne hqcover smallAction (by norm_num)
  · rw [smallAction_ker]
    exact projC_ne_bot
  · intro M hM hne
    rw [smallAction_ker]
    exact projC_normal_cover M hM hne

/-- The exact original-action equivalence on the actual Y2 canonical branch.
The matching point relabelling and conjugator are retained throughout. -/
def sourceEquivOfMatch (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index = (12 : Fin 24)) :
    preE7PairAction 4 p ≃* Original := by
  let A := preE7PairAction 4 p
  let B := relabelSubgroup M.points A
  have hconj : relabelSubgroup M.conjugator B = Original := by
    calc
      relabelSubgroup M.conjugator B = MulAut.conj M.conjugator • B := by
        change B.map M.conjugator.permCongrHom.toMonoidHom = _
        rw [Subgroup.pointwise_smul_def]
        congr 1
      _ = (DegreeTwoPairedEightSharedTops.interface M.index).top := M.matched
      _ = Original := by
        rw [hindex]
        change Subgroup.closure
          (Set.range PrimitiveAffineEightFrameTop13TopCertificate.generators) = Original
        exact original_eq_top13.symm
  exact (BinaryPairFrame.sourceRelabelEquiv (U := A) M.points).trans
    ((BinaryPairFrame.sourceRelabelEquiv (U := B) M.conjugator).trans
      (MulEquiv.subgroupCongr hconj))

/-- The actual Y2 branch in the existing published four-pair row type.
A future exhaustive dispatcher calls this when its bare catalogue match
has index12; no target certificate callback is assumed. -/
def rowOfMatch (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index = (12 : Fin 24)) :
    PublishedDegreeTwoFourPairRow (preE7FourPairNonPairAction p) :=
  .character (characterModel (sourceEquivOfMatch p M hindex))

end SymmetricSubgroupAsymptotics.FourPairY2CanonicalRow

end

end

section

/-! Actual canonical Y3 branch. The first central kernel is proved inside
its original eight-point source; the lower group is the existing TF Xg.
All original normals, including the first central kernel itself, are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY3CanonicalRow
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open FourPairY3CentralGraph TwoFourDiagonal

private theorem original_generators_checked : ∀ (j : Fin 5) (x : Fin 8),
    sourceGenerators j x = PrimitiveAffineEightFrameTop15TopCertificate.generators j x := by
  decide +kernel

theorem original_eq_source : Original = FourPairY345CentralFrames.source 0 := by
  have h : sourceGenerators = PrimitiveAffineEightFrameTop15TopCertificate.generators :=
    funext (fun j => Equiv.ext (original_generators_checked j))
  change Subgroup.closure (Set.range sourceGenerators) = _
  rw [h]
  exact FourPairY345CentralFrames.source_eq_top15.symm

def sourceEquiv : Original ≃* FourPairY345CentralFrames.source 0 :=
  MulEquiv.subgroupCongr original_eq_source

def centralElement : Original :=
  sourceEquiv.symm (FourPairY345CentralFrames.constantKernel 0)

private theorem central_points_checked : ∀ x : Fin 8,
    FourPairY345CentralFrames.constantPermutation 0 x = centralFlip x := by
  decide +kernel

theorem centralElement_val : (centralElement : Equiv.Perm (Fin 8)) = centralFlip := by
  change ((FourPairY345CentralFrames.constantKernel 0 :
    FourPairY345CentralFrames.source 0) : Equiv.Perm (Fin 8)) = centralFlip
  exact Equiv.ext central_points_checked

private theorem central_ne_one_checked : centralFlip (0 : Fin 8) ≠ 0 := by
  decide +kernel

theorem central_mem_normal (N : Subgroup Original) (hN : N.Normal) (hne : N ≠ ⊥) :
    centralElement ∈ N := by
  let M := N.map sourceEquiv.toMonoidHom
  have hM : M.Normal := hN.map sourceEquiv.toMonoidHom sourceEquiv.surjective
  have hMne : M ≠ ⊥ := by
    intro hz
    apply hne
    apply le_antisymm _ bot_le
    intro n hn
    have hm : sourceEquiv n ∈ M := ⟨n,hn,rfl⟩
    rw [hz] at hm
    exact Subgroup.mem_bot.mpr
      (sourceEquiv.injective ((Subgroup.mem_bot.mp hm).trans sourceEquiv.map_one.symm))
  obtain ⟨n,hn,he⟩ :=
    FourPairY345CentralFrames.constant_mem_every_nontrivial_normal 0 M hM hMne
  have he' : n = centralElement := by
    apply sourceEquiv.injective
    exact he.trans (sourceEquiv.apply_symm_apply _).symm
  exact he' ▸ hn

theorem firstStage : projection.ker ≠ ⊥ ∧
    ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → projection.ker ≤ N := by
  have hc : centralElement ∈ projection.ker :=
    (kernel_mem_iff centralElement).mpr (Or.inr centralElement_val)
  constructor
  · intro hz
    have he := congrArg (fun g : Original => (g : Equiv.Perm (Fin 8)) 0)
      (Subgroup.mem_bot.mp (hz ▸ hc))
    change (centralElement : Equiv.Perm (Fin 8)) 0 = 0 at he
    rw [centralElement_val] at he
    exact central_ne_one_checked he
  · intro N hN hne x hx
    rcases (kernel_mem_iff x).mp hx with h | h
    · exact h.symm ▸ N.one_mem
    · have he : x = centralElement := Subtype.ext (h.trans centralElement_val.symm)
      exact he.symm ▸ central_mem_normal N hN hne

private def centralProjection : Original →* Xg :=
  FourPairY3TFImage.imageEquiv.toMonoidHom.comp projection

private theorem centralProjection_ker : centralProjection.ker = projection.ker := by
  apply Subgroup.ext
  intro g
  change FourPairY3TFImage.imageEquiv (projection g) = 1 ↔ projection g = 1
  constructor
  · intro h
    exact FourPairY3TFImage.imageEquiv.injective
      (h.trans FourPairY3TFImage.imageEquiv.map_one.symm)
  · intro h
    rw [h,map_one]

def characterModel {U : PreE7NonPairActionClass 8}
    (e : preE7NonPairAction 8 U ≃* Original) : CertifiedFourPairCharacterModel U := by
  let q := centralProjection.comp e.toMonoidHom
  have hq : Function.Surjective q :=
    FourPairY3TFImage.imageEquiv.surjective.comp (projection_surjective.comp e.surjective)
  have hfne : centralProjection.ker ≠ ⊥ := by
    rw [centralProjection_ker]
    exact firstStage.1
  have hfcover : ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → centralProjection.ker ≤ N := by
    intro N hN hne
    rw [centralProjection_ker]
    exact firstStage.2 N hN hne
  have hqne : q.ker ≠ ⊥ := by
    intro hz
    apply hfne
    apply le_antisymm _ bot_le
    intro x hx
    have hm : e.symm x ∈ q.ker := by
      change centralProjection (e (e.symm x)) = 1
      simpa only [e.apply_symm_apply] using! hx
    rw [hz] at hm
    have he := congrArg e (Subgroup.mem_bot.mp hm)
    exact Subgroup.mem_bot.mpr (by simpa only [e.apply_symm_apply,e.map_one] using! he)
  have hqcover : ∀ N : Subgroup (preE7NonPairAction 8 U),
      N.Normal → N ≠ ⊥ → q.ker ≤ N := by
    intro N hN hne x hx
    let M := N.map e.toMonoidHom
    have hM : M.Normal := hN.map e.toMonoidHom e.surjective
    have hMne : M ≠ ⊥ := by
      intro hz
      apply hne
      apply le_antisymm _ bot_le
      intro n hn
      have hm : e n ∈ M := ⟨n,hn,rfl⟩
      rw [hz] at hm
      exact Subgroup.mem_bot.mpr
        (e.injective ((Subgroup.mem_bot.mp hm).trans e.map_one.symm))
    obtain ⟨n,hn,he⟩ := hfcover M hM hMne (show e x ∈ centralProjection.ker from hx)
    exact e.injective he ▸ hn
  exact TFXgExistingQuotientSocles.characterModel q hq hqne hqcover

/-- Real branch at canonical index 14; no certificate-valued callback. -/
def rowOfMatch (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index = (14 : Fin 24)) :
    PublishedDegreeTwoFourPairRow (preE7FourPairNonPairAction p) :=
  .character (characterModel
    ((FourPairY345CanonicalMatches.sourceEquivOfMatch 0 p M hindex).trans sourceEquiv.symm))

end SymmetricSubgroupAsymptotics.FourPairY3CanonicalRow
end

end

section

/-! Actual canonical Y4 branch. The first central kernel is proved inside
its original eight-point source; the lower group is the existing TF Xg.
All original normals, including the first central kernel itself, are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY4CanonicalRow
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open FourPairY4CentralGraph TwoFourDiagonal

private theorem original_generators_checked : ∀ (j : Fin 5) (x : Fin 8),
    sourceGenerators j x = PrimitiveAffineEightFrameTop16TopCertificate.generators j x := by
  decide +kernel

theorem original_eq_source : Original = FourPairY345CentralFrames.source 1 := by
  have h : sourceGenerators = PrimitiveAffineEightFrameTop16TopCertificate.generators :=
    funext (fun j => Equiv.ext (original_generators_checked j))
  change Subgroup.closure (Set.range sourceGenerators) = _
  rw [h]
  exact FourPairY345CentralFrames.source_eq_top16.symm

def sourceEquiv : Original ≃* FourPairY345CentralFrames.source 1 :=
  MulEquiv.subgroupCongr original_eq_source

def centralElement : Original :=
  sourceEquiv.symm (FourPairY345CentralFrames.constantKernel 1)

private theorem central_points_checked : ∀ x : Fin 8,
    FourPairY345CentralFrames.constantPermutation 1 x = centralFlip x := by
  decide +kernel

theorem centralElement_val : (centralElement : Equiv.Perm (Fin 8)) = centralFlip := by
  change ((FourPairY345CentralFrames.constantKernel 1 :
    FourPairY345CentralFrames.source 1) : Equiv.Perm (Fin 8)) = centralFlip
  exact Equiv.ext central_points_checked

private theorem central_ne_one_checked : centralFlip (0 : Fin 8) ≠ 0 := by
  decide +kernel

theorem central_mem_normal (N : Subgroup Original) (hN : N.Normal) (hne : N ≠ ⊥) :
    centralElement ∈ N := by
  let M := N.map sourceEquiv.toMonoidHom
  have hM : M.Normal := hN.map sourceEquiv.toMonoidHom sourceEquiv.surjective
  have hMne : M ≠ ⊥ := by
    intro hz
    apply hne
    apply le_antisymm _ bot_le
    intro n hn
    have hm : sourceEquiv n ∈ M := ⟨n,hn,rfl⟩
    rw [hz] at hm
    exact Subgroup.mem_bot.mpr
      (sourceEquiv.injective ((Subgroup.mem_bot.mp hm).trans sourceEquiv.map_one.symm))
  obtain ⟨n,hn,he⟩ :=
    FourPairY345CentralFrames.constant_mem_every_nontrivial_normal 1 M hM hMne
  have he' : n = centralElement := by
    apply sourceEquiv.injective
    exact he.trans (sourceEquiv.apply_symm_apply _).symm
  exact he' ▸ hn

theorem firstStage : projection.ker ≠ ⊥ ∧
    ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → projection.ker ≤ N := by
  have hc : centralElement ∈ projection.ker :=
    (kernel_mem_iff centralElement).mpr (Or.inr centralElement_val)
  constructor
  · intro hz
    have he := congrArg (fun g : Original => (g : Equiv.Perm (Fin 8)) 0)
      (Subgroup.mem_bot.mp (hz ▸ hc))
    change (centralElement : Equiv.Perm (Fin 8)) 0 = 0 at he
    rw [centralElement_val] at he
    exact central_ne_one_checked he
  · intro N hN hne x hx
    rcases (kernel_mem_iff x).mp hx with h | h
    · exact h.symm ▸ N.one_mem
    · have he : x = centralElement := Subtype.ext (h.trans centralElement_val.symm)
      exact he.symm ▸ central_mem_normal N hN hne

private def centralProjection : Original →* Xg :=
  FourPairY4TFImage.imageEquiv.toMonoidHom.comp projection

private theorem centralProjection_ker : centralProjection.ker = projection.ker := by
  apply Subgroup.ext
  intro g
  change FourPairY4TFImage.imageEquiv (projection g) = 1 ↔ projection g = 1
  constructor
  · intro h
    exact FourPairY4TFImage.imageEquiv.injective
      (h.trans FourPairY4TFImage.imageEquiv.map_one.symm)
  · intro h
    rw [h,map_one]

def characterModel {U : PreE7NonPairActionClass 8}
    (e : preE7NonPairAction 8 U ≃* Original) : CertifiedFourPairCharacterModel U := by
  let q := centralProjection.comp e.toMonoidHom
  have hq : Function.Surjective q :=
    FourPairY4TFImage.imageEquiv.surjective.comp (projection_surjective.comp e.surjective)
  have hfne : centralProjection.ker ≠ ⊥ := by
    rw [centralProjection_ker]
    exact firstStage.1
  have hfcover : ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → centralProjection.ker ≤ N := by
    intro N hN hne
    rw [centralProjection_ker]
    exact firstStage.2 N hN hne
  have hqne : q.ker ≠ ⊥ := by
    intro hz
    apply hfne
    apply le_antisymm _ bot_le
    intro x hx
    have hm : e.symm x ∈ q.ker := by
      change centralProjection (e (e.symm x)) = 1
      simpa only [e.apply_symm_apply] using! hx
    rw [hz] at hm
    have he := congrArg e (Subgroup.mem_bot.mp hm)
    exact Subgroup.mem_bot.mpr (by simpa only [e.apply_symm_apply,e.map_one] using! he)
  have hqcover : ∀ N : Subgroup (preE7NonPairAction 8 U),
      N.Normal → N ≠ ⊥ → q.ker ≤ N := by
    intro N hN hne x hx
    let M := N.map e.toMonoidHom
    have hM : M.Normal := hN.map e.toMonoidHom e.surjective
    have hMne : M ≠ ⊥ := by
      intro hz
      apply hne
      apply le_antisymm _ bot_le
      intro n hn
      have hm : e n ∈ M := ⟨n,hn,rfl⟩
      rw [hz] at hm
      exact Subgroup.mem_bot.mpr
        (e.injective ((Subgroup.mem_bot.mp hm).trans e.map_one.symm))
    obtain ⟨n,hn,he⟩ := hfcover M hM hMne (show e x ∈ centralProjection.ker from hx)
    exact e.injective he ▸ hn
  exact TFXgExistingQuotientSocles.characterModel q hq hqne hqcover

/-- Real branch at canonical index 15; no certificate-valued callback. -/
def rowOfMatch (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index = (15 : Fin 24)) :
    PublishedDegreeTwoFourPairRow (preE7FourPairNonPairAction p) :=
  .character (characterModel
    ((FourPairY345CanonicalMatches.sourceEquivOfMatch 1 p M hindex).trans sourceEquiv.symm))

end SymmetricSubgroupAsymptotics.FourPairY4CanonicalRow
end

end

section

/-! Actual canonical Y5 branch. The first central kernel is proved inside
its original eight-point source; the lower group is the existing TF Xs.
All original normals, including the first central kernel itself, are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY5CanonicalRow
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open FourPairY5CentralGraph TwoFourDiagonal

private theorem original_generators_checked : ∀ (j : Fin 6) (x : Fin 8),
    sourceGenerators j x = PrimitiveAffineEightFrameTop17TopCertificate.generators j x := by
  decide +kernel

theorem original_eq_source : Original = FourPairY345CentralFrames.source 2 := by
  have h : sourceGenerators = PrimitiveAffineEightFrameTop17TopCertificate.generators :=
    funext (fun j => Equiv.ext (original_generators_checked j))
  change Subgroup.closure (Set.range sourceGenerators) = _
  rw [h]
  rfl

def sourceEquiv : Original ≃* FourPairY345CentralFrames.source 2 :=
  MulEquiv.subgroupCongr original_eq_source

def centralElement : Original :=
  sourceEquiv.symm (FourPairY345CentralFrames.constantKernel 2)

private theorem central_points_checked : ∀ x : Fin 8,
    FourPairY345CentralFrames.constantPermutation 2 x = centralFlip x := by
  decide +kernel

theorem centralElement_val : (centralElement : Equiv.Perm (Fin 8)) = centralFlip := by
  change ((FourPairY345CentralFrames.constantKernel 2 :
    FourPairY345CentralFrames.source 2) : Equiv.Perm (Fin 8)) = centralFlip
  exact Equiv.ext central_points_checked

private theorem central_ne_one_checked : centralFlip (0 : Fin 8) ≠ 0 := by
  decide +kernel

theorem central_mem_normal (N : Subgroup Original) (hN : N.Normal) (hne : N ≠ ⊥) :
    centralElement ∈ N := by
  let M := N.map sourceEquiv.toMonoidHom
  have hM : M.Normal := hN.map sourceEquiv.toMonoidHom sourceEquiv.surjective
  have hMne : M ≠ ⊥ := by
    intro hz
    apply hne
    apply le_antisymm _ bot_le
    intro n hn
    have hm : sourceEquiv n ∈ M := ⟨n,hn,rfl⟩
    rw [hz] at hm
    exact Subgroup.mem_bot.mpr
      (sourceEquiv.injective ((Subgroup.mem_bot.mp hm).trans sourceEquiv.map_one.symm))
  obtain ⟨n,hn,he⟩ :=
    FourPairY345CentralFrames.constant_mem_every_nontrivial_normal 2 M hM hMne
  have he' : n = centralElement := by
    apply sourceEquiv.injective
    exact he.trans (sourceEquiv.apply_symm_apply _).symm
  exact he' ▸ hn

theorem firstStage : projection.ker ≠ ⊥ ∧
    ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → projection.ker ≤ N := by
  have hc : centralElement ∈ projection.ker :=
    (kernel_mem_iff centralElement).mpr (Or.inr centralElement_val)
  constructor
  · intro hz
    have he := congrArg (fun g : Original => (g : Equiv.Perm (Fin 8)) 0)
      (Subgroup.mem_bot.mp (hz ▸ hc))
    change (centralElement : Equiv.Perm (Fin 8)) 0 = 0 at he
    rw [centralElement_val] at he
    exact central_ne_one_checked he
  · intro N hN hne x hx
    rcases (kernel_mem_iff x).mp hx with h | h
    · exact h.symm ▸ N.one_mem
    · have he : x = centralElement := Subtype.ext (h.trans centralElement_val.symm)
      exact he.symm ▸ central_mem_normal N hN hne

private def centralProjection : Original →* Xs :=
  FourPairY5TFImage.imageEquiv.toMonoidHom.comp projection

private theorem centralProjection_ker : centralProjection.ker = projection.ker := by
  apply Subgroup.ext
  intro g
  change FourPairY5TFImage.imageEquiv (projection g) = 1 ↔ projection g = 1
  constructor
  · intro h
    exact FourPairY5TFImage.imageEquiv.injective
      (h.trans FourPairY5TFImage.imageEquiv.map_one.symm)
  · intro h
    rw [h,map_one]

def characterModel {U : PreE7NonPairActionClass 8}
    (e : preE7NonPairAction 8 U ≃* Original) : CertifiedFourPairCharacterModel U := by
  let q := centralProjection.comp e.toMonoidHom
  have hq : Function.Surjective q :=
    FourPairY5TFImage.imageEquiv.surjective.comp (projection_surjective.comp e.surjective)
  have hfne : centralProjection.ker ≠ ⊥ := by
    rw [centralProjection_ker]
    exact firstStage.1
  have hfcover : ∀ N : Subgroup Original, N.Normal → N ≠ ⊥ → centralProjection.ker ≤ N := by
    intro N hN hne
    rw [centralProjection_ker]
    exact firstStage.2 N hN hne
  have hqne : q.ker ≠ ⊥ := by
    intro hz
    apply hfne
    apply le_antisymm _ bot_le
    intro x hx
    have hm : e.symm x ∈ q.ker := by
      change centralProjection (e (e.symm x)) = 1
      simpa only [e.apply_symm_apply] using! hx
    rw [hz] at hm
    have he := congrArg e (Subgroup.mem_bot.mp hm)
    exact Subgroup.mem_bot.mpr (by simpa only [e.apply_symm_apply,e.map_one] using! he)
  have hqcover : ∀ N : Subgroup (preE7NonPairAction 8 U),
      N.Normal → N ≠ ⊥ → q.ker ≤ N := by
    intro N hN hne x hx
    let M := N.map e.toMonoidHom
    have hM : M.Normal := hN.map e.toMonoidHom e.surjective
    have hMne : M ≠ ⊥ := by
      intro hz
      apply hne
      apply le_antisymm _ bot_le
      intro n hn
      have hm : e n ∈ M := ⟨n,hn,rfl⟩
      rw [hz] at hm
      exact Subgroup.mem_bot.mpr
        (e.injective ((Subgroup.mem_bot.mp hm).trans e.map_one.symm))
    obtain ⟨n,hn,he⟩ := hfcover M hM hMne (show e x ∈ centralProjection.ker from hx)
    exact e.injective he ▸ hn
  exact TFXsRetainedCharacterModel.characterModel q hq hqne hqcover

/-- Real branch at canonical index 16; no certificate-valued callback. -/
def rowOfMatch (p : PreE7PairActionClass 4)
    (M : DegreeEightCanonicalCatalogue.TransitiveLiteralMatch (preE7PairAction 4 p))
    (hindex : M.index = (16 : Fin 24)) :
    PublishedDegreeTwoFourPairRow (preE7FourPairNonPairAction p) :=
  .character (characterModel
    ((FourPairY345CanonicalMatches.sourceEquivOfMatch 2 p M hindex).trans sourceEquiv.symm))

end SymmetricSubgroupAsymptotics.FourPairY5CanonicalRow
end

end
