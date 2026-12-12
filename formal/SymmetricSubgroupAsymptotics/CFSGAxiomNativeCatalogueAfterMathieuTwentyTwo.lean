import SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree
import SymmetricSubgroupAsymptotics.MathieuTwentyTwoActualPermutationChartEquivalence

/-! SOURCE ONLY, UNCHECKED. Install only the actual M22 carrier comparison.
The remaining callback is unchanged for every other constructor. This module
makes no assertion that the remaining callback is inhabited, and does not
establish a global classification or T1 theorem. Select only after the exact
M22 carrier-equivalence source passes its separate primary-owned gate. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.Remaining i ∧
    i ≠ .sporadic .M22

/-- No historical simplicity or presentation-recognition premise is used. -/
def mathieuTwentyTwoWitness : ModelWitness TauCeti.SporadicName.M22.Group := by
  let j : CFSG.Index := .sporadic .m22
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.M22.Group ≃* CFSG.Models.Mathieu22
  exact MathieuTwentyTwoActualPermutationChartEquivalence.actualEquivOld

theorem remaining_not_mathieuTwentyTwo (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M22 := h.2

theorem remaining_not_coThree (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Co3 :=
  CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.remaining_not_coThree i h.1

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .M22
  · subst i
    exact ⟨mathieuTwentyTwoWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo
