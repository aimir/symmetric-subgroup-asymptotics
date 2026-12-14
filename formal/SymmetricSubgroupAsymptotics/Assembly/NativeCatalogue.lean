import SymmetricSubgroupAsymptotics.Assembly.CFSGAxiomNativeCatalogueCarrierData
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.TauCetiTwistedAOldModel
import SymmetricSubgroupAsymptotics.Assembly.TauCetiSuzukiOldMatrixModel
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoThreeActualTauCetiOldModelEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.MathieuTwentyTwoActualPermutationChartEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M11ActualNativeOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.TauCetiTwistedDOldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12ActualNativeOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiUntwistedE6OldModel
import SymmetricSubgroupAsymptotics.Assembly.TauCetiUntwistedESevenEightOldModels
import SymmetricSubgroupAsymptotics.Assembly.TauCetiTwistedE6OldModel
import SymmetricSubgroupAsymptotics.Assembly.TauCetiTrialityD4OldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFiniteSporadicCarrierEquivalences
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.SuzActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1ActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONanActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNActualClassifiedOldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Lyons.LyActualClassifiedOldEquivalence
section

/-! Internal discharge of EVERY valid graph-twisted-A carrier obligation.
The predecessor's native G2/F4 targets and all completed old bridges are
retained. The only callback is for constructors still genuinely unfinished.
This does not alter the public CFSG axiom or assert that callback inhabited. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedA
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def IsTwistedA (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid),
    i = .lie ⟨.twistedA r q,hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGCatalogueWithNativeGTwoFFour.Remaining i ∧ ¬IsTwistedA i

/-- Actual carrier map, indexed by the SAME valid classifier datum. -/
def twistedAWitness (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.twistedA r q) : ModelWitness d.Group := by
  have hv : (LieTypeIndex.twistedA r q).Valid := hd ▸ d.property
  let pp := TauCetiUntwistedAOldModel.oldPrimePower q
  have hrange : 2 ≤ r ∧ (r = 2 → 3 ≤ pp.order) := by
    simpa only [LieTypeIndex.InStandardRange,pp,TauCetiUntwistedAOldModel.oldPrimePower,CFSG.PrimePower.order,
      TauCeti.PrimePower.card_def] using hv.1
  let j : CFSG.Index := .twistedA r pp hrange.1 (by
    intro heq
    have hh := hrange.2 heq
    omega)
  have hj : j ≠ .sporadic .monster := by dsimp only [j]; intro he; cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change ValidLieTypeIndex.Group d ≃* CFSG.Models.TwistedA r pp
  exact TauCetiTwistedAOldModel.classifiedEquivOfEq d r q hd

theorem remaining_not_twistedA (i : TauCeti.CFSGIndex) (h : Remaining i)
    (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid) :
    i ≠ .lie ⟨.twistedA r q,hv⟩ := fun he => h.2 ⟨r,q,hv,he⟩

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGCatalogueWithNativeGTwoFFour.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGCatalogueWithNativeGTwoFFour.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

/-- Installs the proved twisted-A maps and leaves every other previous
obligation exactly where it was. Native G2/F4 remain handled by predecessor. -/
theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueCarrierData.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases ht : IsTwistedA i
  · obtain ⟨r,q,hv,rfl⟩ := ht
    exact ⟨twistedAWitness ⟨.twistedA r q,hv⟩ r q rfl⟩
  · exact bridges i hn ⟨hr,ht⟩


end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedA

end

end

section

/-! Narrow literal-carrier refinement. Every actual valid Suzuki carrier
is sent to its original old matrix model by the proved parameter-shear
comparison. All predecessor targets and remaining callbacks are retained.
No upstream classification theorem or public CFSG axiom is imported. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def IsSuzuki (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid),
    i = .lie ⟨.suzuki m,hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterTwistedA.Remaining i ∧ ¬IsSuzuki i

/-- The SAME actual valid Suzuki classifier carrier, mapped by the proved
old-matrix comparison rather than by constructor-name identification. -/
def suzukiWitness (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    ModelWitness (ValidLieTypeIndex.Group (⟨.suzuki m,hv⟩ : ValidLieTypeIndex)) := by
  have hm : 1 ≤ m := by
    simpa only [LieTypeIndex.InStandardRange] using hv.1
  let j : CFSG.Index := .suzuki m hm
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change ValidLieTypeIndex.Group (⟨.suzuki m,hv⟩ : ValidLieTypeIndex) ≃*
    CFSG.Models.Suzuki m
  exact TauCetiSuzukiOldMatrixModel.actualEquivOld m hv

theorem remaining_not_suzuki (i : TauCeti.CFSGIndex) (h : Remaining i)
    (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    i ≠ .lie ⟨.suzuki m,hv⟩ := fun he => h.2 ⟨m,hv,he⟩

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedA.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedA.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

/-- Installs every valid Suzuki carrier and recovers the exact previous
callback. All other obligations are passed through unchanged. -/
theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterTwistedA.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases hs : IsSuzuki i
  · obtain ⟨m,hv,rfl⟩ := hs
    exact ⟨suzukiWitness m hv⟩
  · exact bridges i hn ⟨hr,hs⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki

end

end

section

/-! Literal actual Co3 carrier installer. The comparison uses the genuine
native-to-TauCeti map and the same decoded matrix seeds. The callback for
every other unfinished constructor is preserved. This module does not
import the upstream classification theorem or claim the callback inhabited. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.Remaining i ∧
    i ≠ .sporadic .Co3

/-- The equivalence has no presentation-recognition or cardinality premise. -/
def coThreeWitness : ModelWitness TauCeti.SporadicName.Co3.Group := by
  let j : CFSG.Index := .sporadic .co3
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change TauCeti.SporadicName.Co3.Group ≃* CFSG.Models.MatrixGroups.Co3.Model
  exact CoThreeActualTauCetiOldModelEquivalence.equiv

theorem remaining_not_coThree (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Co3 := h.2

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterTwistedAAndSuzuki.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .Co3
  · subst i
    exact ⟨coThreeWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterSuzukiAndCoThree

end

end

section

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

end

end

section

/-! SOURCE ONLY, UNCHECKED. Remove only actual M11 from the checked after-M22
carrier frontier. All other carrier obligations retain their existing meaning.
This is not a global CFSG or T1 closure. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndMathieuEleven
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.Remaining i ∧ i ≠ .sporadic .M11

def mathieuElevenWitness : ModelWitness TauCeti.SporadicName.M11.Group := by
  let j : CFSG.Index := .sporadic .m11
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.M11.Group ≃* CFSG.Models.Presentations.M11.Model
  exact M11ActualNativeOldEquivalence.actualEquivOld

theorem remaining_not_mathieuEleven (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M11 := h.2

theorem remaining_not_mathieuTwentyTwo (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M22 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_mathieuTwentyTwo i h.1

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .M11
  · subst i
    exact ⟨mathieuElevenWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndMathieuEleven

end

end

section

/-! SOURCE ONLY, UNCHECKED. Install only actual valid twisted-D carriers after
M22. Every other previous remaining callback is retained. The exact independent
natural fixed/derived/full-centre comparison must pass before selection; this
module neither supplies the remaining callback nor proves global CFSG or T1. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def IsTwistedD (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid),
    i = .lie ⟨.twistedD r q,hv⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.Remaining i ∧ ¬IsTwistedD i

/-- Same actual valid datum and literal old twisted-D target, uniformly in
rank and field characteristic. No recognition or simplicity premise. -/
def twistedDWitness (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val = LieTypeIndex.twistedD r q) : ModelWitness d.Group := by
  have hv : (LieTypeIndex.twistedD r q).Valid := hd ▸ d.property
  have hrange : 4 ≤ r := by
    simpa only [LieTypeIndex.InStandardRange] using hv.1
  let pp := TauCetiUntwistedAOldModel.oldPrimePower q
  let j : CFSG.Index := .twistedD r pp hrange
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩),?_⟩
  change ValidLieTypeIndex.Group d ≃* CFSG.Models.TwistedD r pp
  exact TauCetiTwistedDOldModel.classifiedEquivOfEq d r q hd

theorem remaining_not_twistedD (i : TauCeti.CFSGIndex) (h : Remaining i)
    (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid) :
    i ≠ .lie ⟨.twistedD r q,hv⟩ := fun he => h.2 ⟨r,q,hv,he⟩

theorem remaining_not_mathieuTwentyTwo (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M22 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_mathieuTwentyTwo i h.1

theorem remaining_not_coThree (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Co3 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_coThree i h.1

theorem remaining_not_g2 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    i ≠ .lie ⟨.G2 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_g2 i h.1 q hv

theorem remaining_not_f4 (i : TauCeti.CFSGIndex) (h : Remaining i)
    (q : TauCeti.PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    i ≠ .lie ⟨.F4 q,hv⟩ :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.remaining_not_f4 i h.1 q hv

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

/-- Restore the predecessor callback by handling only the actual twisted-D
constructor; every other branch receives precisely the predecessor obligation. -/
theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwo.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases ht : IsTwistedD i
  · obtain ⟨r,q,hv,rfl⟩ := ht
    exact ⟨twistedDWitness ⟨.twistedD r q,hv⟩ r q rfl⟩
  · exact bridges i hn ⟨hr,ht⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD

end

end

section

/-! SOURCE ONLY, UNCHECKED. Remove only actual M11 from the checked after-M22
carrier frontier. All other carrier obligations retain their existing meaning.
This is not a global CFSG or T1 closure. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.Remaining i ∧ i ≠ .sporadic .M11

def mathieuElevenWitness : ModelWitness TauCeti.SporadicName.M11.Group :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndMathieuEleven.mathieuElevenWitness

theorem remaining_not_mathieuEleven (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M11 := h.2

theorem remaining_not_mathieuTwentyTwo (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M22 :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.remaining_not_mathieuTwentyTwo i h.1

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedD.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .M11
  · subst i
    exact ⟨mathieuElevenWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven

end

end

section

/-! SOURCE ONLY, UNCHECKED. Remove ONLY actualM12 from the checked joint
M11/TwistedD internal carrier frontier. All other callbacks retain their exact
meaning. No global classifier or publicT1 assertion is made here. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven.Remaining i ∧ i ≠ .sporadic .M12

def mathieuTwelveWitness : ModelWitness TauCeti.SporadicName.M12.Group := by
  let j : CFSG.Index := .sporadic .m12
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.M12.Group ≃* CFSG.Models.Presentations.M12.Model
  exact M12ActualNativeOldEquivalence.actualEquivOld

theorem remaining_not_mathieuTwelve (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .M12 := h.2

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuEleven.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .M12
  · subst i
    exact ⟨mathieuTwelveWitness⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve

end

end

section

/-! Internal carrier-only successor. Exactly the three untwisted E kinds
are removed from the previous M12 frontier, using actual all-characteristic
classified-carrier equivalences. No global classification/T1 assertion. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedE
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

inductive Kind where
  | e6 | e7 | e8

def lieType : Kind → TauCeti.PrimePower → LieTypeIndex
  | .e6, q => .E6 q
  | .e7, q => .E7 q
  | .e8, q => .E8 q

abbrev oldPrimePower := TauCetiUntwistedE6OldModel.oldPrimePower

def oldIndex : Kind → TauCeti.PrimePower → CFSG.Index
  | .e6, q => .E6 (oldPrimePower q)
  | .e7, q => .E7 (oldPrimePower q)
  | .e8, q => .E8 (oldPrimePower q)

theorem oldIndex_not_monster (k : Kind) (q : TauCeti.PrimePower) :
    oldIndex k q ≠ .sporadic .monster := by
  cases k <;> intro h <;> cases h

/-- The same valid index and actual field are retained in every branch. -/
def exceptionalEquiv (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : d.Group ≃* (oldIndex k q).Model := by
  cases k with
  | e6 => exact TauCetiUntwistedE6OldModel.equivOfEq d q hd
  | e7 => exact TauCetiUntwistedESevenEightOldModels.E7OfEq d q hd
  | e8 => exact TauCetiUntwistedESevenEightOldModels.E8OfEq d q hd

def exceptionalWitness (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ModelWitness d.Group :=
  ⟨.inl (.inl ⟨oldIndex k q, oldIndex_not_monster k q⟩), exceptionalEquiv k d q hd⟩

def IsUntwistedE (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (d : ValidLieTypeIndex) (k : Kind) (q : TauCeti.PrimePower),
    i = .lie d ∧ d.val = lieType k q

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve.Remaining i ∧
    ¬IsUntwistedE i

theorem remaining_not_untwistedE (i : TauCeti.CFSGIndex) (h : Remaining i) :
    ¬IsUntwistedE i := h.2

theorem remaining_not_kind (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ¬Remaining (.lie d) := by
  intro h
  exact h.2 ⟨d,k,q,rfl,hd⟩

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterMathieuTwentyTwoAndTwistedDAndMathieuElevenAndMathieuTwelve.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : IsUntwistedE i
  · obtain ⟨d,k,q,rfl,hd⟩ := he
    exact ⟨exceptionalWitness k d q hd⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedE

end

end

section

/-! Internal carrier-only successor. Exactly the twisted-E6 and triality-D4 kinds
are removed from the previous untwisted-E frontier, using actual all-characteristic
classified-carrier equivalences. No global classification/T1 assertion. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional
open TauCeti
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

inductive Kind where
  | twistedE6 | trialityD4

def lieType : Kind → TauCeti.PrimePower → LieTypeIndex
  | .twistedE6, q => .twistedE6 q
  | .trialityD4, q => .trialityD4 q

abbrev oldPrimePower := TauCetiTwistedE6OldModel.oldPrimePower

def oldIndex : Kind → TauCeti.PrimePower → CFSG.Index
  | .twistedE6, q => .twistedE6 (oldPrimePower q)
  | .trialityD4, q => .trialityD4 (oldPrimePower q)

theorem oldIndex_not_monster (k : Kind) (q : TauCeti.PrimePower) :
    oldIndex k q ≠ .sporadic .monster := by
  cases k <;> intro h <;> cases h

/-- The same valid index and actual field are retained in every branch. -/
def exceptionalEquiv (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : d.Group ≃* (oldIndex k q).Model := by
  cases k with
  | twistedE6 => exact TauCetiTwistedE6OldModel.equivOfEq d q hd
  | trialityD4 => exact TauCetiTrialityD4OldModel.equivOfEq d q hd

def exceptionalWitness (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ModelWitness d.Group :=
  ⟨.inl (.inl ⟨oldIndex k q, oldIndex_not_monster k q⟩), exceptionalEquiv k d q hd⟩

def IsTwistedExceptional (i : TauCeti.CFSGIndex) : Prop :=
  ∃ (d : ValidLieTypeIndex) (k : Kind) (q : TauCeti.PrimePower),
    i = .lie d ∧ d.val = lieType k q

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterUntwistedE.Remaining i ∧
    ¬IsTwistedExceptional i

theorem remaining_not_twistedExceptional (i : TauCeti.CFSGIndex) (h : Remaining i) :
    ¬IsTwistedExceptional i := h.2

theorem remaining_not_kind (k : Kind) (d : ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (hd : d.val = lieType k q) : ¬Remaining (.lie d) := by
  intro h
  exact h.2 ⟨d,k,q,rfl,hd⟩

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterUntwistedE.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : IsTwistedExceptional i
  · obtain ⟨d,k,q,rfl,hd⟩ := he
    exact ⟨exceptionalWitness k d q hd⟩
  · exact bridges i hn ⟨hr,he⟩

end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional

end

end

section

/-! Carrier-only successor installing the constructed finite-native menu.
No historical J2/Ru/Th equivalence and no global classification/T1 assertion.
The predecessor is the checked joint E6/E7/E8/twisted-E6/triality-D4 installer.
Its existing predicates and source proofs are reused from the current pinned checkout. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh
open TauCeti CFSGNativeFiniteSporadicData
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def finiteWitness (j : Index) : ModelWitness (actualName j).Group :=
  ⟨.inr (.finite j), (NativeFiniteSporadicCarrierEquivalences.equiv j).symm⟩

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.Remaining i ∧
    ∀ j : Index, i ≠ .sporadic (actualName j)

theorem remaining_not_j2 (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .J2 := h.2 .j2

theorem remaining_not_ru (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Ru := h.2 .ru

theorem remaining_not_th (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Th := h.2 .th

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : ∃ j : Index, i = .sporadic (actualName j)
  · obtain ⟨j,rfl⟩ := he
    exact ⟨finiteWitness j⟩
  · exact bridges i hn ⟨hr,fun j hj => he ⟨j,hj⟩⟩
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiniteJTwoRuTh

end

end

section

/-! SOURCE ONLY, UNCHECKED. Installs only the sporadic Suz classified carrier
into the checked five-exceptional-Lie predecessor. Other carrier predicates,
literal/native G2/F4 witnesses, and quantitative payload callbacks are retained.
This source does not assert global CFSG or T1 closure. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.Remaining i ∧
    i ≠ .sporadic .Suz

def sporadicSuzWitness : ModelWitness TauCeti.SporadicName.Suz.Group := by
  let j : CFSG.Index := .sporadic .suz
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.Suz.Group ≃* CFSG.Models.MatrixGroups.Suz.Model
  exact SuzActualClassifiedOldEquivalence.actualEquivOld

theorem remaining_not_sporadicSuz (i : TauCeti.CFSGIndex) (h : Remaining i) :
    i ≠ .sporadic .Suz := h.2

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterUntwistedEAndTwistedExceptional.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : i = .sporadic .Suz
  · subst i
    exact ⟨sporadicSuzWitness⟩
  · exact bridges i hn ⟨hr,he⟩
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz

end

end

section

/-! SOURCE ONLY, UNCHECKED. Exact four-family dispatcher following sporadic
Suz. Other predecessor carrier predicates, native G2/F4 witnesses and payload
callbacks are reused unchanged. No global classifier or T1 closure claimed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics
open CFSGCatalogueWithNativeGTwoFFour (ModelWitness)
inductive Kind where
  | co1 | onan | hn | ly

def actualName : Kind → TauCeti.SporadicName
  | .co1 => .Co1
  | .onan => .ONan
  | .hn => .HN
  | .ly => .Ly

def co1Witness : ModelWitness TauCeti.SporadicName.Co1.Group := by
  let j : CFSG.Index := .sporadic .co1
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.Co1.Group ≃* CFSG.Models.MatrixGroups.Co1.Model
  exact Co1ActualClassifiedOldEquivalence.actualEquivOld

def onanWitness : ModelWitness TauCeti.SporadicName.ONan.Group := by
  let j : CFSG.Index := .sporadic .onan
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.ONan.Group ≃* CFSG.Models.MatrixGroups.ON.Model
  exact ONanActualClassifiedOldEquivalence.actualEquivOld

def hnWitness : ModelWitness TauCeti.SporadicName.HN.Group := by
  let j : CFSG.Index := .sporadic .hn
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.HN.Group ≃* CFSG.Models.MatrixGroups.HN.Model
  exact HNActualClassifiedOldEquivalence.actualEquivOld

def lyWitness : ModelWitness TauCeti.SporadicName.Ly.Group := by
  let j : CFSG.Index := .sporadic .ly
  have hj : j ≠ .sporadic .monster := by
    dsimp only [j]
    intro he
    cases he
  refine ⟨.inl (.inl ⟨j,hj⟩), ?_⟩
  change TauCeti.SporadicName.Ly.Group ≃* CFSG.Models.MatrixGroups.Ly.Model
  exact LyActualClassifiedOldEquivalence.actualEquivOld

def witness : (k : Kind) → ModelWitness (actualName k).Group
  | .co1 => co1Witness
  | .onan => onanWitness
  | .hn => hnWitness
  | .ly => lyWitness

def Remaining (i : TauCeti.CFSGIndex) : Prop :=
  CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz.Remaining i ∧
    ∀ k : Kind, i ≠ .sporadic (actualName k)

def RemainingCarrierBridges : Prop :=
  ∀ (i : TauCeti.CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬IsMulCommutative i.Group → Remaining i → Nonempty (ModelWitness i.Group)

theorem toPrevious (bridges : RemainingCarrierBridges) :
    CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndSporadicSuz.RemainingCarrierBridges := by
  intro i _ _ hn hr
  classical
  by_cases he : ∃ k : Kind, i = .sporadic (actualName k)
  · obtain ⟨k,rfl⟩ := he
    exact ⟨witness k⟩
  · exact bridges i hn ⟨hr,fun k hk => he ⟨k,hk⟩⟩
end SymmetricSubgroupAsymptotics.CFSGAxiomNativeCatalogueAfterFiveExceptionalLieAndFiveMatrixSporadics

end

end
