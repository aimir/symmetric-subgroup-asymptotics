import SymmetricSubgroupAsymptotics.Primitive.Affine.EncodedPermutationConjugacyCover
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow23To24TopCertificate
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow25To26TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow27TopCertificate
section

/-!
# Original-row conjugacy cover for selected sixteen-frame row 23

The selected witness uses the retained 768 original rows and historical
24 representative labels. Every conjugator is an index in those same rows.
The literal data were transcribed from the selected original-conjugacy
witness file; the pointwise equations below are the proof obligations.
No class-separation or centralizer-count theorem is used by this cover.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23ConjugacyCover

abbrev Source := PrimitiveAffineSixteenFrameRow23TopCertificate.Source
local instance sourceGroup : Group Source :=
  PrimitiveAffineSixteenFrameRow23TopCertificate.group

private abbrev certificate := PrimitiveAffineSixteenFrameRow23TopCertificate.certificate

private def representativeTable : Array (Fin 768) :=
  #[0,552,379,645,16,314,266,1,228,332,706,115,67,641,630,763,58,346,431,104,705,487,749,318]

private def labelTable : Array (Fin 24) :=
  #[0,7,6,4,4,12,8,7,10,19,8,6,6,6,18,6,4,17,10,6,16,18,16,6,8,11,8,21,11,19,11,22,21,22,8,11,11,21,8,6,6,18,6,6,18,8,6,18,18,18,11,6,6,6,18,6,16,18,16,8,22,11,6,6,6,18,18,12,21,18,18,18,6,22,18,4,1,6,6,18,6,11,11,21,8,11,22,6,11,21,20,19,6,11,8,11,22,22,6,8,8,11,22,22,19,18,21,22,21,8,22,10,1,7,8,11,20,11,22,8,22,21,22,7,11,8,21,4,6,18,11,4,18,12,18,8,4,6,18,6,18,18,18,11,21,11,4,6,18,18,18,20,12,18,18,6,19,18,6,8,8,8,22,11,6,18,6,18,11,6,18,18,18,8,6,6,6,18,17,22,18,18,6,18,6,11,11,8,19,19,11,8,8,22,8,6,18,6,11,18,22,18,18,6,18,2,22,22,8,21,18,18,6,18,18,6,21,18,6,6,6,19,10,22,18,18,18,6,8,6,3,5,14,3,18,3,14,18,6,6,10,8,6,7,22,20,10,11,11,22,20,22,5,6,8,22,23,19,18,20,23,23,9,23,8,3,6,18,6,8,8,21,6,8,22,23,22,21,11,3,6,6,18,6,11,21,6,20,19,7,18,18,22,22,22,11,22,9,8,18,21,19,22,11,3,3,14,6,10,7,20,10,11,20,5,10,23,20,23,3,7,11,8,23,3,10,8,20,19,14,21,22,9,21,6,10,10,20,7,10,19,10,4,16,4,18,17,10,22,16,18,18,16,16,1,16,10,8,10,2,16,4,16,11,4,18,20,17,18,6,18,5,10,11,8,23,7,8,22,2,17,23,16,18,6,18,23,20,9,16,17,1,16,18,6,23,16,6,1,6,23,16,18,6,3,10,20,11,8,10,18,16,18,18,18,18,18,23,16,6,11,11,19,8,18,6,19,18,5,6,6,18,11,22,6,19,3,23,22,10,16,20,6,18,6,19,18,6,23,20,16,16,6,6,23,6,6,9,6,6,18,6,18,23,19,19,22,6,8,11,20,7,6,6,18,6,3,11,6,18,16,11,6,3,8,6,1,21,17,17,7,18,9,6,20,20,22,9,18,23,23,9,23,11,6,3,1,6,9,18,23,20,10,20,18,18,6,20,23,8,23,20,10,18,20,10,7,10,18,23,10,8,6,5,23,20,18,20,11,6,18,9,17,22,9,6,20,19,17,9,16,17,1,6,6,20,20,10,9,23,6,9,23,23,20,18,23,20,7,23,5,17,6,7,3,10,20,1,5,6,9,23,23,6,6,18,23,6,23,21,23,6,11,10,20,6,11,23,23,18,6,8,7,23,20,18,12,18,18,6,18,23,18,6,18,14,6,23,9,18,12,3,23,3,16,1,20,6,20,23,14,3,20,6,20,3,23,5,6,5,3,13,5,20,20,3,23,6,18,10,18,11,20,6,23,18,3,7,6,18,6,20,18,7,9,18,23,10,18,6,10,7,20,18,10,18,10,18,9,18,7,10,7,18,18,6,6,10,18,20,18,6,7,6,6,8,10,6,18,20,13,10,18,9,23,20,10,18,8,18,20,10,18,9,10,18,7,9,10,19,9,10,10,18,10,18,6,18,13,3,21,3,5,22,21,13,19,22,9,19,6,22,22,22,15,22,10,15,1,22,15,21,7,15,1,15,10,15,15,15,10,22,15,15,15,19,15,9]

private def conjugatorTable : Array (Fin 768) :=
  #[0,0,7,48,1,4,10,4,117,121,2,178,6,59,122,24,0,11,116,111,8,85,1,3,6,77,46,10,23,4,106,112,11,115,1,25,32,2,23,155,21,43,67,30,27,19,56,91,139,271,6,204,1,88,86,99,4,25,0,62,34,72,5,101,18,111,35,0,14,140,6,45,29,116,33,9,10,23,98,142,189,43,19,27,25,99,24,184,2,45,14,45,77,13,35,98,81,35,146,30,50,78,39,50,0,64,6,10,46,37,77,112,2,11,246,0,121,16,14,8,49,1,96,2,36,99,24,10,181,12,40,6,22,12,63,77,14,58,13,20,37,42,18,3,13,10,5,180,53,74,7,37,35,66,21,64,13,70,26,233,12,27,44,45,57,2,186,89,30,183,118,46,8,52,66,208,82,1,40,12,14,26,83,9,281,15,48,36,35,127,4,15,13,86,88,202,87,17,44,71,15,167,36,255,28,6,2,19,14,23,44,75,131,47,10,27,47,16,104,40,89,46,34,25,49,29,60,33,0,50,39,1,7,10,65,23,10,4,51,91,231,49,68,127,6,7,76,21,12,84,25,40,2,31,85,30,21,10,207,3,43,12,14,2,42,11,0,150,102,28,79,35,48,26,82,13,42,39,11,24,154,87,146,9,27,44,4,30,11,121,19,120,54,27,61,39,91,2,84,58,12,37,92,42,26,15,3,15,98,39,78,23,20,246,0,10,5,36,0,2,46,17,18,16,6,35,121,8,2,2,4,76,0,8,159,86,49,15,13,54,43,232,32,112,2,5,0,44,23,25,15,248,113,12,36,6,91,92,228,1,115,37,44,35,11,20,77,2,39,13,137,3,50,56,7,17,12,78,90,0,3,62,37,40,53,51,36,99,11,48,12,15,10,62,19,35,23,176,3,63,10,24,57,105,28,92,233,5,265,27,17,308,11,96,52,128,222,11,141,8,28,14,12,43,3,46,44,73,8,72,16,0,24,11,78,36,12,4,228,14,2,88,76,54,167,38,31,244,56,28,152,34,47,60,3,164,179,10,65,174,268,172,94,20,14,47,28,49,117,60,236,38,168,160,130,107,36,1,35,82,14,8,108,42,16,10,42,0,23,6,10,134,4,14,79,18,232,8,135,60,52,47,19,7,61,37,35,42,1,223,1,85,30,6,200,116,198,4,31,159,9,49,15,68,136,6,114,19,109,7,25,136,110,9,15,26,83,16,18,11,216,44,17,233,13,114,2,39,5,12,11,1,0,166,52,84,27,77,39,48,12,24,46,24,1,132,87,42,36,82,16,7,55,37,25,48,46,13,4,2,46,69,84,109,34,97,14,145,6,34,28,298,31,96,13,193,9,25,18,84,37,4,43,32,117,107,2,88,108,119,24,29,143,36,110,1,143,26,6,81,10,1,61,13,35,12,265,135,52,8,0,16,23,43,19,4,65,11,165,6,7,0,25,12,92,0,78,117,103,84,80,29,35,38,30,32,18,45,137,239,54,62,179,14,45,138,77,42,219,140,82,35,10,203,11,72,39,105,35,133,34,28,47,125,165,32,116,2,38,43,221,162,44,294,90,236,12,45,124,50,15,81,129,23,23,0,0,297,3,112,159,4,163,27,16,299,143,115,3,34,143,1,24,41,8,34,144,93,3,8,76,3,26,1,143,4,115,18,76,143,106,8,4,16,2,3,18,16,4,0,4,115,115,6,16,26,7,1,11,3,40,7,13,0,8,114,23,34]

def representativeRow (j : Fin 24) : Fin 768 := representativeTable[j.val]!
def labelRow (i : Fin 768) : Fin 24 := labelTable[i.val]!
def conjugatorRow (i : Fin 768) : Fin 768 := conjugatorTable[i.val]!

private def pointCheck (i : Fin 768) (x : Fin 16) : Prop :=
  finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
      (finFunctionFinEquiv.symm (certificate.rows i) x) =
    finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
      (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x)

private instance pointCheck_decidable (i : Fin 768) (x : Fin 16) :
    Decidable (pointCheck i x) := by
  unfold pointCheck
  infer_instance

/-- Each declaration checks exactly 96 retained rows against all 16 points. -/
private theorem points_block0 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block1 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block2 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block3 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block4 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block5 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block6 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block7 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_checked : ∀ (i : Fin 768) (x : Fin 16), pointCheck i x := by
  refine Fin.addCases (m := 384) (n := 384) ?_ ?_ <;>
    refine Fin.addCases (m := 192) (n := 192) ?_ ?_ <;>
      refine Fin.addCases (m := 96) (n := 96) ?_ ?_
  · exact points_block0
  · exact points_block1
  · exact points_block2
  · exact points_block3
  · exact points_block4
  · exact points_block5
  · exact points_block6
  · exact points_block7

/-- The selected conjugacy equation is checked in the faithful original
permutation image, using only the retained codes. -/
theorem conjugates_checked : ∀ (i : Fin 768) (x : Fin 16),
    finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
        (finFunctionFinEquiv.symm (certificate.rows i) x) =
      finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
        (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x) :=
  points_checked

/-- Conjugacy coverage is inside the original row group; the faithful
permutation action is used only to verify its equations. -/
def cover : FiniteConjugacyCover
    (fun i : Fin 768 => (⟨i⟩ : Source)) 24 :=
  certificate.rowConjugacyCoverOfPoints
    PrimitiveAffineSixteenFrameRow23TopCertificate.rows_injective
    PrimitiveAffineSixteenFrameRow23TopCertificate.previousRow
    PrimitiveAffineSixteenFrameRow23TopCertificate.previous_checked
    representativeRow labelRow conjugatorRow conjugates_checked

/-- The cover uses precisely the representatives in the retained normal
transition certificates. -/
theorem representative_eq (j : Fin 24) :
    (⟨cover.representative j⟩ : Source) =
      PrimitiveAffineSixteenFrameRow23TopCertificate.representative j := by
  change (⟨representativeRow j⟩ : Source) =
    PrimitiveAffineSixteenFrameRow23TopCertificate.representative j
  fin_cases j <;> rfl

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23ConjugacyCover

end

end

section

/-!
# Original-row conjugacy cover for selected sixteen-frame row 24

The selected witness uses the retained 768 original rows and historical
19 representative labels. Every conjugator is an index in those same rows.
The literal data were transcribed from the selected original-conjugacy
witness file; the pointwise equations below are the proof obligations.
No class-separation or centralizer-count theorem is used by this cover.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24ConjugacyCover

abbrev Source := PrimitiveAffineSixteenFrameRow24TopCertificate.Source
local instance sourceGroup : Group Source :=
  PrimitiveAffineSixteenFrameRow24TopCertificate.group

private abbrev certificate := PrimitiveAffineSixteenFrameRow24TopCertificate.certificate

private def representativeTable : Array (Fin 768) :=
  #[0,108,412,14,555,635,396,297,245,270,419,1,32,285,741,141,334,375,336]

private def labelTable : Array (Fin 19) :=
  #[0,11,9,6,6,12,11,17,12,9,10,9,11,10,3,8,17,9,8,3,9,12,18,13,6,15,11,15,6,15,17,13,12,15,15,12,9,10,18,9,10,9,13,10,10,10,18,15,9,10,10,10,8,15,9,8,8,13,15,13,15,10,9,10,17,10,8,8,13,8,6,1,9,10,9,15,15,10,13,11,18,9,18,16,13,9,10,18,12,17,11,14,17,12,10,6,7,9,12,13,15,8,11,15,12,3,13,16,1,11,13,18,9,18,11,14,10,12,11,11,11,18,12,15,6,10,10,15,6,9,10,15,13,6,9,10,10,18,10,9,9,15,17,15,18,6,9,9,16,9,10,10,13,9,10,15,11,16,13,11,11,18,10,9,12,9,9,9,17,9,9,9,10,10,6,15,12,14,10,10,10,17,6,5,12,1,6,10,15,18,13,6,17,15,12,7,15,12,16,18,14,11,12,10,13,9,10,9,15,9,10,10,16,11,9,9,9,1,12,10,5,6,12,16,9,6,16,6,9,8,6,15,7,10,15,7,9,9,10,9,17,11,10,11,14,8,9,16,17,13,14,16,14,16,6,9,9,16,13,13,10,18,11,18,10,16,12,10,9,9,9,10,13,16,13,10,17,11,18,15,14,8,17,13,8,13,18,13,9,9,9,15,10,8,1,10,3,7,7,10,10,10,17,9,12,18,12,10,13,17,9,10,16,17,14,12,8,16,12,16,7,7,18,18,7,7,9,17,11,16,16,11,7,11,16,14,18,16,18,9,10,7,17,9,16,18,16,18,18,9,16,16,10,11,18,9,17,16,13,17,10,9,8,10,10,17,13,11,9,2,14,8,9,9,11,17,16,12,16,2,17,6,10,9,10,9,9,9,13,16,9,10,14,10,9,10,6,17,15,13,9,14,9,17,14,14,11,14,18,16,6,13,2,9,10,13,9,9,14,10,9,9,18,9,10,17,10,10,12,9,14,9,17,14,9,18,9,16,16,16,6,17,10,9,10,15,7,9,9,9,9,15,6,7,6,17,13,12,18,16,18,18,9,15,9,10,10,10,10,7,13,10,7,12,9,7,18,7,6,10,9,11,9,15,14,9,18,12,10,13,13,17,14,13,18,1,7,12,17,3,14,7,11,10,14,18,18,17,9,12,9,12,10,10,10,14,6,10,9,17,9,14,14,16,18,16,16,10,17,10,9,9,14,9,13,18,16,10,12,6,18,7,17,16,11,10,6,18,11,9,6,11,10,10,9,4,10,6,6,12,9,9,11,10,12,10,10,6,18,9,10,11,9,15,18,16,10,10,6,14,9,11,17,17,16,17,12,13,9,11,10,8,17,9,15,6,10,6,11,14,15,15,6,12,12,10,14,11,10,10,16,13,18,15,10,10,13,14,13,5,12,6,18,15,15,18,9,13,10,10,9,9,8,6,10,5,10,11,9,9,16,12,10,10,17,10,10,10,9,13,9,13,15,14,1,6,10,14,5,14,7,1,16,14,10,12,13,14,11,12,6,10,10,7,9,15,16,14,9,12,13,15,11,9,14,17,9,17,10,9,14,10,11,9,17,6,16,8,10,8,16,17,4,1,17,12,9,10,10,9,9,10,8,17,15,9,11,11,1,15,6,12,6,10,11,10,12,1,14,8,17,12,16,18,12,13,4,10,13,15,7,14,14,11,3,1,5,14,6,14,8,6,11,9,15,14,10,14,9,9,10,15,14,6,6,14,10,4]

private def conjugatorTable : Array (Fin 768) :=
  #[0,0,6,37,113,20,145,30,5,3,5,241,70,21,0,19,31,75,4,8,24,2,77,42,46,37,3,31,95,39,28,3,0,74,10,8,28,66,22,94,12,123,11,15,212,25,73,54,66,26,278,6,58,105,118,11,20,38,7,16,22,54,100,16,7,306,32,37,6,9,10,1,18,97,12,51,11,20,54,47,98,147,13,9,37,16,72,5,38,21,37,81,53,247,98,7,39,146,29,8,78,16,178,30,16,2,7,30,0,9,15,3,64,1,13,29,29,7,54,41,2,21,98,61,24,13,270,9,122,61,3,4,61,44,70,48,32,140,36,102,99,0,17,29,47,33,116,126,25,4,23,82,13,5,57,17,42,21,4,139,224,20,14,63,10,206,30,208,57,65,114,7,259,53,15,15,1,23,124,175,208,15,55,5,131,3,114,301,2,159,9,28,8,55,197,36,60,6,15,55,80,10,43,163,2,179,188,68,90,36,333,35,87,206,17,199,76,4,4,121,2,75,133,3,21,21,55,38,46,22,11,21,42,108,38,46,54,56,79,32,12,112,30,133,57,0,287,14,10,25,33,83,42,8,1,2,125,95,40,23,133,46,36,97,86,36,60,51,23,33,0,128,5,2,20,205,48,33,2,20,47,42,95,69,5,0,28,10,153,119,137,28,280,18,13,22,33,0,4,37,81,115,13,307,62,39,78,4,36,39,190,220,40,33,9,185,23,118,59,1,9,7,134,12,35,12,85,76,39,38,47,56,11,43,0,186,0,50,85,74,84,22,115,91,19,80,89,74,10,93,44,49,130,11,9,108,45,135,76,3,1,180,12,288,28,11,72,113,121,5,39,1,352,221,147,0,20,47,4,1,37,5,94,289,271,364,186,157,17,98,105,67,11,34,104,123,0,43,6,1,8,40,82,4,13,22,202,34,118,69,72,21,0,124,214,81,40,15,107,0,128,110,29,301,189,54,71,114,17,120,41,11,2,76,112,26,1,24,41,11,12,16,385,134,64,1,26,10,156,53,207,53,30,20,53,71,107,113,56,7,49,8,187,5,45,118,38,41,102,5,106,76,10,3,34,2,7,1,2,52,280,17,43,25,78,41,76,61,232,57,73,42,20,124,24,6,8,33,97,10,37,6,15,127,56,41,33,47,67,146,27,23,18,8,100,25,39,139,135,22,286,10,21,42,14,10,43,65,46,2,57,346,35,320,31,15,54,31,56,9,95,19,36,12,19,228,48,30,4,132,20,35,344,249,109,0,91,171,35,15,319,269,8,40,207,10,83,6,102,178,132,379,202,3,54,23,89,106,82,19,29,411,51,35,13,9,11,189,139,160,60,14,60,37,97,3,63,13,141,31,23,13,36,22,99,140,54,134,187,137,29,116,34,47,99,384,33,36,131,9,73,40,53,79,8,50,98,35,7,104,113,117,84,51,33,0,135,62,243,19,138,86,116,9,20,19,113,290,60,112,62,39,43,5,15,8,62,60,8,70,3,5,5,15,27,139,121,8,146,25,81,279,131,15,384,36,28,1,344,41,70,24,61,9,38,18,279,1,69,39,17,39,381,334,29,14,34,8,229,3,39,50,13,25,5,39,133,224,68,138,31,17,7,14,14,306,116,124,23,33,23,34,84,61,185,112,200,7,113,2,23,13,6,6,80,34,4,80,19,130,14,0,16,34,4,22,1,3,25,4,57,115,69,189,26,7,235,59,222,35,73,102,2,26,22,6,243,3]

def representativeRow (j : Fin 19) : Fin 768 := representativeTable[j.val]!
def labelRow (i : Fin 768) : Fin 19 := labelTable[i.val]!
def conjugatorRow (i : Fin 768) : Fin 768 := conjugatorTable[i.val]!

private def pointCheck (i : Fin 768) (x : Fin 16) : Prop :=
  finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
      (finFunctionFinEquiv.symm (certificate.rows i) x) =
    finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
      (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x)

private instance pointCheck_decidable (i : Fin 768) (x : Fin 16) :
    Decidable (pointCheck i x) := by
  unfold pointCheck
  infer_instance

/-- Each declaration checks exactly 96 retained rows against all 16 points. -/
private theorem points_block0 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block1 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block2 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block3 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block4 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block5 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block6 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block7 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_checked : ∀ (i : Fin 768) (x : Fin 16), pointCheck i x := by
  refine Fin.addCases (m := 384) (n := 384) ?_ ?_ <;>
    refine Fin.addCases (m := 192) (n := 192) ?_ ?_ <;>
      refine Fin.addCases (m := 96) (n := 96) ?_ ?_
  · exact points_block0
  · exact points_block1
  · exact points_block2
  · exact points_block3
  · exact points_block4
  · exact points_block5
  · exact points_block6
  · exact points_block7

/-- The selected conjugacy equation is checked in the faithful original
permutation image, using only the retained codes. -/
theorem conjugates_checked : ∀ (i : Fin 768) (x : Fin 16),
    finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
        (finFunctionFinEquiv.symm (certificate.rows i) x) =
      finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
        (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x) :=
  points_checked

/-- Conjugacy coverage is inside the original row group; the faithful
permutation action is used only to verify its equations. -/
def cover : FiniteConjugacyCover
    (fun i : Fin 768 => (⟨i⟩ : Source)) 19 :=
  certificate.rowConjugacyCoverOfPoints
    PrimitiveAffineSixteenFrameRow24TopCertificate.rows_injective
    PrimitiveAffineSixteenFrameRow24TopCertificate.previousRow
    PrimitiveAffineSixteenFrameRow24TopCertificate.previous_checked
    representativeRow labelRow conjugatorRow conjugates_checked

/-- The cover uses precisely the representatives in the retained normal
transition certificates. -/
theorem representative_eq (j : Fin 19) :
    (⟨cover.representative j⟩ : Source) =
      PrimitiveAffineSixteenFrameRow24TopCertificate.representative j := by
  change (⟨representativeRow j⟩ : Source) =
    PrimitiveAffineSixteenFrameRow24TopCertificate.representative j
  fin_cases j <;> rfl

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24ConjugacyCover

end

end

section

/-!
# Original-row conjugacy cover for selected sixteen-frame row 25

The selected witness uses the retained 768 original rows and historical
24 representative labels. Every conjugator is an index in those same rows.
The literal data were transcribed from the selected original-conjugacy
witness file; the pointwise equations below are the proof obligations.
No class-separation or centralizer-count theorem is used by this cover.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25ConjugacyCover

abbrev Source := PrimitiveAffineSixteenFrameRow25TopCertificate.Source
local instance sourceGroup : Group Source :=
  PrimitiveAffineSixteenFrameRow25TopCertificate.group

private abbrev certificate := PrimitiveAffineSixteenFrameRow25TopCertificate.certificate

private def representativeTable : Array (Fin 768) :=
  #[0,5,285,37,389,96,116,245,576,537,507,17,182,38,317,625,453,355,578,517,289,459,76,34]

private def labelTable : Array (Fin 24) :=
  #[0,14,13,11,6,1,15,19,20,15,12,12,13,12,11,20,13,11,4,17,12,8,7,14,23,15,23,22,7,21,22,16,12,14,23,21,14,3,13,12,13,12,15,12,13,23,13,22,12,6,11,7,15,22,16,21,12,12,13,12,16,13,14,16,22,13,13,12,13,10,22,12,10,5,13,17,22,20,17,23,12,20,15,22,10,18,20,17,22,12,10,9,16,18,21,18,5,15,14,13,13,12,17,17,20,22,18,12,18,15,13,17,22,16,6,11,6,13,20,12,17,23,13,13,12,12,20,21,20,13,15,12,13,17,18,22,6,10,23,20,19,13,13,12,13,17,12,22,12,10,20,23,23,9,21,19,20,12,20,16,11,13,12,21,12,13,18,13,20,15,12,12,13,22,14,22,20,6,20,19,15,2,12,13,12,13,14,13,12,12,20,13,7,8,6,16,20,19,13,13,12,13,19,12,15,12,12,13,14,22,19,13,16,12,13,22,15,23,14,11,12,13,17,16,12,14,20,13,7,2,22,21,18,21,8,23,6,20,20,13,13,13,19,12,2,7,13,22,18,12,20,21,13,22,7,14,15,15,22,20,2,12,13,12,13,16,13,13,12,12,19,20,16,14,13,22,21,23,20,13,13,12,22,12,14,2,12,13,18,20,22,14,22,13,22,14,13,3,19,6,12,13,22,20,16,3,12,20,17,13,15,18,6,12,13,12,23,14,13,22,12,18,15,13,19,21,16,3,12,13,20,13,23,12,22,13,15,18,16,22,22,6,13,18,13,12,21,22,23,13,13,13,8,13,19,17,20,18,13,19,13,22,13,12,12,14,20,13,21,12,13,23,22,14,12,16,13,12,15,12,13,22,14,11,17,14,20,13,20,4,16,12,18,23,15,9,10,12,21,13,18,22,12,12,13,13,21,13,23,9,11,22,22,12,12,13,12,13,20,11,22,22,6,20,15,12,13,12,19,12,13,12,18,23,21,1,12,13,12,15,12,13,21,12,20,21,13,13,17,18,13,12,22,16,19,20,13,22,20,21,12,13,23,12,12,13,10,12,21,17,19,17,16,21,12,12,13,15,12,20,11,13,14,19,1,22,20,18,21,23,17,15,16,7,8,7,12,10,13,9,22,12,12,13,21,22,20,10,13,12,14,13,18,17,13,19,13,19,12,12,13,20,17,13,15,17,10,12,12,20,13,13,12,20,12,7,10,9,12,10,13,1,23,21,19,21,12,20,22,10,12,13,20,13,19,12,20,19,4,11,10,18,13,17,14,12,7,21,17,12,13,19,20,10,12,12,8,23,18,13,17,7,13,7,12,12,12,13,12,19,15,21,12,13,12,13,18,8,12,10,23,16,13,12,13,12,12,22,7,16,15,23,15,23,23,15,18,21,15,2,21,12,13,12,13,15,12,18,15,23,16,23,12,12,23,21,12,13,15,23,21,18,18,15,7,12,10,23,13,12,23,23,15,18,18,21,12,13,21,8,12,13,23,23,7,15,12,15,18,23,18,21,18,21,23,9,21,15,23,22,21,15,7,23,2,21,9,13,2,21,18,16,7,13,12,13,18,21,23,9,8,13,7,2,13,15,12,18,23,1,7,8,9,2,7,8,2,18,18,10,7,15,7,8,15,1,23,7,2,9,23,23,18,21,18,15,10,23,21,18,23,18,21,18,9,21,21,18,21,18,5,5,23,15,10,15,15,18,18,21,18,10,5,10,5,10,15,15]

private def conjugatorTable : Array (Fin 768) :=
  #[0,25,616,29,7,0,7,6,26,21,221,19,643,62,3,40,434,0,1,52,81,29,7,21,11,1,2,173,14,1,62,183,25,175,0,21,63,0,0,246,2,166,5,438,424,3,3,99,88,1,46,27,8,65,65,5,436,70,439,9,174,394,7,6,38,227,19,135,6,35,112,247,55,1,230,174,0,21,17,59,287,5,54,3,11,33,10,65,26,255,2,62,14,58,54,57,0,15,3,84,1,151,66,6,174,6,9,97,18,22,397,51,1,1,24,8,0,161,63,353,53,4,12,613,163,26,175,28,19,11,153,360,7,24,50,7,6,23,16,36,25,43,477,34,406,62,42,24,83,9,34,57,13,65,15,26,6,152,62,8,1,129,104,78,110,393,14,13,52,51,206,33,392,19,1,20,173,21,1,174,13,6,0,89,236,97,5,200,76,3,99,98,1,25,20,20,65,65,20,85,210,64,183,159,3,22,1,222,6,195,5,92,49,8,59,4,60,58,19,13,224,237,4,3,7,24,102,29,4,25,14,7,16,75,46,12,3,11,178,68,82,33,62,36,26,0,23,49,2,205,108,53,17,17,8,51,32,26,5,4,1,167,153,20,87,5,5,42,85,194,1,2,25,53,8,25,23,55,3,21,9,24,10,216,174,0,5,207,161,0,106,17,61,183,2,66,618,4,19,19,405,246,21,64,13,3,28,17,15,54,73,3,62,447,4,323,17,0,229,64,138,4,23,239,14,51,7,13,89,45,7,27,115,21,11,88,27,13,62,187,47,5,462,49,16,64,77,178,42,262,52,26,6,83,21,0,51,12,149,8,74,34,56,147,82,62,20,46,69,74,53,37,102,52,52,26,58,102,69,211,433,67,15,7,20,65,79,204,15,0,63,71,153,1,2,24,57,14,59,66,60,50,50,23,152,212,19,71,7,6,21,71,36,187,92,147,128,103,24,5,70,33,65,48,57,101,191,77,28,18,148,212,79,5,114,2,59,425,87,9,145,150,20,47,9,3,77,76,175,73,187,30,57,0,22,69,447,55,100,0,2,81,21,60,150,25,16,31,8,3,7,19,29,13,49,17,99,14,13,101,25,62,69,20,4,18,35,10,25,39,5,6,22,46,8,34,161,93,22,1,22,67,79,155,118,9,14,0,69,10,4,51,54,63,67,13,188,0,38,232,30,60,25,31,24,69,29,46,43,18,32,55,6,53,204,26,54,0,149,39,206,9,129,6,3,65,99,49,16,8,12,224,23,198,49,57,32,63,6,6,40,38,182,7,20,55,12,93,1,129,180,66,33,4,40,239,0,10,0,184,21,43,134,25,11,186,96,15,29,29,12,45,27,186,53,102,11,1,32,15,46,21,65,68,157,178,370,32,3,19,39,51,18,27,20,58,32,11,16,24,37,54,199,100,261,0,58,23,11,66,66,8,4,188,76,2,98,185,10,52,62,5,6,49,13,16,1,78,399,155,85,23,50,69,24,17,15,255,43,23,156,178,56,6,2,4,51,38,22,28,15,12,1,57,25,4,4,25,38,72,29,79,45,29,8,10,19,125,13,39,43,28,38,28,56,73,119,24,65,15,7,96,10,7,101,33,117,56,43,34,23,13,22,3,11,28,4,40,39,5,24,29,6,3,82,11,53,9,14,5,69,24,51,42,8,52,10,15,129,7,93,27,16,21,20,56,46,52,38,26,2,6,117,43,38,119,40,25,82,52,29,22,10,6,9,24,161,56]

def representativeRow (j : Fin 24) : Fin 768 := representativeTable[j.val]!
def labelRow (i : Fin 768) : Fin 24 := labelTable[i.val]!
def conjugatorRow (i : Fin 768) : Fin 768 := conjugatorTable[i.val]!

private def pointCheck (i : Fin 768) (x : Fin 16) : Prop :=
  finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
      (finFunctionFinEquiv.symm (certificate.rows i) x) =
    finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
      (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x)

private instance pointCheck_decidable (i : Fin 768) (x : Fin 16) :
    Decidable (pointCheck i x) := by
  unfold pointCheck
  infer_instance

/-- Each declaration checks exactly 96 retained rows against all 16 points. -/
private theorem points_block0 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block1 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block2 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block3 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block4 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block5 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block6 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block7 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_checked : ∀ (i : Fin 768) (x : Fin 16), pointCheck i x := by
  refine Fin.addCases (m := 384) (n := 384) ?_ ?_ <;>
    refine Fin.addCases (m := 192) (n := 192) ?_ ?_ <;>
      refine Fin.addCases (m := 96) (n := 96) ?_ ?_
  · exact points_block0
  · exact points_block1
  · exact points_block2
  · exact points_block3
  · exact points_block4
  · exact points_block5
  · exact points_block6
  · exact points_block7

/-- The selected conjugacy equation is checked in the faithful original
permutation image, using only the retained codes. -/
theorem conjugates_checked : ∀ (i : Fin 768) (x : Fin 16),
    finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
        (finFunctionFinEquiv.symm (certificate.rows i) x) =
      finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
        (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x) :=
  points_checked

/-- Conjugacy coverage is inside the original row group; the faithful
permutation action is used only to verify its equations. -/
def cover : FiniteConjugacyCover
    (fun i : Fin 768 => (⟨i⟩ : Source)) 24 :=
  certificate.rowConjugacyCoverOfPoints
    PrimitiveAffineSixteenFrameRow25TopCertificate.rows_injective
    PrimitiveAffineSixteenFrameRow25TopCertificate.previousRow
    PrimitiveAffineSixteenFrameRow25TopCertificate.previous_checked
    representativeRow labelRow conjugatorRow conjugates_checked

/-- The cover uses precisely the representatives in the retained normal
transition certificates. -/
theorem representative_eq (j : Fin 24) :
    (⟨cover.representative j⟩ : Source) =
      PrimitiveAffineSixteenFrameRow25TopCertificate.representative j := by
  change (⟨representativeRow j⟩ : Source) =
    PrimitiveAffineSixteenFrameRow25TopCertificate.representative j
  fin_cases j <;> rfl

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25ConjugacyCover

end

end

section

/-!
# Original-row conjugacy cover for selected sixteen-frame row 26

The selected witness uses the retained 768 original rows and historical
19 representative labels. Every conjugator is an index in those same rows.
The literal data were transcribed from the selected original-conjugacy
witness file; the pointwise equations below are the proof obligations.
No class-separation or centralizer-count theorem is used by this cover.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26ConjugacyCover

abbrev Source := PrimitiveAffineSixteenFrameRow26TopCertificate.Source
local instance sourceGroup : Group Source :=
  PrimitiveAffineSixteenFrameRow26TopCertificate.group

private abbrev certificate := PrimitiveAffineSixteenFrameRow26TopCertificate.certificate

private def representativeTable : Array (Fin 768) :=
  #[0,5,185,38,765,698,601,724,511,762,651,416,294,609,502,717,274,567,191]

private def labelTable : Array (Fin 19) :=
  #[0,11,10,6,6,1,13,14,17,13,9,10,10,14,10,8,17,10,8,1,11,9,6,8,11,16,12,15,17,8,17,15,12,9,11,15,17,11,3,10,10,16,10,9,12,10,10,9,16,15,15,10,9,10,17,9,8,8,8,12,17,12,17,10,9,9,15,10,8,12,9,8,6,11,15,10,9,9,9,6,15,9,6,2,10,11,16,18,9,11,16,9,17,18,12,9,13,17,6,11,17,13,15,10,8,8,9,14,12,17,6,11,12,2,14,12,18,11,10,9,9,11,11,17,11,10,11,14,10,11,15,14,6,6,9,18,10,10,16,12,9,10,16,9,9,18,17,6,10,18,10,10,12,10,9,9,16,11,18,8,12,15,12,9,11,11,15,6,10,13,9,10,17,10,9,6,16,15,9,9,10,17,5,13,9,2,6,15,9,6,2,18,16,12,17,13,17,12,18,9,14,14,6,9,10,12,9,17,9,10,18,12,11,10,10,12,10,5,13,14,10,9,12,6,18,9,6,15,11,6,18,17,13,13,2,9,9,15,9,10,11,9,10,10,9,15,10,6,7,6,14,15,18,9,10,10,17,7,13,10,7,7,13,9,10,10,11,15,13,9,12,12,10,16,16,10,17,11,6,10,16,9,15,16,12,18,13,16,6,9,10,15,12,9,12,15,9,8,15,17,14,6,13,7,16,18,6,18,17,13,10,10,9,2,1,18,10,9,15,16,12,10,13,10,1,9,17,15,7,18,12,8,11,15,7,18,7,18,16,13,18,2,9,9,9,10,17,14,6,18,16,15,16,18,10,10,11,18,9,18,16,17,11,8,2,9,15,12,8,2,9,11,16,11,10,16,15,16,6,9,13,12,9,9,11,9,9,10,15,16,11,11,14,16,7,6,11,9,12,15,8,16,10,9,9,18,10,13,9,9,10,11,9,16,14,10,11,11,17,10,6,1,18,13,15,12,15,16,10,9,16,9,13,17,8,16,15,9,10,12,9,11,7,17,9,10,9,7,13,14,16,12,15,8,9,9,14,10,14,9,7,13,16,7,18,7,11,13,10,9,13,10,7,10,13,10,9,11,16,13,9,12,2,13,10,16,6,11,18,9,10,10,18,9,16,15,9,16,10,15,10,11,14,6,9,13,10,9,12,9,17,8,10,15,10,10,12,7,17,18,10,15,16,18,18,10,10,13,10,17,9,6,10,12,18,13,12,13,16,9,12,13,8,9,14,10,9,15,10,16,18,7,10,11,10,9,18,9,15,17,10,9,10,7,17,10,5,17,15,14,12,12,8,10,18,9,17,9,10,7,16,7,17,10,9,17,9,17,14,6,9,10,14,12,8,14,10,15,17,14,10,6,3,6,10,16,14,8,9,13,11,10,10,18,16,12,6,10,14,18,12,9,10,10,10,15,14,15,9,10,13,9,18,12,13,17,10,10,9,7,14,9,18,6,17,13,10,13,14,18,6,10,7,6,10,14,18,10,9,9,10,9,11,14,16,13,13,13,13,14,18,10,13,17,9,6,9,17,9,17,6,7,14,14,14,9,18,11,3,5,9,9,14,9,10,6,14,16,5,2,17,9,15,9,13,14,10,10,10,13,5,14,6,14,13,18,3,15,16,2,12,9,9,10,7,18,14,10,9,16,1,10,14,10,6,15,11,9,13,12,12,14,11,10,14,10,10,14,9,16,10,6,6,17,9,9,11,14,9,6,4,4,9,14,18,4,6,14]

private def conjugatorTable : Array (Fin 768) :=
  #[0,157,31,48,2,0,31,121,26,35,168,85,166,118,108,5,6,232,22,35,48,80,51,2,23,14,34,33,73,9,43,42,134,157,26,41,57,11,0,38,55,18,64,94,38,113,107,86,16,63,56,148,48,197,27,284,8,10,12,64,96,39,15,242,26,37,96,90,30,96,35,26,85,49,128,11,85,24,121,50,6,36,24,3,41,27,189,4,234,15,13,84,175,67,43,289,2,11,43,1,88,45,10,245,13,6,125,29,7,31,52,21,97,7,16,6,26,41,72,34,116,7,121,106,79,115,5,86,42,22,11,34,6,14,431,16,47,134,51,15,137,88,22,120,262,59,9,98,53,23,3,390,57,56,207,60,58,2,76,14,1,88,25,266,75,3,2,25,29,9,141,96,19,223,108,86,1,25,174,126,252,40,6,30,7,0,5,37,69,139,15,0,7,11,34,63,33,27,6,32,38,21,53,220,39,3,9,89,57,145,65,40,24,14,89,108,101,2,108,35,151,20,10,38,30,130,22,119,34,9,60,176,51,11,6,38,331,15,175,37,38,113,198,102,30,45,116,11,6,33,8,48,18,29,224,44,48,45,48,16,25,54,23,253,30,24,97,27,29,115,5,23,40,23,0,77,3,85,28,57,97,103,105,17,4,8,21,21,39,81,2,38,17,65,0,30,156,19,5,28,13,41,59,10,12,42,89,11,42,27,83,6,28,4,2,17,84,102,39,5,33,144,1,97,9,15,29,49,30,2,26,25,57,32,27,194,19,32,6,26,89,1,155,254,114,157,54,33,10,12,66,130,4,58,132,152,90,22,10,62,71,13,43,18,8,55,9,12,7,25,71,20,10,25,60,26,23,31,118,42,10,24,150,11,139,178,61,86,34,25,96,6,4,59,8,94,13,75,45,12,27,19,259,160,5,29,139,15,46,270,266,73,51,29,17,43,0,61,30,130,35,11,61,13,81,90,31,73,8,250,3,118,8,20,4,88,29,4,79,62,72,132,7,117,3,48,87,91,38,31,2,85,17,3,104,1,22,50,20,99,26,42,44,1,39,12,33,25,61,117,40,26,17,258,36,10,63,56,11,55,43,65,14,39,209,27,7,60,106,47,138,196,3,70,36,13,76,20,23,3,73,39,0,26,21,5,19,198,9,54,32,0,81,132,22,32,42,28,70,108,99,36,40,128,79,92,45,147,387,10,8,21,141,79,70,6,28,148,45,23,22,12,1,17,117,155,78,4,206,135,24,24,142,9,269,49,19,259,1,25,292,96,7,5,37,69,9,0,7,11,140,8,46,54,105,127,8,101,20,15,30,4,23,167,237,56,90,4,2,34,22,164,45,132,45,44,51,19,2,14,87,0,3,42,4,39,30,95,13,0,16,65,70,207,64,13,1,5,24,10,30,40,80,13,25,108,23,8,154,165,14,166,21,2,16,1,63,98,135,2,5,97,47,40,5,7,15,54,3,135,56,0,57,13,46,7,88,137,83,356,27,33,28,12,8,20,3,56,46,75,40,71,22,39,27,49,56,82,25,7,160,3,48,26,9,31,37,192,14,1,14,12,36,151,74,27,40,35,0,27,101,89,71,53,4,87,261,238,204,17,10,46,20,1,57,25,4,0,9,26,107,224,95,28,0,1,42,21,6,37,4,76,51,59,15,47,59,19,89,41,49,27,10,17,10,147,1,63,73,32,12,73,75,35,16,258,4,73,2,3,6,1,0,59,5,0,173,6]

def representativeRow (j : Fin 19) : Fin 768 := representativeTable[j.val]!
def labelRow (i : Fin 768) : Fin 19 := labelTable[i.val]!
def conjugatorRow (i : Fin 768) : Fin 768 := conjugatorTable[i.val]!

private def pointCheck (i : Fin 768) (x : Fin 16) : Prop :=
  finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
      (finFunctionFinEquiv.symm (certificate.rows i) x) =
    finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
      (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x)

private instance pointCheck_decidable (i : Fin 768) (x : Fin 16) :
    Decidable (pointCheck i x) := by
  unfold pointCheck
  infer_instance

/-- Each declaration checks exactly 96 retained rows against all 16 points. -/
private theorem points_block0 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block1 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block2 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block3 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).castAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block4 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block5 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).castAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block6 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.castAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block7 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck (((i.natAdd 96).natAdd 192).natAdd 384) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_checked : ∀ (i : Fin 768) (x : Fin 16), pointCheck i x := by
  refine Fin.addCases (m := 384) (n := 384) ?_ ?_ <;>
    refine Fin.addCases (m := 192) (n := 192) ?_ ?_ <;>
      refine Fin.addCases (m := 96) (n := 96) ?_ ?_
  · exact points_block0
  · exact points_block1
  · exact points_block2
  · exact points_block3
  · exact points_block4
  · exact points_block5
  · exact points_block6
  · exact points_block7

/-- The selected conjugacy equation is checked in the faithful original
permutation image, using only the retained codes. -/
theorem conjugates_checked : ∀ (i : Fin 768) (x : Fin 16),
    finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
        (finFunctionFinEquiv.symm (certificate.rows i) x) =
      finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
        (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x) :=
  points_checked

/-- Conjugacy coverage is inside the original row group; the faithful
permutation action is used only to verify its equations. -/
def cover : FiniteConjugacyCover
    (fun i : Fin 768 => (⟨i⟩ : Source)) 19 :=
  certificate.rowConjugacyCoverOfPoints
    PrimitiveAffineSixteenFrameRow26TopCertificate.rows_injective
    PrimitiveAffineSixteenFrameRow26TopCertificate.previousRow
    PrimitiveAffineSixteenFrameRow26TopCertificate.previous_checked
    representativeRow labelRow conjugatorRow conjugates_checked

/-- The cover uses precisely the representatives in the retained normal
transition certificates. -/
theorem representative_eq (j : Fin 19) :
    (⟨cover.representative j⟩ : Source) =
      PrimitiveAffineSixteenFrameRow26TopCertificate.representative j := by
  change (⟨representativeRow j⟩ : Source) =
    PrimitiveAffineSixteenFrameRow26TopCertificate.representative j
  fin_cases j <;> rfl

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26ConjugacyCover

end

end

section

/-!
# Original-row conjugacy cover for selected sixteen-frame row 27

The selected witness uses the retained 1536 original rows and historical
33 representative labels. Every conjugator is an index in those same rows.
The literal data were transcribed from the selected original-conjugacy
witness file; the pointwise equations below are the proof obligations.
No class-separation or centralizer-count theorem is used by this cover.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27ConjugacyCover

abbrev Source := PrimitiveAffineSixteenFrameRow27TopCertificate.Source
local instance sourceGroup : Group Source :=
  PrimitiveAffineSixteenFrameRow27TopCertificate.group

private abbrev certificate := PrimitiveAffineSixteenFrameRow27TopCertificate.certificate

private def representativeTable : Array (Fin 1536) :=
  #[0,228,816,538,827,664,1085,1,121,993,863,1011,1218,629,1534,1141,1494,117,487,433,24,1075,1000,1074,144,1338,414,621,583,39,1252,510,1110]

private def labelTable : Array (Fin 33) :=
  #[0,7,27,4,4,28,7,10,28,6,27,27,27,4,10,27,8,31,28,31,8,31,31,8,20,6,6,6,27,28,31,6,27,27,28,12,27,27,6,29,11,11,8,31,27,27,11,31,12,29,8,11,11,29,11,8,29,6,24,24,24,6,11,8,24,6,6,11,8,28,28,11,24,6,6,6,27,31,27,11,28,8,26,16,17,16,26,6,6,20,8,29,32,32,8,6,6,32,11,11,17,16,27,6,29,8,8,27,26,16,16,26,8,32,29,32,11,17,16,29,26,8,32,32,29,8,29,32,8,26,6,6,6,24,32,32,6,24,32,32,11,8,32,6,24,20,24,6,11,17,32,8,16,32,32,8,11,29,6,20,6,8,11,24,6,6,6,32,8,8,28,8,11,29,18,26,26,26,16,11,11,26,29,1,26,26,26,18,24,24,6,28,11,8,11,32,24,24,8,32,26,26,6,6,24,11,32,29,29,8,6,11,26,12,8,26,26,6,6,24,11,29,11,6,18,26,26,26,1,26,26,28,11,11,8,32,26,26,11,29,32,26,26,12,26,11,29,18,26,26,1,28,8,11,11,29,26,26,11,28,11,8,11,28,11,11,26,26,26,6,8,11,26,6,8,11,32,29,8,26,6,6,26,8,29,26,11,8,32,29,11,26,6,24,29,29,6,20,26,8,29,32,26,26,32,26,8,29,29,32,11,11,6,6,29,29,8,11,32,6,24,6,8,26,6,6,24,8,32,11,6,7,31,28,31,7,32,32,19,18,18,18,26,29,32,18,26,26,28,31,8,29,18,26,7,32,29,8,27,3,3,5,26,32,29,3,27,18,18,18,19,6,6,31,31,30,11,6,6,31,8,18,18,24,20,6,31,8,11,32,3,26,32,5,18,24,24,6,28,8,29,20,24,11,29,32,18,26,26,31,32,26,32,3,26,26,26,18,6,11,8,26,7,19,18,18,18,28,18,27,5,3,3,19,7,30,31,31,8,31,11,3,5,26,26,28,8,8,11,29,26,18,26,31,18,3,26,18,31,8,26,19,18,18,18,27,3,5,7,31,30,31,11,3,5,28,11,18,18,26,3,31,8,7,31,31,28,18,31,7,28,31,31,4,26,30,4,26,31,30,8,8,4,26,26,18,31,8,18,30,31,11,31,4,26,8,11,26,3,31,8,11,18,5,8,31,11,8,11,31,26,26,8,11,29,32,11,26,3,26,26,18,31,11,29,26,18,5,18,26,26,3,31,8,32,26,26,31,28,8,26,32,26,11,11,8,29,3,26,24,20,6,26,18,28,10,10,7,10,29,9,10,10,28,18,22,23,25,23,18,10,7,29,29,22,18,18,26,32,10,28,9,10,32,25,18,29,29,10,10,9,29,8,11,6,27,27,27,5,11,11,27,3,10,10,29,11,27,1,13,27,27,27,27,6,25,23,22,10,26,10,31,23,25,6,6,9,28,31,27,18,11,27,23,6,26,10,30,6,6,30,8,27,1,5,7,11,3,27,18,18,18,22,30,18,18,6,31,10,29,29,8,23,18,26,32,10,9,10,29,32,8,27,1,29,32,27,25,6,29,29,10,9,18,25,22,23,18,10,7,22,18,10,10,25,18,29,6,27,27,27,3,10,27,22,25,10,7,10,31,23,25,9,31,23,10,30,30,10,27,1,7,27,22,10,30,31,8,10,23,18,18,9,18,27,3,1,27,25,28,28,1,29,23,25,22,10,25,27,27,27,6,10,10,9,31,10,30,27,27,3,1,10,30,31,23,18,10,22,27,3,27,7,28,1,28,9,10,10,30,27,10,23,7,28,28,10,9,10,23,7,27,4,10,31,30,2,4,23,10,30,25,10,9,27,2,31,4,27,10,30,28,25,27,31,10,31,30,9,4,2,28,31,30,4,27,1,3,27,10,28,5,25,27,27,10,30,9,30,18,31,30,31,10,27,3,23,5,10,25,18,27,23,18,18,18,27,31,30,18,18,26,9,10,18,31,10,32,11,23,27,18,18,8,28,31,31,18,18,31,18,30,7,27,7,32,29,32,29,30,31,18,18,18,31,31,18,31,18,19,22,32,9,32,28,18,21,25,18,31,9,7,18,10,32,9,31,22,21,7,19,29,32,32,18,32,32,29,32,7,6,6,6,6,29,32,11,8,6,27,29,9,18,32,29,8,6,27,8,26,15,15,15,15,15,27,26,6,6,6,31,6,30,26,26,9,7,31,6,21,30,6,31,9,26,10,15,27,27,6,22,21,7,19,22,26,10,32,8,6,27,11,32,32,15,27,6,26,25,26,29,31,18,28,9,32,29,7,7,10,32,27,9,9,15,6,7,32,32,29,8,18,18,18,18,22,32,32,9,18,21,10,31,32,10,18,21,7,32,32,6,6,6,27,29,32,6,27,29,29,6,27,30,7,23,21,31,9,10,22,7,19,22,10,32,6,27,32,32,27,9,25,9,29,9,10,18,22,18,7,32,32,6,27,15,21,29,32,22,32,32,31,32,18,21,29,6,6,7,6,6,10,6,28,7,10,29,27,32,6,31,9,9,29,18,21,22,32,23,27,27,15,6,10,9,27,31,30,31,10,28,10,6,31,9,18,15,31,9,31,31,28,10,6,31,18,31,9,27,27,18,27,6,28,9,18,6,10,27,27,27,6,15,28,10,18,6,6,30,7,31,19,7,32,27,6,27,32,19,6,7,7,31,10,32,29,18,32,6,29,18,25,31,31,32,10,29,6,12,27,27,27,18,11,8,11,8,27,27,18,11,30,27,11,30,18,27,27,10,10,7,27,27,10,27,10,29,27,30,27,18,18,30,30,18,27,7,29,27,18,31,18,27,18,8,31,18,27,27,9,29,28,23,22,25,22,27,25,29,27,10,7,10,9,10,6,27,29,27,10,6,23,29,32,22,29,32,29,7,6,6,29,26,26,26,26,26,13,26,13,26,26,26,6,9,26,8,26,6,30,31,10,26,6,11,10,31,30,30,26,10,26,6,28,6,27,10,32,25,29,13,26,27,11,27,10,23,32,26,26,7,10,10,10,11,11,8,11,8,27,18,18,7,29,10,11,27,18,27,9,29,11,18,18,29,11,11,8,29,29,23,6,32,6,29,11,31,11,30,30,30,31,11,29,22,8,10,8,10,6,26,10,29,8,29,29,10,6,6,6,6,6,10,6,29,32,32,10,26,6,31,26,30,11,30,31,10,26,8,28,27,26,26,31,30,30,31,28,26,30,25,9,31,30,11,9,11,11,17,16,16,16,18,18,18,18,18,8,17,27,16,18,8,17,27,18,11,8,27,17,16,16,27,7,9,27,17,16,27,27,27,17,27,16,16,18,16,9,19,16,21,16,9,7,16,21,9,18,26,18,26,26,26,26,26,17,16,18,9,8,8,11,7,16,9,8,8,16,8,8,11,8,8,11,17,18,14,18,18,12,14,18,14,14,14,14]

private def conjugatorTable : Array (Fin 1536) :=
  #[0,0,303,86,38,8,4,101,2,103,429,228,285,16,85,153,38,191,27,224,39,108,90,16,0,86,38,88,460,11,220,110,244,456,21,8,240,246,46,0,132,23,217,190,124,139,161,371,2,16,134,58,133,5,75,79,1,71,9,2,13,96,9,105,11,201,149,24,92,10,28,74,25,217,200,210,237,192,119,55,22,24,46,15,1,16,3,51,42,1,9,97,48,84,166,16,94,35,62,155,2,36,115,116,93,87,223,304,19,5,87,31,2,78,42,15,59,0,38,40,6,0,114,87,18,8,60,52,23,45,122,55,156,4,20,67,155,10,49,95,26,41,68,23,0,4,15,109,73,3,36,91,17,45,153,40,25,64,53,3,87,106,27,3,95,48,99,85,103,88,15,59,92,38,3,23,55,148,40,39,127,105,15,2,133,184,24,6,18,14,31,5,46,73,79,118,8,7,25,109,4,144,209,50,29,41,100,104,4,95,67,56,99,21,133,54,59,105,40,19,105,3,54,98,31,258,34,47,0,9,108,1,34,19,11,86,61,66,43,105,44,380,80,10,73,47,41,12,122,124,8,173,52,14,84,47,195,56,83,82,78,21,37,35,103,87,347,397,44,148,155,166,100,81,77,44,50,6,54,178,62,161,14,13,19,97,6,29,51,7,95,346,138,26,72,14,54,12,147,32,46,37,205,25,107,53,67,17,80,103,45,90,139,123,43,34,46,31,116,63,12,108,42,89,41,52,6,75,83,71,20,2,128,36,129,20,34,80,1,15,36,44,106,88,5,38,94,40,42,265,58,87,13,62,49,106,107,1,3,19,11,13,145,40,44,10,6,5,1,16,2,164,66,57,130,17,40,61,100,131,27,42,40,21,6,73,113,31,106,105,17,146,41,3,18,1,17,9,18,74,13,14,5,42,207,17,24,41,16,264,19,161,79,18,0,200,13,17,75,16,26,58,8,8,147,75,73,17,25,31,18,6,4,0,111,7,24,60,10,51,80,7,15,88,65,582,33,76,17,106,87,9,194,158,165,14,74,7,59,28,26,5,33,201,11,12,25,12,57,25,339,69,118,16,7,336,7,2,86,91,21,73,68,24,54,10,175,0,32,9,84,228,13,183,78,36,357,84,3,84,55,161,15,177,15,96,12,70,87,175,0,38,229,35,37,71,193,35,26,31,151,1,186,6,4,2,86,22,36,431,85,83,30,15,145,121,88,36,0,95,27,56,72,5,79,38,66,19,76,1,92,9,9,3,38,138,7,23,97,62,123,88,39,35,107,143,78,2,64,16,7,27,86,68,20,215,49,10,153,8,67,3,13,0,30,23,127,41,56,4,14,51,217,223,18,202,144,98,18,108,37,10,7,47,22,37,95,20,12,10,150,9,100,52,12,4,24,15,4,4,67,0,12,19,17,45,121,64,12,0,14,40,1,5,6,9,2,3,68,18,51,49,130,129,35,65,4,43,114,17,98,18,18,57,147,90,20,5,26,74,18,7,144,11,0,150,3,5,16,14,43,97,83,38,41,142,25,153,1,103,150,69,7,64,42,43,176,51,32,36,16,85,13,10,102,46,7,15,83,37,23,259,29,153,17,91,53,48,111,21,6,164,48,230,125,65,2,3,75,48,74,3,6,27,9,2,30,291,69,20,59,57,291,52,24,8,1,582,4,66,13,67,9,37,45,338,68,12,191,16,321,27,21,74,25,13,4,56,11,7,591,3,35,23,6,21,21,56,57,32,10,19,54,23,143,21,71,336,186,2,22,21,38,174,30,5,185,36,40,11,15,142,143,344,22,111,64,370,231,192,87,433,1,64,177,49,112,27,270,8,27,522,39,113,111,15,0,90,122,128,35,90,190,7,111,1,112,0,36,263,82,205,8,44,155,233,4,39,11,5,5,83,231,40,1,33,27,8,97,166,397,1,1,76,38,435,90,25,16,58,71,92,230,0,73,1,4,5,267,5,26,164,54,32,132,10,86,8,173,28,131,142,59,224,143,430,2,42,68,10,30,141,20,15,64,338,1,162,151,7,54,51,28,68,23,75,69,31,77,4,48,77,299,70,56,35,29,104,258,7,5,27,35,9,432,8,1,16,23,483,2,11,322,82,25,20,101,55,7,50,9,51,14,1,286,72,30,25,29,112,33,76,44,292,75,22,13,6,15,58,67,49,182,60,73,14,228,202,101,30,5,1,4,10,18,98,12,97,56,113,335,207,21,179,43,1,432,6,92,2,59,14,174,0,5,81,3,43,42,7,0,10,442,10,35,81,35,77,213,2,96,0,7,53,8,41,39,171,86,17,21,84,148,51,5,74,116,113,115,34,69,37,82,113,9,142,231,12,32,155,5,49,114,240,124,1,10,2,15,300,8,229,259,11,173,150,21,22,108,62,144,82,145,147,32,71,59,165,29,33,111,321,10,229,0,0,82,111,78,26,237,4,15,15,55,0,26,26,23,118,173,38,229,55,8,129,119,39,118,29,76,54,89,65,2,4,117,3,8,4,0,125,157,67,17,54,77,34,130,47,18,87,205,4,132,103,156,132,28,5,39,90,130,85,52,5,16,93,17,143,28,0,299,155,57,185,46,232,15,490,290,338,36,16,39,21,19,40,24,103,19,143,174,24,5,315,17,9,230,120,251,247,163,113,16,304,4,265,298,442,236,11,6,229,423,69,10,13,113,26,14,21,25,33,131,8,201,13,17,32,59,58,34,170,73,10,53,161,64,84,57,39,79,166,6,5,27,49,0,128,182,29,303,53,44,29,107,258,286,50,8,20,21,21,24,140,162,141,187,125,55,20,67,131,63,158,22,315,231,150,252,271,0,432,128,148,54,30,23,22,92,121,121,317,36,433,63,70,54,54,70,442,9,2,3,10,49,24,68,69,25,232,9,290,31,132,299,74,8,16,37,15,151,64,87,52,21,31,290,143,28,26,67,29,116,239,290,12,240,4,33,2,273,150,55,57,78,117,91,9,336,57,32,126,69,90,173,8,25,69,192,48,115,50,1,77,79,8,0,50,3,10,151,77,251,220,25,145,52,76,437,89,60,72,76,32,18,11,47,52,301,246,436,71,56,2,322,115,53,436,161,10,139,123,62,104,93,60,11,76,36,177,82,146,28,145,215,60,23,11,2,175,157,12,38,64,92,17,104,58,21,73,83,93,100,101,24,17,43,290,194,21,39,29,213,104,97,46,20,22,45,11,229,28,111,78,40,143,34,237,114,8,292,36,112,130,87,115,51,49,35,232,38,57,30,437,97,33,5,1,35,39,111,456,236,429,228,45,9,22,84,247,102,86,271,298,22,37,252,16,2,54,140,62,23,317,38,8,123,301,300,24,50,23,7,244,4,38,25,9,25,92,174,238,0,9,112,285,50,522,115,22,132,109,28,125,10,120,231,80,19,12,445,21,338,43,72,25,145,104,64,97,207,72,56,460,8,237,442,4,2,230,1,6,0,3]

def representativeRow (j : Fin 33) : Fin 1536 := representativeTable[j.val]!
def labelRow (i : Fin 1536) : Fin 33 := labelTable[i.val]!
def conjugatorRow (i : Fin 1536) : Fin 1536 := conjugatorTable[i.val]!

private def pointCheck (i : Fin 1536) (x : Fin 16) : Prop :=
  finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
      (finFunctionFinEquiv.symm (certificate.rows i) x) =
    finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
      (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x)

private instance pointCheck_decidable (i : Fin 1536) (x : Fin 16) :
    Decidable (pointCheck i x) := by
  unfold pointCheck
  infer_instance

/-- Each declaration checks 96 retained rows, on the original points. -/
private theorem points_block0 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).castAdd 192).castAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block1 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).castAdd 192).castAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block2 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).natAdd 192).castAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block3 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).natAdd 192).castAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block4 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).castAdd 192).natAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block5 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).castAdd 192).natAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block6 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).natAdd 192).natAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block7 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).natAdd 192).natAdd 384).castAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block8 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).castAdd 192).castAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block9 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).castAdd 192).castAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block10 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).natAdd 192).castAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block11 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).natAdd 192).castAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block12 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).castAdd 192).natAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block13 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).castAdd 192).natAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block14 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.castAdd 96).natAdd 192).natAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_block15 : ∀ (i : Fin 96) (x : Fin 16),
    pointCheck ((((i.natAdd 96).natAdd 192).natAdd 384).natAdd 768) x := by
  refine Fin.addCases (m := 48) (n := 48) ?_ ?_ <;>
    refine Fin.addCases (m := 24) (n := 24) ?_ ?_ <;>
      refine Fin.addCases (m := 12) (n := 12) ?_ ?_ <;>
        decide +kernel

private theorem points_checked : ∀ (i : Fin 1536) (x : Fin 16), pointCheck i x := by
  refine Fin.addCases (m := 768) (n := 768) ?_ ?_ <;>
    refine Fin.addCases (m := 384) (n := 384) ?_ ?_ <;>
      refine Fin.addCases (m := 192) (n := 192) ?_ ?_ <;>
        refine Fin.addCases (m := 96) (n := 96) ?_ ?_
  · exact points_block0
  · exact points_block1
  · exact points_block2
  · exact points_block3
  · exact points_block4
  · exact points_block5
  · exact points_block6
  · exact points_block7
  · exact points_block8
  · exact points_block9
  · exact points_block10
  · exact points_block11
  · exact points_block12
  · exact points_block13
  · exact points_block14
  · exact points_block15

/-- The selected conjugacy equation is checked in the faithful original
permutation image, using only the retained codes. -/
theorem conjugates_checked : ∀ (i : Fin 1536) (x : Fin 16),
    finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i))
        (finFunctionFinEquiv.symm (certificate.rows i) x) =
      finFunctionFinEquiv.symm (certificate.rows (representativeRow (labelRow i)))
        (finFunctionFinEquiv.symm (certificate.rows (conjugatorRow i)) x) :=
  points_checked

/-- Conjugacy coverage is inside the original row group; the faithful
permutation action is used only to verify its equations. -/
def cover : FiniteConjugacyCover
    (fun i : Fin 1536 => (⟨i⟩ : Source)) 33 :=
  certificate.rowConjugacyCoverOfPoints
    PrimitiveAffineSixteenFrameRow27TopCertificate.rows_injective
    PrimitiveAffineSixteenFrameRow27TopCertificate.previousRow
    PrimitiveAffineSixteenFrameRow27TopCertificate.previous_checked
    representativeRow labelRow conjugatorRow conjugates_checked

/-- The cover uses precisely the representatives in the retained normal
transition certificates. -/
theorem representative_eq (j : Fin 33) :
    (⟨cover.representative j⟩ : Source) =
      PrimitiveAffineSixteenFrameRow27TopCertificate.representative j := by
  change (⟨representativeRow j⟩ : Source) =
    PrimitiveAffineSixteenFrameRow27TopCertificate.representative j
  fin_cases j <;> rfl

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27ConjugacyCover

end

end
