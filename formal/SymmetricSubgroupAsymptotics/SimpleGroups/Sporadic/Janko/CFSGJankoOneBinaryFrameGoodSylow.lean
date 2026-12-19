import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoOneLiteralRepresentation
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGCommutingBinaryFrameGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoOneSevenMatrixCertificates

/-! The selected four-involution certificate is transported back to the
original pinned presentation through its genuine injective representation.
The recovered original y word is retained explicitly. The generic helper
states its literal obligations; the final endpoint supplies them from
the separate seven-dimensional certificate leaf. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGJankoOneBinaryFrameGoodSylow
open CFSGJankoOnePresentationGenerators CFSGJankoOneLiteralRepresentation
open CFSGCommutingBinaryFrameGeneration

def conjugator {G : Type} [Group G] (a b : G) : G := b*a*b*a*b^2
def secondInvolution {G : Type} [Group G] (a b : G) : G :=
  (conjugator a b)⁻¹*a*(conjugator a b)
def rotation {G : Type} [Group G] (a b : G) : G := a*secondInvolution a b
def seeds {G : Type} [Group G] (a b : G) : Fin 4 → G := fun i =>
  if i=0 then a else if i=1 then (rotation a b)^5 else
    if i=2 then b^2*a*b else b^2*((rotation a b)^5)*b
def recoveryIndices : List (Fin 4) := [2,1,2,0,3,1,2,1,0,2,0,3,0]

theorem map_rotation {G H : Type} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (rotation a b)=rotation (f a) (f b) := by
  simp only [rotation,secondInvolution,conjugator,map_mul,map_pow,map_inv]

theorem map_seed {G H : Type} [Group G] [Group H] (f : G →* H) (a b : G) (i : Fin 4) :
    f (seeds a b i)=seeds (f a) (f b) i := by
  unfold seeds
  split_ifs <;> simp only [map_mul,map_pow,map_rotation]

end SymmetricSubgroupAsymptotics.CFSGJankoOneBinaryFrameGoodSylow
