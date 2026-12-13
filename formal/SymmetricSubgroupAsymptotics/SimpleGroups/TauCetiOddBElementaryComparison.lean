import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiOddBElementaryCoordinates
import CFSG.RankThree.PartTwo.Census.Carrier.SpinBGen
import CFSG.ClassicalGroups.Orthogonal.Simple

/-! Actual equality of the transported old natural B root subgroup and
upstream's Eichler elementary group. Generation uses the actual simple-B
Eichler theorem, not a group name, order, simplicity or recognition input. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiOddBElementaryComparison
open CFSGOrthogonalBSerreMatrices TauCetiOddBElementaryCoordinates
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.RankThree.PartTwo.Census.Carrier.SpinB
open CFSG.Assembly.LowTwoRank
-- The checked coordinate identities are used as equations. Elaborating them
-- must not unfold the dependent isotropy decision inside this definition.
attribute [local irreducible] CFSG.ClassicalGroups.Orthogonal.eichler
variable (K : Type) [Field K] (r : ℕ) (h2 : (2 : K) ≠ 0)

def image : Subgroup ((NewIndex r → K) ≃ₗ[K] (NewIndex r → K)) :=
  (elementaryRootGroup K r).map (transport K r h2).toMonoidHom

theorem image_le_elementary : image K r h2 ≤ elementaryGroup (quadOdd r K) := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨b, i, t, rfl⟩
  change transport K r h2 (rootTransvection K r b i t) ∈
    (elementaryGroup (quadOdd r K) : Subgroup ((NewIndex r → K) ≃ₗ[K] (NewIndex r → K)))
  by_cases hi : i.val + 1 < r
  · cases b
    · rw [positive_chain K r h2 i hi t]
      exact eichler_mem_elementaryGroup _ _ _
    · rw [negative_chain K r h2 i hi t]
      exact eichler_mem_elementaryGroup _ _ _
  · cases b
    · rw [positive_short K r h2 i hi t]
      exact eichler_mem_elementaryGroup _ _ _
    · rw [negative_short K r h2 i hi t]
      exact eichler_mem_elementaryGroup _ _ _

private theorem eichler_mem_of_vector_eq {L V : Type*} [Field L]
    [AddCommGroup V] [Module L V] (Q : QuadraticForm L V)
    (H : Subgroup (V ≃ₗ[L] V)) (u v u' v' : V)
    (hu : u=u') (hv : v=v') (e : V ≃ₗ[L] V)
    (he : e∈H) (hvalue : e=eichler Q u' v') : eichler Q u v∈H := by
  rw [hu,hv]
  exact hvalue ▸ he

private theorem transported_root_mem (b : Bool) (i : Fin r) (t : K) :
    transport K r h2 (rootTransvection K r b i t) ∈ image K r h2 :=
  ⟨rootTransvection K r b i t,rootTransvection_mem K r b i t,rfl⟩

theorem image_chain : ChainMem (oddFrame r K) (image K r h2) := by
  intro i hi
  refine ⟨?_,?_⟩
  · intro t
    exact eichler_mem_of_vector_eq (L := K) (V := NewIndex r → K) (quadOdd r K) (image K r h2)
      ((oddFrame r K).vec ⟨i.val+1,hi⟩ false) (t • (oddFrame r K).vec i true)
      (Pi.single (.inr (.inl ⟨i.val+1,hi⟩)) 1) (t • Pi.single (.inl i) 1)
      rfl rfl (transport K r h2 (rootTransvection K r false i t))
      (transported_root_mem K r h2 false i t) (positive_chain K r h2 i hi t)
  · intro t
    exact eichler_mem_of_vector_eq (L := K) (V := NewIndex r → K) (quadOdd r K) (image K r h2)
      ((oddFrame r K).vec i false) (t • (oddFrame r K).vec ⟨i.val+1,hi⟩ true)
      (Pi.single (.inr (.inl i)) 1) (t • Pi.single (.inl ⟨i.val+1,hi⟩) 1)
      rfl rfl (transport K r h2 (rootTransvection K r true i t))
      (transported_root_mem K r h2 true i t) (negative_chain K r h2 i hi t)

theorem image_short (hr : 2 ≤ r) (s : Bool) :
    ShortMem (oddFrame r K) (image K r h2) ⟨r-1,by omega⟩ s := by
  intro t
  let i : Fin r := ⟨r-1,by omega⟩
  have hi : ¬ i.val+1<r := by dsimp only [i]; omega
  cases s
  · exact eichler_mem_of_vector_eq (L := K) (V := NewIndex r → K) (quadOdd r K) (image K r h2)
      ((oddFrame r K).vec i false) (t • (oddFrame r K).z)
      (Pi.single (.inr (.inl i)) 1) (t • Pi.single (.inr (.inr ())) 1)
      rfl rfl (transport K r h2 (rootTransvection K r true i t))
      (transported_root_mem K r h2 true i t) (negative_short K r h2 i hi t)
  · have he : transport K r h2 (rootTransvection K r false i (-t))=
        eichler (quadOdd r K) (Pi.single (.inl i) 1)
          (t • Pi.single (.inr (.inr ())) 1) := by
      simpa only [neg_neg] using positive_short K r h2 i hi (-t)
    exact eichler_mem_of_vector_eq (L := K) (V := NewIndex r → K) (quadOdd r K) (image K r h2)
      ((oddFrame r K).vec i true) (t • (oddFrame r K).z)
      (Pi.single (.inl i) 1) (t • Pi.single (.inr (.inr ())) 1)
      rfl rfl (transport K r h2 (rootTransvection K r false i (-t)))
      (transported_root_mem K r h2 false i (-t)) he

theorem image_eq_elementary (hr : 2 ≤ r) :
    image K r h2 = elementaryGroup (quadOdd r K) :=
  le_antisymm (image_le_elementary K r h2)
    (elementaryGroup_le_of_simpleB h2 hr (image_chain K r h2) (image_short K r h2 hr))

def elementaryEquiv (hr : 2 ≤ r) :
    elementaryRootGroup K r ≃* elementaryGroup (quadOdd r K) :=
  ((transport K r h2).subgroupMap (elementaryRootGroup K r)).trans
    (MulEquiv.subgroupCongr (image_eq_elementary K r h2 hr))

def statedOmegaEquivNatural (hr : 3 ≤ r) :
    StatedOmega (StatedQuadOdd r K) ≃* elementaryRootGroup K r :=
  (statedOmegaEquiv (coe_quadOdd r K) (commutator_orthogonalGroup_quadOdd h2 hr)).trans
    (elementaryEquiv K r h2 (by omega)).symm

end SymmetricSubgroupAsymptotics.TauCetiOddBElementaryComparison
