module
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Three
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Three
public import Mathlib.Tactic
public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co3TwoGroupsRelations
open TauCeti
abbrev P := Sporadic.co3Presentation
abbrev G := P.Group
private theorem generatorCount : P.generatorCount = 7 := by
  simp [P, GroupPresentation.generatorCount, Sporadic.co3Presentation_generatorNames]
@[expose] def index (i : Fin 7) : Fin P.generatorCount :=
  ⟨i.val, by rw [generatorCount]; exact i.isLt⟩
@[expose] def gen (i : Fin 7) : G := PresentedGroup.of (index i)
private theorem relation (r : Relator (Fin P.generatorCount)) (hr : r ∈ P.transcribed) :
    PresentedGroup.mk P.relatorSet r.toFreeGroup = 1 := by
  apply PresentedGroup.one_of_mem
  exact (GroupPresentation.mem_relatorSet_iff P r.toFreeGroup).mpr ⟨r, hr, rfl⟩
theorem squares (i : Fin 7) : gen i ^ 2 = 1 := by
  have hr : Relator.pow (Relator.gen (index i)) 2 ∈ P.transcribed := by
    fin_cases i <;> simp [P, Sporadic.co3Presentation_transcribed, index, Fin.ext_iff]
  have h := relation (.pow (.gen (index i)) 2) hr
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_gen, map_pow] using h
@[expose] def nonedges : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(0,4),(1,3),(2,4),(3,6),(4,6)]
theorem nonedge_square (i j : Fin 7) (hij : (i,j) ∈ nonedges) :
    (gen i * gen j) ^ 2 = 1 := by
  have hr : Relator.pow (.mul (.gen (index i)) (.gen (index j))) 2 ∈ P.transcribed := by
    fin_cases i <;> fin_cases j <;>
      simp_all [nonedges, P, Sporadic.co3Presentation_transcribed, index, Fin.ext_iff]
  have h := relation (.pow (.mul (.gen (index i)) (.gen (index j))) 2) hr
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
    Relator.toFreeGroup_gen, map_pow, map_mul] using h
private theorem inv_of_square (x : G) (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hx)
theorem f_eq : gen 5 = (gen 0 * gen 6) ^ 3 := by
  have h := relation (.mul (.gen (index 5)) (.pow (.mul (.gen (index 0)) (.gen (index 6))) 3))
    (by simp [P, Sporadic.co3Presentation_transcribed, index, Fin.ext_iff])
  have hprod : gen 5 * (gen 0 * gen 6) ^ 3 = 1 := by
    simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
      Relator.toFreeGroup_gen, map_pow, map_mul] using h
  exact (inv_of_square (gen 5) (squares 5)).symm.trans
    (inv_eq_of_mul_eq_one_right hprod)
theorem g_eq : gen 6 = (gen 1 * gen 5) ^ 3 := by
  have h := relation (.mul (.gen (index 6)) (.pow (.mul (.gen (index 1)) (.gen (index 5))) 3))
    (by simp [P, Sporadic.co3Presentation_transcribed, index, Fin.ext_iff])
  have hprod : gen 6 * (gen 1 * gen 5) ^ 3 = 1 := by
    simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
      Relator.toFreeGroup_gen, map_pow, map_mul] using h
  exact (inv_of_square (gen 6) (squares 6)).symm.trans
    (inv_eq_of_mul_eq_one_right hprod)
theorem generates : Subgroup.closure (Set.range gen) = ⊤ := by
  have hr : Set.range gen = Set.range (PresentedGroup.of (rels := P.relatorSet)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < 7 := by simpa only [generatorCount] using i.isLt
      refine ⟨⟨i.val, hi⟩, ?_⟩
      change PresentedGroup.of (index ⟨i.val, hi⟩) = PresentedGroup.of i
      congr 1
  rw [hr]
  exact PresentedGroup.closure_range_of P.relatorSet
end SymmetricSubgroupAsymptotics.Co3TwoGroupsRelations
