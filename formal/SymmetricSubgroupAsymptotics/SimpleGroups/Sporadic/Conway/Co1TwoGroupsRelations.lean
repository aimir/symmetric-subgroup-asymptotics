module
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.One
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.One
public import Mathlib.Tactic
public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1TwoGroupsRelations
open TauCeti
abbrev P := Sporadic.co1Presentation
abbrev G := P.Group
private theorem generatorCount : P.generatorCount = 8 := by
  simp [P, GroupPresentation.generatorCount, Sporadic.co1Presentation_generatorNames]

@[expose] def index (i : Fin 8) : Fin P.generatorCount :=
  ⟨i.val, by rw [generatorCount]; exact i.isLt⟩

@[expose] def gen (i : Fin 8) : G := PresentedGroup.of (index i)

private theorem relation (r : Relator (Fin P.generatorCount)) (hr : r ∈ P.transcribed) :
    PresentedGroup.mk P.relatorSet r.toFreeGroup = 1 := by
  apply PresentedGroup.one_of_mem
  exact (GroupPresentation.mem_relatorSet_iff P r.toFreeGroup).mpr ⟨r, hr, rfl⟩

/-- The actual eight literal presentation generators are involutions. -/
theorem squares (i : Fin 8) : gen i ^ 2 = 1 := by
  have hr : Relator.pow (Relator.gen (index i)) 2 ∈ P.transcribed := by
    fin_cases i <;> simp [P, Sporadic.co1Presentation_transcribed, index, Fin.ext_iff]
  have h := relation (.pow (.gen (index i)) 2) hr
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_gen, map_pow] using h

@[expose] def nonedges : List (Fin 8 × Fin 8) :=
  [(0,2),(0,3),(0,5),(0,6),(1,3),(1,4),(1,5),(2,6),(2,7),
   (3,4),(3,6),(3,7),(4,6),(4,7),(6,7)]

theorem nonedge_square (i j : Fin 8) (hij : (i,j) ∈ nonedges) :
    (gen i * gen j) ^ 2 = 1 := by
  have hr : Relator.pow (.mul (.gen (index i)) (.gen (index j))) 2 ∈ P.transcribed := by
    fin_cases i <;> fin_cases j <;>
      simp_all [nonedges, P, Sporadic.co1Presentation_transcribed, index, Fin.ext_iff]
  have h := relation (.pow (.mul (.gen (index i)) (.gen (index j))) 2) hr
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
    Relator.toFreeGroup_gen, map_pow, map_mul] using h

theorem cf_four : (gen 2 * gen 5) ^ 4 = 1 := by
  have h := relation (.pow (.mul (.gen (index 2)) (.gen (index 5))) 4)
    (by simp [P, Sporadic.co1Presentation_transcribed, index, Fin.ext_iff])
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
    Relator.toFreeGroup_gen, map_pow, map_mul] using h

theorem e_eq : gen 4 = (gen 1 * gen 6) ^ 2 := by
  have h := relation (.mul (.inv (.gen (index 4))) (.pow (.mul (.gen (index 1)) (.gen (index 6))) 2))
    (by simp [P, Sporadic.co1Presentation_transcribed, index, Fin.ext_iff])
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
    Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, map_pow, map_mul, map_inv, inv_mul_eq_one] using h

theorem d_eq : gen 3 = (gen 1 * gen 7) ^ 2 := by
  have h := relation (.mul (.inv (.gen (index 3))) (.pow (.mul (.gen (index 1)) (.gen (index 7))) 2))
    (by simp [P, Sporadic.co1Presentation_transcribed, index, Fin.ext_iff])
  simpa [gen, PresentedGroup.of, Relator.toFreeGroup_pow, Relator.toFreeGroup_mul,
    Relator.toFreeGroup_inv, Relator.toFreeGroup_gen, map_pow, map_mul, map_inv, inv_mul_eq_one] using h

/-- No finite-group order or recognition premise: these are the actual quotient generators. -/
theorem generates : Subgroup.closure (Set.range gen) = ⊤ := by
  have hr : Set.range gen = Set.range (PresentedGroup.of (rels := P.relatorSet)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < 8 := by simpa only [generatorCount] using i.isLt
      refine ⟨⟨i.val, hi⟩, ?_⟩
      change PresentedGroup.of (index ⟨i.val, hi⟩) = PresentedGroup.of i
      congr 1
  rw [hr]
  exact PresentedGroup.closure_range_of P.relatorSet
end SymmetricSubgroupAsymptotics.Co1TwoGroupsRelations
