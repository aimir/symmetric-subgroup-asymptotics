import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.UnitarySixTwoFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicSectionFloor
import CFSG.Sporadic.Fi22.Fischer
import CFSG.Sporadic.Fi23.Fischer
import CFSG.Sporadic.Fi24.ExtFi23

/-! Proper subgroups of the Fischer groups have index at least 192: the centralizer of a transposition has the
section `U₆(2)` in `Fi₂₂` and `Fi₂₂` in `Fi₂₃`, and `Fi₂₃` is a subgroup of `Fi₂₄'`. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FischerIndexFloor
open SimpleIndexFloor CFSG.Blueprint.Fischer CFSG.Fischer

theorem of_fi22_local {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G) {d : H}
    (h : LocalStructureAt 0 d) : Floor G 192 := by
  obtain ⟨-, -, -, A, hA, ⟨f⟩⟩ := h.1 rfl
  have hL := Classification.Recognition.lieModel_of_mulEquiv_PSU hA (MulEquiv.refl (PSU A))
  exact SporadicSectionFloor.of_central_quotient (UnitarySixTwoFloor.nontrivial hL) (UnitarySixTwoFloor.floor hL)
    e _ f

/-- The bound for every simple group isomorphic to `Fi₂₂`. -/
theorem fi22 {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : CFSG.Blueprint.NativeSporadic.Fi22 ≃* G) :
    Floor G 192 := by
  obtain ⟨-, -, ⟨-, d, hd, -⟩, -, hL⟩ := CFSG.Sporadic.Fi22.existence_native
  exact @of_fi22_local G CFSG.Blueprint.NativeSporadic.Fi22 inferInstance inferInstance inferInstance inferInstance
    e d (hL d hd)

private theorem fi22_simple : IsSimpleGroup CFSG.Blueprint.NativeSporadic.Fi22 := CFSG.Sporadic.Fi22.isSimpleGroup_Fi22

private theorem fi22_finite : Finite CFSG.Blueprint.NativeSporadic.Fi22 :=
  Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.Fi22.card_Fi22]; decide)

private theorem fi22_floor : Floor CFSG.Blueprint.NativeSporadic.Fi22 192 :=
  @fi22 CFSG.Blueprint.NativeSporadic.Fi22 inferInstance fi22_finite fi22_simple
    (MulEquiv.refl CFSG.Blueprint.NativeSporadic.Fi22)

theorem of_fi23_local {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G) {d : H}
    (h : LocalStructureAt 1 d) : Floor G 192 := by
  obtain ⟨-, -, -, ⟨f⟩⟩ := h.2.1 rfl
  exact @SporadicSectionFloor.of_central_quotient G H CFSG.Blueprint.NativeSporadic.Fi22 inferInstance inferInstance
    inferInstance inferInstance inferInstance 192 fi22_simple.toNontrivial fi22_floor e _ f

/-- The bound for every simple group isomorphic to `Fi₂₃`. -/
theorem fi23 {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : CFSG.Blueprint.NativeSporadic.Fi23 ≃* G) :
    Floor G 192 := by
  obtain ⟨-, -, ⟨-, d, hd, -⟩, -, hL⟩ := CFSG.Sporadic.Fi23.existence_native
  exact @of_fi23_local G CFSG.Blueprint.NativeSporadic.Fi23 inferInstance inferInstance inferInstance inferInstance
    e d (hL d hd)

private theorem fi23_simple : IsSimpleGroup CFSG.Blueprint.NativeSporadic.Fi23 := CFSG.Sporadic.Fi23.isSimpleGroup_Fi23

private theorem fi23_finite : Finite CFSG.Blueprint.NativeSporadic.Fi23 :=
  Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.Fi23.card_Fi23]; decide)

private theorem fi23_floor : Floor CFSG.Blueprint.NativeSporadic.Fi23 192 :=
  @fi23 CFSG.Blueprint.NativeSporadic.Fi23 inferInstance fi23_finite fi23_simple
    (MulEquiv.refl CFSG.Blueprint.NativeSporadic.Fi23)

/-- Every simple group with a subgroup isomorphic to `Fi₂₃`. -/
theorem of_fi23_subgroup {G H : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group H] (e : H ≃* G) (C : Subgroup H)
    (f : C ≃* CFSG.Blueprint.NativeSporadic.Fi23) : Floor G 192 :=
  @SporadicSectionFloor.of_subgroup G H CFSG.Blueprint.NativeSporadic.Fi23 inferInstance inferInstance
    inferInstance inferInstance inferInstance 192 fi23_simple.toNontrivial fi23_floor e C f

/-- The bound for every simple group isomorphic to `Fi₂₄'`. -/
theorem fi24 {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : CFSG.Sporadic.Fi24.J ≃* G) : Floor G 192 :=
  @of_fi23_subgroup G CFSG.Sporadic.Fi24.J inferInstance inferInstance inferInstance inferInstance e
    CFSG.Sporadic.Fi24.M CFSG.Sporadic.Fi24.fi23Equiv

end SymmetricSubgroupAsymptotics.FischerIndexFloor
