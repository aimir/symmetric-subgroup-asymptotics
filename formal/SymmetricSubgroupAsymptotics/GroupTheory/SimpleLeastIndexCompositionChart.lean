module

public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawSimpleIndex
public import SymmetricSubgroupAsymptotics.GroupTheory.NonabelianSimpleProperIndex
public import SymmetricSubgroupAsymptotics.GroupTheory.ChiefCompositionLength
public import Mathlib.Order.JordanHolder
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-! A second application of the same retained composition correspondence:
the actual least-index coset action of the simple socle is faithful and
primitive. This supplies an actual-order chart rather than an independent
simple-group classification premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical IsMulCommutative
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T]

theorem LeastProperIndex.isCoatom {ell : ℕ} (h : LeastProperIndex T ell)
    (H : Subgroup T) (hH : H≠⊤) (hi : H.index=ell) : IsCoatom H := by
  refine ⟨hH,?_⟩
  intro K hHK
  by_contra hK
  have hsmall := Subgroup.index_strictAnti hHK
  have hlarge := h.2 K hK
  omega

/-- A proper subgroup of a simple group has a faithful actual coset action. -/
theorem simple_cosetAction_injective (H : Subgroup T) (hH : H≠⊤) :
    Function.Injective (MulAction.toPermHom T (T⧸H)) := by
  have hcore : H.normalCore=⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h|h
    · exact h
    · exact (hH (top_le_iff.mp (h ▸ H.normalCore_le))).elim
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [←Subgroup.normalCore_eq_ker H,hcore]

end SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
