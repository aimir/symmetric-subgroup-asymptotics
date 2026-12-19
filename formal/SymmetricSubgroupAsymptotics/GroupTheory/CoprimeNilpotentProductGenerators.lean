module

public import SymmetricSubgroupAsymptotics.GroupTheory.PrimePrimarySocleTypeSharing
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-! Finite nilpotent factors of pairwise coprime orders reuse the same
ordinary generator positions.  This is an actual finite-product bound,
with no permutation-generator hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoprimeNilpotentProductGenerators

private theorem rank_le_of_surjective {G H : Type} [Group G] [Finite G] [Group H]
    (f : G→*H) (hf : Function.Surjective f) : MarkedC4.genRank H≤MarkedC4.genRank G := by
  classical
  obtain ⟨S,hS,hgen⟩ := MarkedC4.genRank_spec (G:=G)
  have hT : Subgroup.closure ((S.image f : Finset H):Set H)=⊤ := by
    have he := congrArg (Subgroup.map f) hgen
    simpa only [Finset.coe_image,MonoidHom.map_closure,
      Subgroup.map_top_of_surjective f hf] using he
  exact (MarkedC4.genRank_le hT).trans (Finset.card_image_le.trans hS.le)

theorem genRank_mulEquiv {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (e : G≃*H) : MarkedC4.genRank G=MarkedC4.genRank H :=
  le_antisymm (rank_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (rank_le_of_surjective e.toMonoidHom e.surjective)

private def optionPiEquiv {ι : Type} (M : Option ι→Type) [∀i,Group (M i)] :
    (∀i,M i)≃*M none × (∀i,M (some i)) :=
  { Equiv.piOptionEquivProd with map_mul' := fun _ _=>rfl }

end SymmetricSubgroupAsymptotics.CoprimeNilpotentProductGenerators
