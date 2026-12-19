import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.ActualAffineWreathWholeCount
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.LMMAffineWreathEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.ActualPrimitiveSocleWreathWholeCount
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.ActualPrimitiveSocleLogSizeBounds
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.LMMPrimitiveSocleWreathEnvelopeNumerics
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.ActualFullWreathFiniteLocalMenuSubquadratic

/-! Uniform actual primitive-local full-component family count.
The large-local and finite-local estimates are produced from CFSG.
The literal local/top menus are MAXIMIZED, never summed; the count of
transitive tops is reserved for the single recursive global factor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.CFSGUniformPrimitiveWreathFamilyCount
open ActualFullWreathFamily

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

abbrev PrimitiveLocal (r : ℕ) :=
  {R : Subgroup (Equiv.Perm (Fin r)) // MulAction.IsPreprimitive R (Fin r)}

abbrev TransitiveTop (t : ℕ) :=
  {Q : Subgroup (Equiv.Perm (Fin t)) // MulAction.IsPretransitive Q (Fin t)}

local instance primitiveLocalFintype (r : ℕ) : Fintype (PrimitiveLocal r) := Fintype.ofFinite _
local instance transitiveTopFintype (t : ℕ) : Fintype (TransitiveTop t) := Fintype.ofFinite _

def familyMaximum (r t : ℕ) : ℕ := max 1
  (Finset.univ.sup (fun R : PrimitiveLocal r =>
    Finset.univ.sup (fun Q : TransitiveTop t => Nat.card (Family R.val Q.val (Fin t)))))

theorem one_le_familyMaximum (r t : ℕ) : 1 ≤ familyMaximum r t := le_max_left _ _

theorem family_card_le_maximum {r t : ℕ} (R : Subgroup (Equiv.Perm (Fin r)))
    (hR : MulAction.IsPreprimitive R (Fin r)) (Q : Subgroup (Equiv.Perm (Fin t)))
    (hQ : MulAction.IsPretransitive Q (Fin t)) :
    Nat.card (Family R Q (Fin t)) ≤ familyMaximum r t := by
  let i : PrimitiveLocal r := ⟨R,hR⟩
  let j : TransitiveTop t := ⟨Q,hQ⟩
  have hfirst : Nat.card (Family R Q (Fin t)) ≤
      Finset.univ.sup (fun U : TransitiveTop t => Nat.card (Family i.val U.val (Fin t))) :=
    Finset.le_sup (f := fun U : TransitiveTop t => Nat.card (Family i.val U.val (Fin t)))
      (Finset.mem_univ j)
  have hsecond : Finset.univ.sup (fun U : TransitiveTop t => Nat.card (Family i.val U.val (Fin t))) ≤
      Finset.univ.sup (fun V : PrimitiveLocal r =>
        Finset.univ.sup (fun U : TransitiveTop t => Nat.card (Family V.val U.val (Fin t)))) :=
    Finset.le_sup (f := fun V : PrimitiveLocal r =>
      Finset.univ.sup (fun U : TransitiveTop t => Nat.card (Family V.val U.val (Fin t))))
      (Finset.mem_univ i)
  exact (hfirst.trans hsecond).trans (le_max_right _ _)

private theorem cast_sup_le {J : Type} [DecidableEq J] (s : Finset J) (f : J → ℕ)
    (M : ℝ) (hM : 0 ≤ M) :
    (∀ j ∈ s,(f j : ℝ) ≤ M) → ((s.sup f : ℕ) : ℝ) ≤ M := by
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sup_empty,Nat.bot_eq_zero,Nat.cast_zero] using! hM
  | @insert j s hj ih =>
      intro h
      rw [Finset.sup_insert]
      change ((max (f j) (s.sup f) : ℕ) : ℝ) ≤ M
      rw [Nat.cast_max]
      exact max_le (h j (Finset.mem_insert_self _ _))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end SymmetricSubgroupAsymptotics.CFSGUniformPrimitiveWreathFamilyCount
