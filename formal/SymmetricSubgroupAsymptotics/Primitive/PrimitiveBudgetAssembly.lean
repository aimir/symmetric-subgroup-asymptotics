import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineBudget
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataAlternating
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataTypeA
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataTypeARankOne
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataClassical
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataExceptional
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataSuzukiRee
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataMathieuSmall
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScottProof

/-! The data of the groups in the catalogue, given a class bound for `²F₄(2)'` and the sporadic groups other than `M₁₁` and
`M₁₂`, and the budget for primitive groups. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.PrimitiveBudgetAssembly
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget PrimitiveSocleRawStructure CFSGReduction

/-- The 25 groups that the general arguments do not cover. -/
def Remaining : CFSG.Index → Prop
  | .tits => True
  | .sporadic .m11 => False
  | .sporadic .m12 => False
  | .sporadic _ => True
  | _ => False

/-- The class bound for one group of the old catalogue. -/
def Data (i : CFSG.Index) : Prop :=
  ∀ [Finite i.Model] [IsSimpleGroup i.Model], ¬IsMulCommutative i.Model → BoundedData i.Model

theorem model_data (i : CFSG.Index) [hfinite : Finite i.Model]
    [hsimple : IsSimpleGroup i.Model] (hn : ¬IsMulCommutative i.Model) (h : Remaining i → BoundedData i.Model) :
    SimpleData i.Model ∨ BoundedData i.Model := by
  cases i with
  | cyclic p hp => exact (hn (by change IsMulCommutative (Multiplicative (ZMod p)); infer_instance)).elim
  | alternating m hm =>
    letI : IsSimpleGroup (alternatingGroup (Fin m)) := hsimple
    exact Or.inl (SimpleDataAlternating.alternating m hm hn)
  | A r q hr hs =>
    letI : IsSimpleGroup (CFSG.Models.A r q) := hsimple
    letI : Finite (CFSG.Models.A r q) := hfinite
    left
    by_cases h1 : r = 1
    · subst h1
      exact SimpleDataTypeARankOne.typeA_rank_one q (hs rfl) hn
    · exact SimpleDataTypeA.typeA r (by omega) q
  | B r q hr =>
    letI : IsSimpleGroup (CFSG.Models.B r q) := hsimple
    letI : Finite (CFSG.Models.B r q) := hfinite
    exact Or.inl (SimpleDataClassical.typeB r hr q hn)
  | C r q hr hs =>
    letI : IsSimpleGroup (CFSG.Models.C r q) := hsimple
    letI : Finite (CFSG.Models.C r q) := hfinite
    exact Or.inl (SimpleDataClassical.typeC r hr q hs hn)
  | D r q hr =>
    letI : IsSimpleGroup (CFSG.Models.D r q) := hsimple
    letI : Finite (CFSG.Models.D r q) := hfinite
    exact Or.inl (SimpleDataClassical.typeD r hr q hn)
  | E6 q =>
    letI : IsSimpleGroup (CFSG.Models.E6 q) := hsimple
    letI : Finite (CFSG.Models.E6 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeE6 q hn)
  | E7 q =>
    letI : IsSimpleGroup (CFSG.Models.E7 q) := hsimple
    letI : Finite (CFSG.Models.E7 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeE7 q hn)
  | E8 q =>
    letI : IsSimpleGroup (CFSG.Models.E8 q) := hsimple
    letI : Finite (CFSG.Models.E8 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeE8 q hn)
  | F4 q =>
    letI : IsSimpleGroup (CFSG.Models.F4 q) := hsimple
    letI : Finite (CFSG.Models.F4 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeF4 q hn)
  | G2 q hs =>
    letI : IsSimpleGroup (CFSG.Models.G2 q) := hsimple
    letI : Finite (CFSG.Models.G2 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeG2 q hs hn)
  | twistedA r q hr hs =>
    letI : IsSimpleGroup (CFSG.Models.TwistedA r q) := hsimple
    letI : Finite (CFSG.Models.TwistedA r q) := hfinite
    exact Or.inl (SimpleDataClassical.unitary r hr q hs hn)
  | twistedD r q hr =>
    letI : IsSimpleGroup (CFSG.Models.TwistedD r q) := hsimple
    letI : Finite (CFSG.Models.TwistedD r q) := hfinite
    exact Or.inl (SimpleDataClassical.typeTwistedD r hr q hn)
  | twistedE6 q =>
    letI : IsSimpleGroup (CFSG.Models.TwistedE6 q) := hsimple
    letI : Finite (CFSG.Models.TwistedE6 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeTwistedE6 q hn)
  | trialityD4 q =>
    letI : IsSimpleGroup (CFSG.Models.TrialityD4 q) := hsimple
    letI : Finite (CFSG.Models.TrialityD4 q) := hfinite
    exact Or.inl (SimpleDataExceptional.typeTriality q hn)
  | suzuki m hm =>
    letI : IsSimpleGroup (CFSG.Models.Suzuki m) := hsimple
    letI : Finite (CFSG.Models.Suzuki m) := hfinite
    exact Or.inl (SimpleDataSuzukiRee.suzuki m hm hn)
  | reeG2 m hm =>
    letI : IsSimpleGroup (CFSG.Models.ReeG2 m) := hsimple
    letI : Finite (CFSG.Models.ReeG2 m) := hfinite
    exact Or.inl (SimpleDataSuzukiRee.reeG2 m hm)
  | reeF4 m hm =>
    letI : IsSimpleGroup (CFSG.Models.ReeF4 m) := hsimple
    letI : Finite (CFSG.Models.ReeF4 m) := hfinite
    exact Or.inl (SimpleDataSuzukiRee.reeF4 m hm)
  | tits => exact Or.inr (h trivial)
  | sporadic s =>
    right
    by_cases h11 : s = .m11
    · subst h11
      letI : IsSimpleGroup CFSG.Models.Presentations.M11.Model := hsimple
      letI : Finite CFSG.Models.Presentations.M11.Model := hfinite
      exact BoundedDataMathieuSmall.m11
    by_cases h12 : s = .m12
    · subst h12
      letI : IsSimpleGroup CFSG.Models.Presentations.M12.Model := hsimple
      letI : Finite CFSG.Models.Presentations.M12.Model := hfinite
      exact BoundedDataMathieuSmall.m12
    have hr : Remaining (.sporadic s) := by
      cases s <;> first | exact trivial | exact absurd rfl h11 | exact absurd rfl h12
    exact h hr

/-- The budget for primitive groups, from the data of the finite simple groups. -/
theorem primitiveBudget
    (hdata : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬IsMulCommutative S → SimpleData S ∨ BoundedData S) :
    PrimitiveBudget := by
  intro G Y _ _ _ _ _ hprimitive hY
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D | P⟩ := PrimitiveSocleRawStructure.publishedONanScottStructure G Y
  · rcases hdata D.Simple D.noncommutative with h | h
    · exact nonaffine_budget D h hY
    · exact nonaffine_budget_of_bounded D h hY
  · exact PrimitiveAffineBudget.affine_budget P hprimitive hY

end SymmetricSubgroupAsymptotics.PrimitiveBudgetAssembly
