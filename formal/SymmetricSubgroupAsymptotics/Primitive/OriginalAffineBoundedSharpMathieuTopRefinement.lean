import SymmetricSubgroupAsymptotics.Primitive.OriginalAffineBoundedSharpPrimeProductSporadicReduction
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleElementarySylowOrderFourExclusion

/-! The SAME elementary-Sylow top obstruction cannot have the pinned
Mathieu22 factor, since that actual model has an element of order four.
This additional exclusion applies ONLY to the original top witness.
The global failed-half witness remains unchanged with its nine proved
prime-product exclusions; no elementary-Sylow property is inferred for it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpMathieuTopRefinement
open TraceySharpHalfDegreeNumerics
open OriginalAffineBoundedSharpPrimeProductSporadicReduction

abbrev MathieuFreeActualTopObstruction {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] :=
  {w : RefinedActualTopObstruction (G := G) (X := X) //
    w.val.obstruction.sporadic ≠ CFSG.Sporadic.m22}

private def modelEquivMathieu (s : CFSG.Sporadic) (hs : s = CFSG.Sporadic.m22) :
    s.Model ≃* CFSG.Models.Mathieu22 := by
  subst s
  exact MulEquiv.refl _

def refine_actual_top {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X]
    (w : RefinedActualTopObstruction (G := G) (X := X)) :
    MathieuFreeActualTopObstruction (G := G) (X := X) :=
  ⟨w,by
    intro hs
    let v := w.val
    have htag : v.obstruction.sporadic = CFSG.Sporadic.m22 := hs
    let e : v.obstruction.socle.Simple ≃* CFSG.Models.Mathieu22 :=
      v.obstruction.equiv.trans (modelEquivMathieu v.obstruction.sporadic htag)
    exact PrimitiveSocleElementarySylowOrderFourExclusion.not_mathieu_twenty_two
      v.obstruction.socle v.sylow v.obstruction.elementary e⟩

variable {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (block : OriginalMinimalBlock (A := J) x₀) [Fintype block.Points]
    (P : PrimitiveAffineProfile block.Component block.Fibre)

end SymmetricSubgroupAsymptotics.OriginalAffineBoundedSharpMathieuTopRefinement
