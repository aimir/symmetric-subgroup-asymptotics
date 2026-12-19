module

public import SymmetricSubgroupAsymptotics.GroupTheory.SylowEpimorphismRestriction
public import SymmetricSubgroupAsymptotics.Binary.CyclicOrbitBinarySignNormalGenerators
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-! Actual Sylow and conjugation-kernel bridge for a normal cubic line.
The block-kernel injectivity input is precisely the structural endpoint
of the monomial subquotient lemma, not a normal-generator bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.RankOneCubicSylowCentralizer

abbrev Cubic := Multiplicative (ZMod 3)

def cubicGenerator : Cubic := Multiplicative.ofAdd 1

private theorem cubic_cover : ∀ z : Cubic, ∃ n : Fin 3, cubicGenerator^n.val=z := by
  decide +kernel

/-- Automorphisms of an actual cubic line are determined by the image of
one actual generator, which has only two nonidentity possibilities. -/
theorem automorphism_card_le_two {K : Type} [Group K] (e : K ≃* Cubic) :
    Nat.card (MulAut K)≤2 := by
  let u := e.symm cubicGenerator
  have hu : u≠1 := by
    intro h
    have he := congrArg e h
    have hn : cubicGenerator≠1 := by decide +kernel
    exact hn (by simpa only [u,MulEquiv.apply_symm_apply,map_one] using! he)
  let eval : MulAut K → {z : Cubic // z≠1} := fun f =>
    ⟨e (f u),by
      intro h
      have hf : f u=1 := e.injective (by simpa only [map_one] using! h)
      exact hu (f.injective (by simpa only [map_one] using! hf))⟩
  have hinj : Function.Injective eval := by
    intro f g he
    have hfg : f u=g u := e.injective (congrArg Subtype.val he)
    apply MulEquiv.ext
    intro x
    obtain ⟨n,hn⟩ := cubic_cover (e x)
    have hx : x=u^n.val := by
      apply e.injective
      simpa only [u,map_pow,MulEquiv.apply_symm_apply] using! hn.symm
    rw [hx,map_pow,map_pow,hfg]
  letI : Finite (MulAut K) := Finite.of_injective eval hinj
  have hcard : Nat.card {z : Cubic // z≠1}=2 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  exact (Nat.card_le_card_of_injective eval hinj).trans_eq hcard

end SymmetricSubgroupAsymptotics.RankOneCubicSylowCentralizer
