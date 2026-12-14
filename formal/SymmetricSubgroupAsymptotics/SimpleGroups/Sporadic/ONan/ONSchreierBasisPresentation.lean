module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONSchreierMatrixAction
public import CFSG.Sporadic.Bridge.Common
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.ONan
public section
set_option maxRecDepth 400000
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ONSchreierBasisPresentation
open Matrix CFSG.Sporadic.ON
open CFSG.Sporadic.Bridge
open SymmetricSubgroupAsymptotics.ONSchreierMatrixAction
abbrev FMatrix := Matrix (Fin 154) (Fin 154) (ZMod 3)
-- These are generic proofs in the inverse basis; no finite lemma is assumed proved.
theorem eq_one_of_fixed_rows (U X : FMatrix) (hXU : X * U = 1)
    (g : J) (hg : ∀ t : Fin 154, g • U t = U t) : g = 1 := by
  apply mat_injective
  rw [mat_one]
  have h := CFSG.Sporadic.ON.Native.eq_smul_one_of_rows hXU (1 : ZMod 3)
    (fun t => by simpa only [CFSG.Sporadic.ON.smul_vec, one_smul] using hg t)
  simpa only [one_smul] using h

theorem eq_of_agree_rows (U X : FMatrix) (hXU : X * U = 1)
    (g h : J) (hgh : ∀ t : Fin 154, g • U t = h • U t) : g = h := by
  have hz : g⁻¹ * h = 1 := eq_one_of_fixed_rows U X hXU (g⁻¹*h) (fun t => by
    rw [mul_smul, ← hgh t, inv_smul_smul])
  exact inv_mul_eq_one.mp hz

-- Actual SAME-J rho is faithful once its actual154 spanning-row binding is supplied.
theorem rho_injective_of_basis (U X : FMatrix) (hXU : X * U = 1)
    (b : Fin 154 → Fin 245520) (hrow : ∀ t, U t = Pq (b t).val) :
    Function.Injective rho := by
  intro g h heq
  apply eq_of_agree_rows U X hXU g h
  intro t
  rw [hrow t, ← rho_apply g (b t), ← rho_apply h (b t), heq]

abbrev fixedPresentation := TauCeti.Sporadic.onanPresentation

theorem relators_of_basis_checks (U X : FMatrix) (hXU : X * U = 1)
    (img : ℕ → J)
    (hc : ∀ v ∈ fixedPresentation.relatorLetters,
      ∀ t : Fin 154, wordProd img v • U t = U t) :
    ∀ v ∈ fixedPresentation.relatorLetters, wordProd img v = 1 := by
  intro v hv
  exact eq_one_of_fixed_rows U X hXU (wordProd img v) (hc v hv)

noncomputable def toJ (img : ℕ → J)
    (hrel : ∀ v ∈ fixedPresentation.relatorLetters, wordProd img v = 1) :
    fixedPresentation.Group →* J := presHom fixedPresentation img hrel

theorem surjective_of_recovery (img : ℕ → J)
    (hrel : ∀ v ∈ fixedPresentation.relatorLetters, wordProd img v = 1)
    (wa wb : List (ℕ × Bool))
    (hwa : ∀ l ∈ wa, l.1 < fixedPresentation.generatorCount)
    (hwb : ∀ l ∈ wb, l.1 < fixedPresentation.generatorCount)
    (ha : wordProd img wa = ga) (hb : wordProd img wb = gb) :
    Function.Surjective (toJ img hrel) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_gab, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · refine ⟨wordProd (presGen fixedPresentation) wa, ?_⟩
    exact (presHom_wordProd fixedPresentation img hrel wa hwa).trans ha
  · refine ⟨wordProd (presGen fixedPresentation) wb, ?_⟩
    exact (presHom_wordProd fixedPresentation img hrel wb hwb).trans hb

-- Fixed classifier carrier, not an intermediate word-program namespace.
private theorem fixed_presentation_defeq : TauCeti.SporadicName.ONan.presentation =
    fixedPresentation := rfl

theorem fixed_presentation : TauCeti.SporadicName.ONan.presentation =
    fixedPresentation := fixed_presentation_defeq
end SymmetricSubgroupAsymptotics.ONSchreierBasisPresentation
end
