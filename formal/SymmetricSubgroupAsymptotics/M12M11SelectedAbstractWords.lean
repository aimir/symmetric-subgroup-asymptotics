import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.M12

/-! Exact selected words in OLD AtlasM12. Only u² is proved here.
The remaining four M11 relators remain genuine abstract proof obligations. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.M12M11SelectedAbstractWords
abbrev G := CFSG.Models.Presentations.M12.Model
def x : G := PresentedGroup.of (0 : Fin 2)
def y : G := PresentedGroup.of (1 : Fin 2)
def u : G := x
def v : G := x * y⁻¹ * x * y * x * y * x * y⁻¹ * x * y⁻¹ * x * y * x * y⁻¹ * x * y

theorem u_square : u^2=1 := by
  have h : PresentedGroup.mk {w | w ∈ CFSG.Models.Presentations.M12.relators}
      ((FreeGroup.of (0 : Fin 2))^2)=1 :=
    PresentedGroup.one_of_mem (by simp [CFSG.Models.Presentations.M12.relators])
  simpa only [map_pow, PresentedGroup.of, u, x] using h

end SymmetricSubgroupAsymptotics.M12M11SelectedAbstractWords
