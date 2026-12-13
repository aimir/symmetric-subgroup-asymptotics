import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularRankFiveKAxisCenter
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart24.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart24.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK24Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK24Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK24Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK24Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK24Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK24Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK24Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK24Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK24SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart25.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart25.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK25Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK25Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK25Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK25Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK25Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK25Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK25Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK25Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK25SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart26.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart26.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK26Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK26Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK26Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK26Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK26Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK26Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK26Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK26Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK26SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK27SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart27.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart27.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK27Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK27SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart28.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart28.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK28Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK28Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK28Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK28Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK28Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK28Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK28Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK28Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK28SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart29.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart29.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK29Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK29Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK29Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK29Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK29Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK29Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK29Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK29Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK29SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK30SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart30.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart30.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK30Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK30SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart31.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart31.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK31Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK31Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK31Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK31Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK31Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK31Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK31Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK31Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK31SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 2) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart32.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart32.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 2 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 2 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 2 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 2 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 2 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 2 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 2 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 2 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 2 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 2 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 2 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 2 at hdim
    rw [chart12.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK32Axis13Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart14.space ≤ 2 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 2 at hdim
    rw [chart15.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK32Axis16Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK32Axis17Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart18.space ≤ 2 at hdim
    rw [chart18.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK32Axis19Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK32Axis20Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK32Axis21Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK32Axis22Center.coordinate_capacity
  · exact Or.inr BinaryRegularRankFiveK32Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 2 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 2 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 2 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 2 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 2 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 2 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 2 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 2 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 2 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 2 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 2 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 2 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 2 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 2 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 2 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 2 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 2 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 2 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 2 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 2 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 2 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 2 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 2 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK32SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK33SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart33.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart33.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK33Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK33SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK34SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart34.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart34.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK34Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK34SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK35SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart35.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart35.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK35Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK35SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK36SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart36.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart36.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK36Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK36SmallAxisCover

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK37SmallAxisCover
open BinaryRegularEightNaturalRegistry

theorem envelope (A : Subrepresentation rho)
    (hdim : Module.finrank (ZMod 2) A.toSubmodule ≤ 1) :
    A.toSubmodule=⊥ ∨
      Nat.card {v : V // v ∈ chart37.space ∧ ∀ t : H, rho t v-v ∈ A.toSubmodule} *
        Nat.card {t : H // ∀ v, v ∈ chart37.space → rho t v-v ∈ A.toSubmodule} ≤
          16 * Nat.card A.toSubmodule := by
  obtain ⟨i,rfl⟩ := complete A
  fin_cases i
  · left
    change chart0.space=⊥
    exact le_antisymm (chart0.le_of_basis_mem _ (by intro j; exact Fin.elim0 j)) bot_le
  · change Module.finrank (ZMod 2) chart1.space ≤ 1 at hdim
    rw [chart1.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart2.space ≤ 1 at hdim
    rw [chart2.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart3.space ≤ 1 at hdim
    rw [chart3.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart4.space ≤ 1 at hdim
    rw [chart4.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart5.space ≤ 1 at hdim
    rw [chart5.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart6.space ≤ 1 at hdim
    rw [chart6.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart7.space ≤ 1 at hdim
    rw [chart7.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart8.space ≤ 1 at hdim
    rw [chart8.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart9.space ≤ 1 at hdim
    rw [chart9.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart10.space ≤ 1 at hdim
    rw [chart10.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart11.space ≤ 1 at hdim
    rw [chart11.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart12.space ≤ 1 at hdim
    rw [chart12.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart13.space ≤ 1 at hdim
    rw [chart13.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart14.space ≤ 1 at hdim
    rw [chart14.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart15.space ≤ 1 at hdim
    rw [chart15.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart16.space ≤ 1 at hdim
    rw [chart16.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart17.space ≤ 1 at hdim
    rw [chart17.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart18.space ≤ 1 at hdim
    rw [chart18.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart19.space ≤ 1 at hdim
    rw [chart19.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart20.space ≤ 1 at hdim
    rw [chart20.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart21.space ≤ 1 at hdim
    rw [chart21.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart22.space ≤ 1 at hdim
    rw [chart22.finrank] at hdim
    omega
  · exact Or.inr BinaryRegularRankFiveK37Axis23Center.coordinate_capacity
  · change Module.finrank (ZMod 2) chart24.space ≤ 1 at hdim
    rw [chart24.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart25.space ≤ 1 at hdim
    rw [chart25.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart26.space ≤ 1 at hdim
    rw [chart26.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart27.space ≤ 1 at hdim
    rw [chart27.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart28.space ≤ 1 at hdim
    rw [chart28.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart29.space ≤ 1 at hdim
    rw [chart29.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart30.space ≤ 1 at hdim
    rw [chart30.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart31.space ≤ 1 at hdim
    rw [chart31.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart32.space ≤ 1 at hdim
    rw [chart32.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart33.space ≤ 1 at hdim
    rw [chart33.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart34.space ≤ 1 at hdim
    rw [chart34.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart35.space ≤ 1 at hdim
    rw [chart35.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart36.space ≤ 1 at hdim
    rw [chart36.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart37.space ≤ 1 at hdim
    rw [chart37.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart38.space ≤ 1 at hdim
    rw [chart38.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart39.space ≤ 1 at hdim
    rw [chart39.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart40.space ≤ 1 at hdim
    rw [chart40.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart41.space ≤ 1 at hdim
    rw [chart41.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart42.space ≤ 1 at hdim
    rw [chart42.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart43.space ≤ 1 at hdim
    rw [chart43.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart44.space ≤ 1 at hdim
    rw [chart44.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart45.space ≤ 1 at hdim
    rw [chart45.finrank] at hdim
    omega
  · change Module.finrank (ZMod 2) chart46.space ≤ 1 at hdim
    rw [chart46.finrank] at hdim
    omega

end SymmetricSubgroupAsymptotics.BinaryRegularRankFiveK37SmallAxisCover

end

end
