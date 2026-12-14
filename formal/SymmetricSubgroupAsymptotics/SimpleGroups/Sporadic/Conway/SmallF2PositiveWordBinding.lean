import CFSG.Sporadic.HS.Chain
import Mathlib.Tactic.Group

/-! All tactics operate with a VARIABLE VecData, never a literal sporadic
matrix/group. Concrete consumers supply only checked BaseFacts and four
definitional equalities of small word/exponent fields. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SmallF2PositiveWordBinding
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native
variable {D : VecData}

def matrixHom (D : VecData) : J D →* Matrix (Fin D.d) (Fin D.d) (ZMod 2) :=
  (Units.coeHom (Matrix (Fin D.d) (Fin D.d) (ZMod 2))).comp (J D).subtype

theorem matrixHom_apply (g : J D) : matrixHom D g =
    (((g : GL (Fin D.d) (ZMod 2))) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) := rfl

theorem a_power (h : BaseFacts D) : a D ^ D.expA = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val,
    Units.val_one, a_val h]
  exact mA_pow h

theorem b_power (h : BaseFacts D) : b D ^ D.expB = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val,
    Units.val_one, b_val h]
  exact mB_pow h

private theorem positive_of_orders {G : Type*} [Group G] (a b : G)
    (ha2 : a ^ 2 = 1) (hb5 : b ^ 5 = 1) :
    a * (b⁻¹ * b⁻¹ * a⁻¹ * b * a * b * b) = a * b ^ 3 * a * b * a * b ^ 2 := by
  have ha : a⁻¹ = a := by
    calc a⁻¹ = a⁻¹ * a ^ 2 := by rw [ha2, mul_one]
         _ = a := by simp only [pow_two]; group
  have hb : b⁻¹ * b⁻¹ = b ^ 3 := by
    calc b⁻¹ * b⁻¹ = b⁻¹ * b⁻¹ * b ^ 5 := by rw [hb5, mul_one]
         _ = b ^ 3 := by group
  rw [ha]
  calc
    _ = a * (b⁻¹ * b⁻¹) * a * b * a * b ^ 2 := by simp only [pow_two, mul_assoc]
    _ = _ := by rw [hb]

theorem positive_group (h : BaseFacts D) (hA : D.expA = 2) (hB : D.expB = 5)
    (hw0 : D.w0 = [1]) (hw1 : D.w1 = [-2, -2, -1, 2, 1, 2, 2]) :
    r0 D * r1 D = a D * b D ^ 3 * a D * b D * a D * b D ^ 2 := by
  have ha : a D ^ 2 = 1 := by simpa only [hA] using a_power h
  have hb : b D ^ 5 = 1 := by simpa only [hB] using b_power h
  have h0 : r0 D = a D := by
    rw [r0, hw0]
    simp only [CFSG.Sporadic.Th.wordG, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, genG, ↓reduceIte, mul_one]
  have gp1 : genG D 1 = a D := rfl
  have gp2 : genG D 2 = b D := rfl
  have gn1 : genG D (-1) = (a D)⁻¹ := rfl
  have gn2 : genG D (-2) = (b D)⁻¹ := rfl
  have h1 : r1 D = (b D)⁻¹ * (b D)⁻¹ * (a D)⁻¹ * b D * a D * b D * b D := by
    rw [r1, hw1]
    simp only [CFSG.Sporadic.Th.wordG, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, gp1, gp2, gn1, gn2, mul_one, mul_assoc]
  rw [h0, h1]
  exact positive_of_orders (a D) (b D) ha hb

theorem matrix_binding (h : BaseFacts D) (hA : D.expA = 2) (hB : D.expB = 5)
    (hw0 : D.w0 = [1]) (hw1 : D.w1 = [-2, -2, -1, 2, 1, 2, 2]) :
    matrixHom D (r0 D * r1 D) =
      mA D * mB D ^ 3 * mA D * mB D * mA D * mB D ^ 2 := by
  have hp := congrArg (matrixHom D) (positive_group h hA hB hw0 hw1)
  simpa only [map_mul, map_pow, matrixHom_apply, a_val h, b_val h] using hp

theorem matrix_coe_binding (h : BaseFacts D) (hA : D.expA = 2) (hB : D.expB = 5)
    (hw0 : D.w0 = [1]) (hw1 : D.w1 = [-2, -2, -1, 2, 1, 2, 2]) :
    ((((r0 D * r1 D : J D) : GL (Fin D.d) (ZMod 2))) :
      Matrix (Fin D.d) (Fin D.d) (ZMod 2)) =
      mA D * mB D ^ 3 * mA D * mB D * mA D * mB D ^ 2 :=
  matrix_binding h hA hB hw0 hw1
end SymmetricSubgroupAsymptotics.SmallF2PositiveWordBinding
