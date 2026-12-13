import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23NativePresentation
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.CFSGFischerTwentyThreeTauCetiOldYEquiv
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23OldNativeFromActual
open CFSG.Sporadic.Fi23

/-- Stated for an abstract group, so that no rewrite unfolds the concrete matrices
(as in `CFSG.Sporadic.Fi24.mul_ne_mul_of_orders`). -/
theorem not_commute_of_orders {G : Type*} [Group G] {x y : G} {m n p : ℕ} (hx : x ^ m = 1)
    (hy : y ^ n = 1) (hp : orderOf (x * y) = p) (hdvd : ¬p ∣ m * n) : ¬Commute x y := by
  intro h
  apply hdvd
  rw [← hp]
  apply orderOf_dvd_of_pow_eq_one
  rw [Commute.mul_pow h (m * n), pow_mul, hx, one_pow, mul_comm m n, pow_mul, hy, one_pow,
    one_mul]

theorem matrix_noncommutative : ¬IsMulCommutative J := fun h =>
  not_commute_of_orders (G := J) a_sq y_pow orderOf_ay (by norm_num)
    ((isMulCommutative_iff.mp h) a y)

/-- Noncommutativity pulls back along an isomorphism. -/
theorem not_isMulCommutative_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hH : ¬IsMulCommutative H) : ¬IsMulCommutative G := fun hc =>
  hH ⟨⟨fun a b => by
    have h := hc.is_comm.comm (e.symm a) (e.symm b)
    simpa using congrArg e h⟩⟩

/-- Generic in the matrix group `K`. Stated for the concrete group `J`, the instance
unification below reaches the maximum recursion depth; the instance is passed explicitly in
`nativeToOld`, as in `HSFiveOriginalNormalizerInstallation.of_native`. -/
def nativeToOldOf {K : Type*} [Group K] (hK : IsSimpleGroup K)
    (eK : CFSG.Blueprint.NativeSporadic.Fi23 ≃* K) (hnK : ¬IsMulCommutative K) :
    CFSG.Blueprint.NativeSporadic.Fi23 ≃* CFSG.Models.Fischer23 := by
  let e : TauCeti.Sporadic.fi23Presentation.Group ≃* K :=
    Fi23NativePresentation.equiv.symm.trans eK
  letI : IsSimpleGroup K := hK
  letI : IsSimpleGroup TauCeti.Sporadic.fi23Presentation.Group := e.isSimpleGroup
  have hn : ¬IsMulCommutative TauCeti.Sporadic.fi23Presentation.Group :=
    not_isMulCommutative_of_equiv e hnK
  exact Fi23NativePresentation.equiv.trans
    (CFSGFischerTwentyThreeTauCetiOldYEquiv.actualEquivOld hn)

def nativeToOld : CFSG.Blueprint.NativeSporadic.Fi23 ≃* CFSG.Models.Fischer23 :=
  @nativeToOldOf J (Subgroup.toGroup _) isSimpleGroup_J fi23EquivJ matrix_noncommutative
end SymmetricSubgroupAsymptotics.Fi23OldNativeFromActual
