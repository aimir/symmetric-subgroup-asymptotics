import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.LinearCentralizerSparseEvaluation
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import SymmetricSubgroupAsymptotics.GroupTheory.CentralizerClassBound
import SymmetricSubgroupAsymptotics.GroupTheory.AbelianActionClassBound
import SymmetricSubgroupAsymptotics.GroupTheory.SemidirectSubgroupOverKernel
import SymmetricSubgroupAsymptotics.GroupTheory.BlockKernelClassBound
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Subgroup.Finite

/-! All subgroups of a semidirect product with an actual binary
five-dimensional translation module satisfy a uniform class bound.
The proper-kernel branch retains the actual projected complement;
the full-kernel branch uses its literal semidirect equivalence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryFiveElementSemidirectClassBound
open SemidirectSubgroupOverKernel

variable {N H : Type*} [CommGroup N] [Group H]

theorem proper_subgroup_card_le_sixteen [Finite N] (hN : Nat.card N=32)
    (K : Subgroup N) (hK : K ≠ ⊤) : Nat.card K ≤ 16 := by
  have hd : Nat.card K ∣ (2 : ℕ)^5 := by
    simpa only [hN, show (2 : ℕ)^5=32 by decide] using! K.card_subgroup_dvd_card
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hi4 : i ≤ 4 := by
    by_contra hn
    have hi5 : i=5 := by omega
    apply hK
    apply K.eq_top_of_card_eq
    simpa only [he, hi5, show (2 : ℕ)^5=32 by decide] using! hN.symm
  calc
    Nat.card K = 2^i := he
    _ ≤ 2^4 := Nat.pow_le_pow_right (by decide) hi4
    _ = 16 := by decide

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) (Additive N)]

def automorphismLinear : MulAut N →* (Additive N ≃ₗ[ZMod p] Additive N) where
  toFun a := { a.toAdditive with map_smul' := fun c x => ZMod.map_smul a.toAdditive c x }
  map_one' := by ext x; rfl
  map_mul' _a _b := by ext x; rfl

theorem automorphismLinear_injective :
    Function.Injective (automorphismLinear (N := N) (p := p)) := by
  intro a b he
  apply MulEquiv.ext
  intro x
  exact congrArg Additive.toMul (DFunLike.congr_fun he (Additive.ofMul x))

private theorem kernel_card_le_intersection [Finite N]
    (φ : H →* MulAut N) (L : Subgroup (N ⋊[φ] H)) :
    Nat.card (((SemidirectProduct.rightHom : (N ⋊[φ] H) →* H).comp L.subtype).ker) ≤
      Nat.card (L.comap (SemidirectProduct.inl : N →* (N ⋊[φ] H))) := by
  let f := (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H).comp L.subtype
  let K := L.comap (SemidirectProduct.inl : N →* (N ⋊[φ] H))
  let d : f.ker → K := fun x => ⟨x.val.val.left, by
    change SemidirectProduct.inl x.val.val.left ∈ L
    have hr : x.val.val.right=1 := x.property
    have he : (SemidirectProduct.inl x.val.val.left : N ⋊[φ] H)=x.val.val := by
      apply SemidirectProduct.ext
      · rfl
      · exact hr.symm
    rw [he]
    exact x.val.property⟩
  apply Nat.card_le_card_of_injective d
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply SemidirectProduct.ext
  · exact congrArg (fun z : K => z.val) he
  · exact (show x.val.val.right=1 from x.property).trans
      (show y.val.val.right=1 from y.property).symm

end SymmetricSubgroupAsymptotics.BinaryFiveElementSemidirectClassBound
