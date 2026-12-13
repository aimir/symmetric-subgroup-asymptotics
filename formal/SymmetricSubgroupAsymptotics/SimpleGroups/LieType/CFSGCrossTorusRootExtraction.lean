module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDGenerationPrimitiveRootSaturation
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGAdditiveRootExtraction

@[expose] public section

/-! Different actual tori may be used in the two commutator positions. -/
set_option autoImplicit false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.CFSGCrossTorusRootExtraction
variable {K G : Type*} [Field K] [Group G]

 theorem cross_commutator (R : K → G)
    (hadd : ∀ a b, R (a+b)=R a*R b) (hzero : R 0=1)
    (T S : G) (l m : K)
    (hT : ∀ a, T*R a*T⁻¹=R (l*a))
    (hS : ∀ a, S*R a*S⁻¹=R (m*a)) (hcomm : Commute T S) :
    ⁅R 1*T*(R 1)⁻¹,S⁆ = R ((1-l)*(1-m)) := by
  have hneg (a : K) : R (-a)=(R a)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← hadd,neg_add_cancel,hzero]
  have he : R 1*T*(R 1)⁻¹=R (1-l)*T := by
    calc
      _ = R 1*(T*R (-1)*T⁻¹)*T := by rw [hneg]; group
      _ = R 1*R (l*(-1))*T := by rw [hT]
      _ = R (1-l)*T := by rw [← hadd]; congr 2 <;> ring
  have he2 : T*S*T⁻¹=S := by rw [hcomm.eq]; group
  rw [he,commutatorElement_def]
  calc
    _ = R (1-l)*(T*S*T⁻¹)*(R (1-l))⁻¹*S⁻¹ := by group
    _ = R (1-l)*(S*R (-(1-l))*S⁻¹) := by rw [he2,hneg]; group
    _ = R (1-l)*R (m*(-(1-l))) := by rw [hS]
    _ = R ((1-l)*(1-m)) := by rw [← hadd]; congr 1 <;> ring

 theorem all_parameters_of_primitive_square_scaling [Finite K]
    (R : K → G) (hzero : R 0=1) (hadd : ∀ a b, R (a+b)=R a*R b)
    (H : Subgroup G) (T : G) (hT : T∈H) (g : Kˣ)
    (hg : ∀ u : Kˣ, u∈Subgroup.zpowers g)
    (hscale : ∀ a, T*R a*T⁻¹=R ((g:K)^2*a))
    (m : K) (hm : m≠0) (hM : R m∈H) : ∀ a, R a∈H := by
  let B := CFSGOrthogonalDGenerationPrimitiveRootSaturation.rootParameters R hzero hadd H
  have hs : ∀ a : K, a∈B → (g:K)^2*a∈B := by
    intro a ha
    change R ((g:K)^2*a)∈H
    rw [← hscale]
    exact H.mul_mem (H.mul_mem hT ha) (H.inv_mem hT)
  have hp : ∀ k : ℕ, m*(g:K)^(2*k)∈B := by
    intro k
    induction k with
    | zero =>
      simpa only [Nat.mul_zero,pow_zero,mul_one] using (show m ∈ B from hM)
    | succ k ih =>
      have he : m*(g:K)^(2*(k+1))=(g:K)^2*(m*(g:K)^(2*k)) := by
        rw [Nat.mul_add,pow_add]
        ring
      rw [he]
      exact hs _ ih
  have hb := CFSGFiniteFieldSquareSpan.eq_top_of_scaled_even_powers B g hg m hm hp
  intro a
  have ha : a∈B := by rw [hb]; trivial
  exact ha

end SymmetricSubgroupAsymptotics.CFSGCrossTorusRootExtraction
