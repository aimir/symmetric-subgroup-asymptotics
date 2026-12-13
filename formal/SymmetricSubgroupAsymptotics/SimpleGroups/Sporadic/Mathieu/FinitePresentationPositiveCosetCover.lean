import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationCompleteCosetCover

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FinitePresentationPositiveCosetCover
open FinitePresentationCosetLink FinitePresentationCompleteCosetCover
variable {ι G : Type*} [Group G] (H : Subgroup G) (g : ι → G)

theorem eval_invRev (w : Word ι) : eval g (FreeGroup.invRev w) = (eval g w)⁻¹ := by
  unfold eval
  rw [← FreeGroup.inv_mk,map_inv]

/-- An actual right-coset edge supplies its inverse edge, using only subgroup
inverse closure. No finite permutation table or normality assumption enters. -/
theorem inverse_step {u v a : Word ι} (h : Link H g (u ++ a) v) :
    Link H g (v ++ FreeGroup.invRev a) u := by
  have hh := H.inv_mem h
  change (eval g (u ++ a) * (eval g v)⁻¹)⁻¹ ∈ H at hh
  change eval g (v ++ FreeGroup.invRev a) * (eval g u)⁻¹ ∈ H
  rw [eval_append,eval_invRev]
  simpa only [eval_append,mul_inv_rev,inv_inv,mul_assoc] using hh

/-- Only positive signed-letter edges are stored. The literal finite `next`
maps must be permutations; their inverse edges are supplied by inverse_step. -/
structure PositiveCertificate {n : ℕ} (reps : Fin n → Word ι) where
  initial : ∃ i,Link H g [] (reps i)
  next : ι → Equiv.Perm (Fin n)
  positive : ∀ i a,Link H g (reps i ++ [(a,true)]) (reps (next a i))

def toCertificate {n : ℕ} (reps : Fin n → Word ι)
    (C : PositiveCertificate H g reps) : Certificate H g reps where
  initial := C.initial
  edges := by
    intro i a
    rcases a with ⟨a,b⟩
    cases b with
    | false =>
      let j := (C.next a).symm i
      have h := inverse_step H g (C.positive j a)
      refine ⟨j,?_⟩
      simpa [j,FreeGroup.invRev] using h
    | true => exact ⟨C.next a i,C.positive i a⟩

end SymmetricSubgroupAsymptotics.FinitePresentationPositiveCosetCover
