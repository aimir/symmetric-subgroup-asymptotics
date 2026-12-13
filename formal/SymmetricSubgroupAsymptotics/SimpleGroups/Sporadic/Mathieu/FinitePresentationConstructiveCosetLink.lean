import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationCosetLink

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FinitePresentationConstructiveCosetLink
open FinitePresentationCosetLink
variable {ι σ G : Type*} [Group G] (H : Subgroup G) (g : ι → G) (h : σ → H)

/-- The subgroup discrepancy is an explicit word in actual subgroup elements,
not only a proposition that it belongs to H. No finiteness is assumed. -/
def Witness (u v : Word ι) (w : Word σ) : Prop :=
  eval g u * (eval g v)⁻¹ = (eval (G := H) h w : G)

private theorem eval_invRev {A : Type*} [Group A] (f : σ → A) (w : Word σ) :
    eval f (FreeGroup.invRev w) = (eval f w)⁻¹ := by
  unfold eval
  rw [← FreeGroup.inv_mk,map_inv]

theorem toLink {u v : Word ι} {w : Word σ} (q : Witness H g h u v w) : Link H g u v := by
  change eval g u * (eval g v)⁻¹ ∈ H
  rw [q]
  exact (eval (G := H) h w).property

theorem free [DecidableEq ι] (u v : Word ι)
    (q : FreeGroup.reduce u = FreeGroup.reduce v) : Witness H g h u v [] := by
  unfold Witness
  simp only [eval_eq_of_reduce_eq g u v q,mul_inv_cancel,eval_nil,Subgroup.coe_one]

theorem subgroup (u : Word ι) (w : Word σ) (q : eval g u = (eval (G := H) h w : G)) :
    Witness H g h u [] w := by
  simpa only [Witness,eval_nil,inv_one,mul_one] using q

theorem relator (r ctx : Word ι) (hr : eval g r=1) :
    Witness H g h (ctx ++ r) ctx [] := by
  unfold Witness
  simp only [eval_append,hr,mul_one,mul_inv_cancel,eval_nil,Subgroup.coe_one]

theorem symm {u v : Word ι} {w : Word σ} (q : Witness H g h u v w) :
    Witness H g h v u (FreeGroup.invRev w) := by
  unfold Witness at q ⊢
  rw [eval_invRev]
  change eval g v * (eval g u)⁻¹ = ((eval (G := H) h w : G))⁻¹
  rw [←q]
  group

theorem trans {u v z : Word ι} {a b : Word σ}
    (p : Witness H g h u v a) (q : Witness H g h v z b) :
    Witness H g h u z (a ++ b) := by
  unfold Witness at p q ⊢
  rw [eval_append]
  change eval g u * (eval g z)⁻¹ = (eval (G := H) h a : G) * (eval (G := H) h b : G)
  rw [←p,←q]
  group

theorem right {u v : Word ι} {a : Word σ} (p : Witness H g h u v a) (w : Word ι) :
    Witness H g h (u ++ w) (v ++ w) a := by
  unfold Witness at p ⊢
  rw [eval_append,eval_append]
  calc
    (eval g u * eval g w) * (eval g v * eval g w)⁻¹ =
        eval g u * (eval g v)⁻¹ := by group
    _ = (eval (G := H) h a : G) := p

theorem reduce_endpoints [DecidableEq ι] {u v : Word ι} {a : Word σ}
    (p : Witness H g h u v a) :
    Witness H g h (FreeGroup.reduce u) (FreeGroup.reduce v) a := by
  simpa only [Witness,eval_reduce] using p

end SymmetricSubgroupAsymptotics.FinitePresentationConstructiveCosetLink
