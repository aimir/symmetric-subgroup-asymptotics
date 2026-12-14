module

public import CFSG.LieType.Chevalley.RootConj
public import CFSG.LieType.Chevalley.SylowOpposition
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGConjugateSubgroupDegree

@[expose] public section

/-! A defining-field lower bound for proper indices in actual native simple
root-matrix groups. Every Tag has a literal Cartan edge -1. Its coroot torus
conjugates all nonzero parameters of the adjacent root, so the checked
Burnside fixed-point argument applies without an order formula or OLD model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeChevalleyFieldIndexLowerBound
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSGConjugateSubgroupDegree MulAction

 def torusNode (τ : Tag) : Fin τ.rank :=
  ⟨0, by cases τ <;> decide⟩
 def rootNode : (τ : Tag) → Fin τ.rank
  | .G2 | .F4 => ⟨1, by decide⟩
  | .D4 | .E6 | .E7 | .E8 => ⟨2, by decide⟩

 theorem edge (τ : Tag) : τ.cartan (torusNode τ) (rootNode τ) = -1 := by
  cases τ <;> decide

variable (τ : Tag) (K : Type) [Field K] [Finite K]

 def rootHom : Multiplicative K →* adjointGroup τ K where
  toFun a := xElement (rootNode τ) a.toAdd
  map_one' := xElement_zero (rootNode τ)
  map_mul' a b := xElement_add (rootNode τ) a.toAdd b.toAdd

 theorem rootHom_injective : Function.Injective (rootHom τ K) := by
  intro a b h
  have he := congrArg (fun g : adjointGroup τ K =>
    ((g : ModGL τ K) : Module.End K (RootModule τ K))) h
  have hab : a.toAdd = b.toAdd := xOp_injective (rootNode τ) he
  exact Multiplicative.toAdd.injective hab

 theorem torus_edge (t : Kˣ) (a : K) :
    torusElement τ K (torusNode τ) t * rootHom τ K (Multiplicative.ofAdd a) *
      (torusElement τ K (torusNode τ) t)⁻¹ =
        rootHom τ K (Multiplicative.ofAdd (((t⁻¹ : Kˣ) : K) * a)) := by
  change torusElement τ K (torusNode τ) t * xElement (rootNode τ) a *
    (torusElement τ K (torusNode τ) t)⁻¹ = _
  rw [torusElement_conj_xElement, edge]
  simp only [zpow_neg_one]
  rfl

 theorem field_card_le_of_root_movement {X : Type*} [Finite X]
    [MulAction (adjointGroup τ K) X]
    (hmove : ∃ x : X, rootHom τ K (Multiplicative.ofAdd 1) • x ≠ x) :
    Nat.card K ≤ Nat.card X := by
  letI : MulAction (Multiplicative K) X := MulAction.compHom X (rootHom τ K)
  rw [← show Nat.card (Multiplicative K) = Nat.card K from Nat.card_congr Multiplicative.toAdd]
  apply card_le_of_constant_fixedBy
    (Nat.card (fixedBy X (rootHom τ K (Multiplicative.ofAdd 1))))
  · intro a ha
    have ha0 : a.toAdd ≠ 0 := by
      intro he
      exact ha (congrArg Multiplicative.ofAdd he)
    let t : Kˣ := (Units.mk0 a.toAdd ha0)⁻¹
    have he := Nat.card_congr (fixedByConjugateEquiv (X := X)
      (rootHom τ K (Multiplicative.ofAdd 1)) (torusElement τ K (torusNode τ) t))
    rw [torus_edge] at he
    have ht : ((t⁻¹ : Kˣ) : K) * (1 : K) = a.toAdd := by
      simp only [t, inv_inv, Units.val_mk0, mul_one]
    rw [ht] at he
    simpa only [MulAction.fixedBy, MulAction.compHom_smul_def] using! he.symm
  · obtain ⟨x, hx⟩ := hmove
    exact ⟨Multiplicative.ofAdd 1, x, hx⟩

 set_option synthInstance.maxHeartbeats 200000 in
 theorem field_card_le_proper_index [IsSimpleGroup (adjointGroup τ K)]
    (H : Subgroup (adjointGroup τ K)) (hH : H ≠ ⊤) : Nat.card K ≤ H.index := by
  letI : Finite (ModGL τ K) := finite_modGL
  change Nat.card K ≤ Nat.card (↥(adjointGroup τ K) ⧸ H)
  apply field_card_le_of_root_movement τ K
  apply exists_moved_coset_of_ne_one H hH
  intro he
  have h := rootHom_injective τ K (he.trans (map_one (rootHom τ K)).symm)
  exact (show (1 : K) ≠ 0 from one_ne_zero)
    (congrArg (fun z : Multiplicative K => z.toAdd) h)

end SymmetricSubgroupAsymptotics.NativeChevalleyFieldIndexLowerBound
