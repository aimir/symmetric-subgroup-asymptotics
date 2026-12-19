import SymmetricSubgroupAsymptotics.Binary.ElementarySylowEightOrdinaryCFSGReduction

/-! Transport the elementary-Sylow eight-point theorem through the
literal faithful action. The exceptional primitive sporadic action is an
actual point relabeling of this source, not an unrelated failed action.
No rank-four action is mislabeled as a failed half-degree witness. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.ElementarySylowEightFaithfulActionOrdinary

variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X]

def relabelHom (e : X ≃ Fin 8) : G →* Equiv.Perm (Fin 8) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)

structure ActualSporadicObstruction where
  points : X ≃ Fin 8
  sylow : Sylow 2 (relabelHom (G := G) points).range
  obstruction : ElementarySylowEightOrdinaryCFSGReduction.PrimitiveSporadicObstruction
    (relabelHom (G := G) points).range sylow

variable [MulAction.IsPretransitive G X]

end SymmetricSubgroupAsymptotics.ElementarySylowEightFaithfulActionOrdinary
