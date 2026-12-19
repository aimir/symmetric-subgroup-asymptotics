module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeAFiniteFieldGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassificationTransport
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSporadicGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.CFSGAlternatingGeneration

@[expose] public section

/-! Exact dispatch of the proved literal matrix type-A family. The
pinned model is definitionally PSL_(r+1)(q.Field); its original rank and
small-field guards are retained. The residual callback below removes
precisely type A from the existing concrete generation obligations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.CFSGReduction
open CFSGGeneration

theorem typeA_twoGenerated (r : ℕ) (q : CFSG.PrimePower) (hr : 1≤r)
    (hsmall : r=1→4≤q.order) : TwoGenerated (CFSG.Models.A r q) := by
  have hg : r+1=2→4≤Nat.card q.Field := by
    intro he
    rw [q.card_field]
    exact hsmall (by omega)
  obtain ⟨x,y,hxy⟩ := CFSGTypeAFiniteFieldGeneration.psl_exists_generating_pair
    (F:=q.Field) (r+1) (by omega) hg
  refine ⟨{x,y},?_,Finset.card_le_two⟩
  simpa only [Finset.coe_insert,Finset.coe_singleton] using! hxy

end SymmetricSubgroupAsymptotics.CFSGReduction
