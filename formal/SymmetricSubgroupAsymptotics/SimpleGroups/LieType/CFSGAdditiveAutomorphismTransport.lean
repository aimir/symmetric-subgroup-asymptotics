module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public section

/-! Exact transport between automorphisms of an additive group and of
its multiplicative type tag, with the same underlying elements. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGAdditiveAutomorphismTransport
variable (A : Type*) [AddGroup A]

def multiplicativeAddAutEquiv : MulAut (Multiplicative A) ≃* Multiplicative (AddAut A) :=
  MulAutMultiplicative A

end SymmetricSubgroupAsymptotics.CFSGAdditiveAutomorphismTransport
