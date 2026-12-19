module

public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteConjugacyCentralizerCard
public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteConjugacyGeneratorInvariant
public import SymmetricSubgroupAsymptotics.Primitive.Affine.FiniteNormalJoinWordRegistry
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7B6RankTailInstance
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7PairPayload

@[expose] public section

/-!
# Checked six-pair catalogue rows and dispatcher

The finite six-pair work is emitted one physical action at a time.  This
file is the small common target for those action modules and separates two
boundaries:

* a checked literal action contains its actual pair frame, complete class
  cover, and complete normal registry;
* an owner row additionally binds that literal action to one chosen
  pre-`E7` pair representative and supplies the checked quotient certificates
  needed by the B6 source.

The final finite table will contain 182 owner rows.  Catalogue coverage is
kept as a separate published degree-twelve locator, so it cannot conceal a
missing action witness or quotient certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Pointwise

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu

/-- At degree twelve every residual-pair width is arithmetically impossible,
so a six-pair representative lies canonically in the non-pair action index
used by B6. -/
def preE7SixPairNonPairAction
    (p : PreE7PairActionClass 6) : PreE7NonPairActionClass 12 :=
  ⟨p.1, fun d hd => by
    cases d <;>
      norm_num [PreE7ResidualPairCountLabel.pairCount] at hd⟩

@[simp] theorem preE7SixPairNonPairAction_literal
    (p : PreE7PairActionClass 6) :
    preE7NonPairAction 12 (preE7SixPairNonPairAction p) =
      preE7PairAction 6 p :=
  rfl

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
