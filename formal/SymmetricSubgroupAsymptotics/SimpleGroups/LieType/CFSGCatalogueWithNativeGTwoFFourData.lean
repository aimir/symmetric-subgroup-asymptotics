module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithAxiomMonster
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourCarrierData

@[expose] public section

/-! The exact extended classifier interface, separated from its carrier
construction. The index, literal models, and classifier predicate are
unchanged; no classification proof or new premise is introduced here. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGCatalogueWithNativeGTwoFFour
abbrev NativeIndex := CFSGNativeGTwoFFourConsumerInstallers.Index
abbrev Index := Sum CFSGCatalogueWithAxiomMonster.Index NativeIndex

def Model : Index → Type
  | .inl i => CFSGCatalogueWithAxiomMonster.Model i
  | .inr i => CFSGNativeGTwoFFourConsumerInstallers.Model i

instance (i : Index) : Group (Model i) := by cases i <;> dsimp [Model] <;> infer_instance

structure ModelWitness (G : Type) [Group G] where
  index : Index
  equiv : G ≃* Model index

structure Classification : Prop where
  classify : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    ¬IsMulCommutative G → Nonempty (ModelWitness G)

def modelWitness (hclass : Classification) (G : Type) [Group G] [Finite G]
    [IsSimpleGroup G] (hn : ¬IsMulCommutative G) : ModelWitness G :=
  Classical.choice (hclass.classify G hn)

end SymmetricSubgroupAsymptotics.CFSGCatalogueWithNativeGTwoFFour
