module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3ExplicitHom
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.RangeCardInjective
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3LiteralUpper
public import CFSG.Sporadic.Co3
public import CFSG.Sporadic.Bridge.HomSurj
import all CFSG.Blueprint.NativeSporadic
public section
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co3InjectiveExplicitHom
open TauCeti CFSG.Sporadic.SmallF2 CFSG.KS.Ord CFSG.KD.OrdCo3

def nativeEquiv : CFSG.Blueprint.NativeSporadic.Co3 ≃*
    J CFSG.Sporadic.Co3.Native.co3Data :=
  seedEquiv CFSG.Sporadic.Co3.co3Facts.toBaseFacts

theorem card_J : Nat.card (J CFSG.Sporadic.Co3.Native.co3Data)=495766656000 := by
  rw [←Nat.card_congr nativeEquiv.toEquiv,CFSG.Sporadic.Co3.card_Co3]

theorem exists_injective_with_images :
    ∃ φ : Sporadic.co3Presentation.Group →*
        GL (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2),
      Function.Injective φ ∧ ∀ i (hi : i < 7),
      (φ (CFSG.Sporadic.Bridge.presGen Sporadic.co3Presentation i) :
        Matrix (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d)
          (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2)) =
        ordMat 2 22 6 132 (RH (i + 1)) := by
  letI : Finite Sporadic.co3Presentation.Group := Co3LiteralUpper.co3.1
  obtain ⟨φ,hJ,images⟩ := Co3ExplicitHom.le_range_with_images
  exact ⟨φ, CFSG.Sporadic.Bridge.injective_of_le_range_card φ hJ Co3LiteralUpper.co3.2
    (le_of_eq card_J.symm), images⟩


def nativeToLiteral : CFSG.Blueprint.NativeSporadic.Co3 ≃* Sporadic.co3Presentation.Group := by
  letI : Finite Sporadic.co3Presentation.Group := Co3LiteralUpper.co3.1
  let φ := Classical.choose Co3ExplicitHom.le_range_with_images
  have hJ := (Classical.choose_spec Co3ExplicitHom.le_range_with_images).1
  exact nativeEquiv.trans (Classical.choice
    (CFSG.Sporadic.Bridge.nonempty_mulEquiv_of_le_range φ hJ Co3LiteralUpper.co3.2
      (le_of_eq card_J.symm)))

end SymmetricSubgroupAsymptotics.Co3InjectiveExplicitHom
