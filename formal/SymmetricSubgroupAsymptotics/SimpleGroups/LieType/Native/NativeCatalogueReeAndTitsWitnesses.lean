import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCatalogueWithNativeGTwoFFour
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiReeGTwoOldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiReeFFourAndTitsOldModels

/-! Concrete available constructor witnesses only. This module makes no
classification or final T1 claim and takes no remaining-carrier callback. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeCatalogueReeAndTitsWitnesses
open TauCeti CFSGCatalogueWithNativeGTwoFFour

def reeGTwo (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid) :
    ModelWitness (ValidLieTypeIndex.Group (⟨.reeG2 m,hv⟩ : ValidLieTypeIndex)) := by
  have hm : 1 ≤ m := by simpa only [LieTypeIndex.InStandardRange] using hv.1
  let j : CFSG.Index := .reeG2 m hm
  refine ⟨.inl (.inl ⟨j,?old⟩),?equiv⟩
  case old =>
    dsimp only [j]
    intro he
    cases he
  case equiv => exact TauCetiReeGTwoOldModel.equiv m hv

def reeFFour (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    ModelWitness (ValidLieTypeIndex.Group (⟨.reeF4 m,hv⟩ : ValidLieTypeIndex)) := by
  have hm : 1 ≤ m := by simpa only [LieTypeIndex.InStandardRange] using hv.1
  let j : CFSG.Index := .reeF4 m hm
  refine ⟨.inl (.inl ⟨j,?old⟩),?equiv⟩
  case old =>
    dsimp only [j]
    intro he
    cases he
  case equiv => exact TauCetiReeFFourAndTitsOldModels.reeEquiv m hv

def tits (hv : LieTypeIndex.tits.Valid) :
    ModelWitness (ValidLieTypeIndex.Group (⟨.tits,hv⟩ : ValidLieTypeIndex)) := by
  let j : CFSG.Index := .tits
  refine ⟨.inl (.inl ⟨j,?old⟩),?equiv⟩
  case old =>
    dsimp only [j]
    intro he
    cases he
  case equiv => exact TauCetiReeFFourAndTitsOldModels.titsEquiv hv
end SymmetricSubgroupAsymptotics.NativeCatalogueReeAndTitsWitnesses
