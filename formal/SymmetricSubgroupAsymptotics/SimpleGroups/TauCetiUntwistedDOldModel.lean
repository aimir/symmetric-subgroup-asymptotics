import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedDOddOldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields

/-! Actual classified D to the literal original D Serre projective model
in EVERY characteristic. The prior actual natural/fixed-field transport is
reused; the old-side comparison now uses genuine source Lie perfectness
and central-kernel detection, not old simplicity or modular faithfulness. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedDOldModel
open TauCeti CFSG.Models.Chevalley

abbrev oldPrimePower:=TauCetiUntwistedDOddOldModel.oldPrimePower

def equiv (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.D r q).Valid) :
    ValidLieTypeIndex.Group (⟨.D r q,hv⟩ : ValidLieTypeIndex)≃*
      Projective (CartanMatrix.D r) (oldPrimePower q).Field := by
  have hr : 4 ≤ r:=hv.1
  have hs : r-4+4=r:=by omega
  have hOld:=CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields.projectiveEquivElementaryProjective
    (oldPrimePower q).Field (r-4)
  rw [hs] at hOld
  exact (TauCetiUntwistedDOddOldModel.naturalEquiv r q hv).trans hOld.symm

def equivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val=LieTypeIndex.D r q) :
    d.Group≃*Projective (CartanMatrix.D r) (oldPrimePower q).Field := by
  rcases d with ⟨d,hv⟩
  change d=LieTypeIndex.D r q at hd
  subst d
  exact equiv r q hv

end SymmetricSubgroupAsymptotics.TauCetiUntwistedDOldModel
