module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3InjectiveExplicitHom
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3CfFourPilot
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3TwoGroupsRelations
import all CFSG.Sporadic.Bridge.Common
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co3CfFourSound
open CFSG.KC.Ord CFSG.KS.Ord CFSG.KD.OrdCo3 CertificateChecks.KernelVec.Co3Bound
open Co3CfFourPilot

private theorem gen_eq_presGen (i : Fin 7) : Co3TwoGroupsRelations.gen i =
    CFSG.Sporadic.Bridge.presGen TauCeti.Sporadic.co3Presentation i.val := by
  have hi : i.val < TauCeti.Sporadic.co3Presentation.generatorCount :=
    (Co3TwoGroupsRelations.index i).isLt
  rw [CFSG.Sporadic.Bridge.presGen, dif_pos hi]
  rfl

private theorem matrix_cf_four :
    (ordMat 2 22 6 132 (RH 3) * ordMat 2 22 6 132 (RH 6)) ^ 4 = 1 := by
  have hb : relsBounded [cfWord] 7 = true := by decide +kernel
  have hr : ∀ r < lenRels [cfWord],
      relOK RH (mulR 2 6 132 22 4 L H CM RM) [cfWord] 7 ONE r = true ∨
      ∃ s < r, relDupOK [cfWord] s r = true := by
    intro r h
    have hz : r = 0 := by simp [lenRels, lenL] at h; omega
    subst r
    exact Or.inl cf_four_check
  have hs := (rels_sound (hnb := rfl) consts hroots hinv hb hr).2 cfWord (by simp)
  simpa [cfWord, letM, pow_succ, mul_assoc] using hs

/-- The exact extra relation is proved in the original quotient, using
injectivity of the SAME certificate hom whose generator matrices were checked. -/
theorem cf_four :
    (Co3TwoGroupsRelations.gen 2 * Co3TwoGroupsRelations.gen 5) ^ 4 = 1 := by
  obtain ⟨φ,hinj,images⟩ := Co3InjectiveExplicitHom.exists_injective_with_images
  have hc : (φ (Co3TwoGroupsRelations.gen 2) :
      Matrix (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d)
        (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2)) = ordMat 2 22 6 132 (RH 3) := by
    rw [gen_eq_presGen]
    exact images 2 (by decide)
  have hf : (φ (Co3TwoGroupsRelations.gen 5) :
      Matrix (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d)
        (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2)) = ordMat 2 22 6 132 (RH 6) := by
    rw [gen_eq_presGen]
    exact images 5 (by decide)
  apply hinj
  rw [map_pow, map_mul, map_one]
  apply Units.ext
  change ((φ (Co3TwoGroupsRelations.gen 2) :
      Matrix (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d)
        (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2)) *
    (φ (Co3TwoGroupsRelations.gen 5) :
      Matrix (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d)
        (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2))) ^ 4 = 1
  rw [hc,hf]
  exact matrix_cf_four

end SymmetricSubgroupAsymptotics.Co3CfFourSound
