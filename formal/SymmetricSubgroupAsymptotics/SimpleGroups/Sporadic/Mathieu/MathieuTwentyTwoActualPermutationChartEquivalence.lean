import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.MathieuTwentyTwoSelectedChartWords
import SymmetricSubgroupAsymptotics.External.CFSG.Certificates.Mathieu22.Cardinality
import CFSG.Sporadic.Mathieu.M22
import CFSG.Sporadic.Bridge.M22
import Mathlib.SetTheory.Cardinal.Finite

/-! SOURCE ONLY. Requires the primary-produced selected chart/word source.
The literal two word equalities put the conjugated actual native seeds in the
historical permutation subgroup. Both independently proved orders443520 give
an equivalence. NO simplicity/presentation-recognition assumption about the
old group, no classifier callback, and no full group enumeration is used. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.MathieuTwentyTwoActualPermutationChartEquivalence
open MathieuTwentyTwoSelectedChartWords
open CFSG.Certificates.Mathieu22.M22Certificates

abbrev Native := CFSG.Blueprint.NativeSporadic.M22
abbrev Old := CFSG.Models.Mathieu22

def conjugation : Equiv.Perm (Fin 22) →* Equiv.Perm (Fin 22) :=
  (MulAut.conj chart.symm).toMonoidHom

theorem native_le_comap_old : CFSG.Blueprint.NativeSporadic.M22 ≤
    (CFSG.Certificates.Mathieu22.M22Subgroup).comap conjugation := by
  rw [CFSG.Sporadic.Mathieu.m22_eq]
  apply (Subgroup.closure_le _).mpr
  rintro g (rfl|rfl)
  · change chart.symm*CFSG.Sporadic.Mathieu.m22gA*chart∈CFSG.Certificates.Mathieu22.M22Subgroup
    rw [← show nativeA=CFSG.Sporadic.Mathieu.m22gA from rfl,nativeA_word]
    exact Word.eval_mem_M22Subgroup wordA
  · change chart.symm*CFSG.Sporadic.Mathieu.m22gB*chart∈CFSG.Certificates.Mathieu22.M22Subgroup
    rw [← show nativeB=CFSG.Sporadic.Mathieu.m22gB from rfl,nativeB_word]
    exact Word.eval_mem_M22Subgroup wordB

def nativeToOld : Native →* Old where
  toFun g := ⟨conjugation g.val,native_le_comap_old g.property⟩
  map_one' := Subtype.ext conjugation.map_one
  map_mul' g h := Subtype.ext (conjugation.map_mul g.val h.val)

theorem nativeToOld_injective : Function.Injective nativeToOld := by
  intro g h he
  apply Subtype.ext
  exact (MulAut.conj chart.symm).injective (congrArg Subtype.val he)

theorem old_card : Nat.card Old=443520 :=
  CFSG.Certificates.Mathieu22.M22Cardinality.card_M22

def nativeEquivOld : Native ≃* Old :=
  MulEquiv.ofBijective nativeToOld
    ((Nat.bijective_iff_injective_and_card nativeToOld).mpr
      ⟨nativeToOld_injective,CFSG.Sporadic.Mathieu.card_M22.trans old_card.symm⟩)

/-- Actual TauCeti carrier, followed by the explicit coordinate comparison. -/
def actualEquivOld : TauCeti.SporadicName.M22.Group ≃* CFSG.Models.Mathieu22 :=
  (Classical.choice CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv).symm.trans nativeEquivOld

end SymmetricSubgroupAsymptotics.MathieuTwentyTwoActualPermutationChartEquivalence
