import SymmetricSubgroupAsymptotics.SimpleGroups.SectionIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicBoundedData
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGUnitaryHigherCoupledIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.TauCetiTwistedAOldModel
import CFSG.Adapters.ClassicalCatalogLinearUnitary
import CFSG.Adapters.LieModelSimple
import CFSG.Fischer.Classification.Recognition.PSU6

/-! Proper subgroups of `U₆(2)` have index at least 192. The bound is proved for the twisted group of type `A₅`; the
matrix form of the group is the one in the structure theorems for the Fischer groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.UnitarySixTwoFloor
open SimpleIndexFloor TauCeti CFSG.Assembly.LowTwoRank CFSG.ClassicalModels
open CFSG.Adapters.RankTwoModelTransports

def twoPower : TauCeti.PrimePower := ⟨2, 1, Nat.prime_two, by decide⟩

/-- The group of type `²A₅(2)` is the projective special unitary group. -/
theorem exists_equiv {X : Type} [Group X] (h : CFSG.Blueprint.LieModel X .PSU 6 2 1) :
    Nonempty (X ≃* CFSG.Models.TwistedA 5 (TauCetiUntwistedAOldModel.oldPrimePower twoPower)) := by
  rcases h with ⟨-, hadm, K, hfield, hfinite, hK, ⟨e⟩⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · have hv : (LieTypeIndex.twistedA 5 twoPower).Valid := unitaryCatalog_index_valid 6 2 1 hadm
    letI := hfield
    letI := hfinite
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let L := GaloisField 2 (2 * 1)
    letI : Fintype K := Fintype.ofFinite K
    letI : Fintype L := Fintype.ofFinite L
    have hcard : Fintype.card K = Fintype.card L := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK, GaloisField.card 2 (2 * 1) (by omega),
        ← pow_mul, mul_comm]
    let φ : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
    let e1 := statedProjCongr (glCongr (ι := Fin 6) φ) (glCongr_statedSU φ 6 (2 ^ 1)) (glCongr_statedScalars φ)
    let eT := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 5 twoPower hv
    exact ⟨((e.trans e1).trans eT.symm).trans (TauCetiTwistedAOldModel.classifiedEquivOld 5 twoPower hv)⟩
  all_goals exact absurd h0 (by decide)

theorem floor {X : Type} [Group X] (h : CFSG.Blueprint.LieModel X .PSU 6 2 1) : Floor X 192 := by
  let _ : IsSimpleGroup X := CFSG.Blueprint.LieModel.isSimpleGroup_of_mem_classicalTags (by decide) h
  obtain ⟨e⟩ := exists_equiv h
  let _ : IsSimpleGroup (CFSG.Models.TwistedA 5 (TauCetiUntwistedAOldModel.oldPrimePower twoPower)) :=
    e.symm.isSimpleGroup
  exact SporadicBoundedData.index_transport e fun K hK =>
    CFSGTwistedAUnitaryCoordinates.twistedA_higher_coupled_proper_index 5 (by decide) _ K hK

theorem nontrivial {X : Type} [Group X] (h : CFSG.Blueprint.LieModel X .PSU 6 2 1) : Nontrivial X :=
  (CFSG.Blueprint.LieModel.isSimpleGroup_of_mem_classicalTags (by decide) h).toNontrivial

end SymmetricSubgroupAsymptotics.UnitarySixTwoFloor
