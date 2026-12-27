module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ProfileClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OrbitCounting
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalNoncanonicalClasses

@[expose] public section

/-!
# Conjugacy classes of even critical subgroups

The stabilizer of a local model under the relabelling action is the same in every natural family
that contains it. So the classes of a natural family split into the classes of two complementary
natural subfamilies (`orbitProfile_orbits_split`). Hence the conjugacy classes of subgroups of
`S_{2R}` with a critical profile of rank `R` are the sum, over the profiles, of the classes of
canonical and of noncanonical full subgroups (`evenCriticalClasses_card`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open MulAction

section Split

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  [Finite ι] [∀ i, Finite (Ω i)]

/-- The orbits of the relabelling action times the order of the symmetry group are the sum of
the stabilizer orders. -/
theorem card_orbits_relabel_mul {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (hnatural : OrbitProfileFamilyNatural Ω m U P) [Fintype {K // P K}] :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural)) *
        Nat.card (orbitProfileSymmetries Ω m U) =
      ∑ K : {K // P K}, Nat.card {w : orbitProfileSymmetries Ω m U //
        relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1} := by
  letI := orbitProfileSymmetriesAction hnatural
  rw [card_orbits_mul_card_eq_sum_stabilizer]
  refine Finset.sum_congr rfl fun K _ ↦ Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  exact mem_stabilizer_iff.trans Subtype.ext_iff

/-- The classes of a natural family are the classes of two complementary natural subfamilies. -/
theorem orbitProfile_orbits_split {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (C : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)
    (hP : OrbitProfileFamilyNatural Ω m U P)
    (hPC : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ C K)
    (hPN : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ ¬ C K) :
    Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hP)) =
      Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K ∧ C K} _
          (orbitProfileSymmetriesAction hPC)) +
        Nat.card (@orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K ∧ ¬ C K} _
          (orbitProfileSymmetriesAction hPN)) := by
  classical
  letI : Fintype {K // P K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ C K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ ¬ C K} := Fintype.ofFinite _
  have hA : 0 < Nat.card (orbitProfileSymmetries Ω m U) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hA
  rw [add_mul, card_orbits_relabel_mul hP, card_orbits_relabel_mul hPC,
    card_orbits_relabel_mul hPN,
    ← Fintype.sum_subtype_add_sum_subtype (fun K : {K // P K} ↦ C K.1)
      (fun K : {K // P K} ↦ Nat.card {w : orbitProfileSymmetries Ω m U //
        relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1})]
  congr 1
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P C) _ _ fun K ↦ rfl
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P fun K ↦ ¬ C K) _ _
      fun K ↦ rfl

end Split

/-- The conjugacy classes of subgroups of `S_{2R}` with a critical profile of rank `R`. -/
abbrev EvenCriticalClasses (R : ℕ) :=
  assembledOrbitProfilesClasses (fun p : (criticalProfiles R) ↦ p.1.multiplicity)
    (fun p ↦ OrbitProfileFull (m := p.1.multiplicity) criticalActionSubgroup 1) (Fin (2 * R))

/-- The classes of even critical subgroups are, over the profiles, the classes of canonical and of
noncanonical full subgroups. -/
theorem evenCriticalClasses_card (R : ℕ) :
    Nat.card (EvenCriticalClasses R) = ∑ p : (criticalProfiles R),
      (Nat.card (@orbitRel.Quotient
          (orbitProfileSymmetries criticalActionPoints p.1.multiplicity criticalActionSubgroup)
          (ProfileCanonicalSubgroups (m := p.1.multiplicity) criticalBinaryQuotients) _
          (profileCanonicalAction criticalBinaryQuotients)) +
        Nat.card (@orbitRel.Quotient
          (orbitProfileSymmetries criticalActionPoints p.1.multiplicity criticalActionSubgroup)
          (ProfileNoncanonicalSubgroups (m := p.1.multiplicity) criticalBinaryQuotients) _
          (profileNoncanonicalAction criticalBinaryQuotients))) := by
  have hm : Function.Injective (fun p : (criticalProfiles R) ↦ p.1.multiplicity) :=
    fun p q h ↦ Subtype.ext (CriticalProfile.multiplicity_injective h)
  rw [assembledOrbitProfilesClasses_card hm (fun _ _ h ↦ h) criticalAction_transitive
    criticalAction_types_separated]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcard : Nat.card (OrbitProfilePoints criticalActionPoints p.1.multiplicity) = 2 * R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [p.1.physical_degree, (mem_criticalProfiles R p.1).mp p.2]
  rw [assembledOrbitProfileClasses_card (fun _ h ↦ h)
    (orbitProfileFull_family_natural p.1.multiplicity criticalActionSubgroup)
    criticalAction_transitive criticalAction_types_separated (Finite.equivFinOfCardEq hcard)]
  exact orbitProfile_orbits_split (ProfileCanonical criticalBinaryQuotients) _ _ _

end SymmetricSubgroupAsymptotics
