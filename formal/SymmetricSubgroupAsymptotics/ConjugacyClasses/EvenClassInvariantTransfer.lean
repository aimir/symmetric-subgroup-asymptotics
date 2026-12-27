module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassInvariantSums
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassFractions

@[expose] public section

/-!
# The mean of an isomorphism invariant over the conjugacy classes, even degree

Let `f` be an isomorphism invariant with `|f| ≤ B` on the groups of order at most `(2R)!`. Choose
a conjugacy class of subgroups of `S_{2R}` uniformly. If the class form of T1 holds, the mean of
`f` over the classes is the class model mean of `f` up to `O(B 2^{-cR})`
(`even_classInvariantMean_transfer_of_classT1`). In the class model, a profile `p` of rank `R` is
chosen with probability proportional to its class weight, a subspace `U` of `F_2^R` uniformly,
and `f` is evaluated at the canonical model subgroup over `U` (`evenClassInvariantModelMean`).

The sum of `f` over the classes of one critical profile is the sum over the orbits of the profile
symmetries on its full model subgroups. These split into canonical and noncanonical ones
(`sum_orbitProfile_orbits_split`). On the canonical ones, the symmetries with identity linear map
fix every subgroup, so the orbit sum is the class weight times the sum over the canonical
subgroups, up to `B` times the excess of the canonical class count
(`canonicalOrbits_invariant_sub_le`). The noncanonical orbits and the subspaces whose canonical
model subgroup is not full cost at most `B` times their number. So the error of one profile is
`B` times the error of its class count (`criticalProfileInvariantClasses_sub_le`), and the sum
over the profiles is bounded as for the class count (`evenCriticalClasses_invariantSum_error`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
open Filter

namespace SymmetricSubgroupAsymptotics

open MulAction

variable {f : ∀ (G : Type) [Group G], ℝ}

/-! ### Splitting the orbits of a natural family -/

section Split

variable {ι : Type} {Ω : ι → Type} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  [Finite ι] [∀ i, Finite (Ω i)]

/-- The orbit sum of an invariant times the order of the symmetry group is the sum weighted by
the stabilizer orders. -/
theorem sum_orbits_relabel_mul {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (hnatural : OrbitProfileFamilyNatural Ω m U P) [Fintype {K // P K}]
    (hf : IsGroupInvariant f) :
    (∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hnatural), f q.out.1) *
        Nat.card (orbitProfileSymmetries Ω m U) =
      ∑ K : {K // P K}, (Nat.card {w : orbitProfileSymmetries Ω m U //
        relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1} : ℝ) * f K.1 := by
  letI := orbitProfileSymmetriesAction hnatural
  rw [sum_orbits_mul_card_eq_sum_stabilizer_mul (A := orbitProfileSymmetries Ω m U)
    (fun K : {K // P K} ↦ f K.1)
    (fun w K ↦ hf.relabel (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hst : Nat.card (stabilizer (orbitProfileSymmetries Ω m U) K) =
      Nat.card {w : orbitProfileSymmetries Ω m U //
        relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ mem_stabilizer_iff.trans Subtype.ext_iff)
  rw [hst]

/-- The orbit sum of an invariant over a natural family is the sum of its orbit sums over two
complementary natural subfamilies. -/
theorem sum_orbitProfile_orbits_split {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (C : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop)
    (hP : OrbitProfileFamilyNatural Ω m U P)
    (hPC : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ C K)
    (hPN : OrbitProfileFamilyNatural Ω m U fun K ↦ P K ∧ ¬ C K) (hf : IsGroupInvariant f) :
    ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K} _
        (orbitProfileSymmetriesAction hP), f q.out.1 =
      ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K ∧ C K} _
          (orbitProfileSymmetriesAction hPC), f q.out.1 +
        ∑ᶠ q : @orbitRel.Quotient (orbitProfileSymmetries Ω m U) {K // P K ∧ ¬ C K} _
          (orbitProfileSymmetriesAction hPN), f q.out.1 := by
  classical
  letI : Fintype {K // P K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ C K} := Fintype.ofFinite _
  letI : Fintype {K // P K ∧ ¬ C K} := Fintype.ofFinite _
  have hA : (0 : ℝ) < Nat.card (orbitProfileSymmetries Ω m U) := by exact_mod_cast Nat.card_pos
  apply mul_right_cancel₀ hA.ne'
  rw [add_mul, sum_orbits_relabel_mul hP hf, sum_orbits_relabel_mul hPC hf,
    sum_orbits_relabel_mul hPN hf,
    ← Fintype.sum_subtype_add_sum_subtype (fun K : {K // P K} ↦ C K.1)
      (fun K : {K // P K} ↦ (Nat.card {w : orbitProfileSymmetries Ω m U //
        relabelSubgroup (w : Equiv.Perm (OrbitProfilePoints Ω m)) K.1 = K.1} : ℝ) * f K.1)]
  congr 1
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P C) _ _ fun K ↦ rfl
  · exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter P fun K ↦ ¬ C K) _ _
      fun K ↦ rfl

end Split

/-! ### One critical profile -/

/-- The sum of `f` over the classes of full model subgroups of one critical profile. -/
def criticalProfileInvariantClasses (p : CriticalProfile) (f : ∀ (G : Type) [Group G], ℝ) : ℝ :=
  ∑ᶠ q : @orbitRel.Quotient
      (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
      {K // OrbitProfileFull (m := p.multiplicity) criticalActionSubgroup 1 K} _
      (orbitProfileSymmetriesAction
        (orbitProfileFull_family_natural p.multiplicity criticalActionSubgroup)),
    f q.out.1

/-- The sum of `f` over the canonical model subgroups of all subspaces of `F_2^R`. -/
def criticalProfileModelSum (p : CriticalProfile) (f : ∀ (G : Type) [Group G], ℝ) : ℝ :=
  ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
    f (canonicalLift (criticalOccurrenceProductQuotient p) U)

/-- On the canonical full subgroups, the orbit sum of `f` is the class weight times the sum of `f`,
up to `B` times the excess of the canonical class count. -/
theorem canonicalOrbits_invariant_sub_le (p : CriticalProfile) (hf : IsGroupInvariant f) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * p.rank).factorial → |f G| ≤ B) :
    |(∑ᶠ q : @orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (profileCanonicalAction criticalBinaryQuotients), f q.out.1) -
      (p.classWeight : ℝ) *
        ∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients, f K.1| ≤
      B * ((Nat.card (@orbitRel.Quotient
          (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
          (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
          (profileCanonicalAction criticalBinaryQuotients)) : ℝ) -
        (p.classWeight : ℝ) * Nat.card (CriticalCanonicalModelSubgroups p)) := by
  classical
  letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  letI : Fintype (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) :=
    Fintype.ofFinite _
  letI : Fintype (orbitProfileSymmetries criticalActionPoints p.multiplicity
    criticalActionSubgroup) := Fintype.ofFinite _
  let T : Finset (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) :=
    Finset.univ.filter (fun w ↦ profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id)
  have hfixT : ∀ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
      ∀ w ∈ T, w • K = K := by
    intro K w hw
    have hw' := (Finset.mem_filter.mp hw).2
    apply Subtype.ext
    change relabelSubgroup
      (w : Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) K.1 = K.1
    rw [← coordinatePerm_symm w]
    exact relabel_eq_self_of_profileLinear_eq criticalBinaryQuotients _ hw' K.2.1 K.2.2
  have hTW : (T.card : ℝ) / Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) = p.classWeight := by
    have h1 : T.card = Nat.card {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup //
          profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card {w : orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup //
          profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
        Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
      Nat.card_congr ((orbitProfileSymmetriesEquiv criticalActionPoints p.multiplicity
        criticalActionSubgroup).symm.subtypeEquiv fun w ↦ Iff.rfl)
    rw [h1, h2, ← identityCoordinates_div_card p, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
  have hBK : ∀ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
      |f K.1| ≤ B := fun K ↦ hB _ (criticalModel_card_le p K.1)
  have h := abs_sum_orbits_sub_le
    (A := orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
    (fun K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ↦ f K.1)
    (fun w K ↦ hf.relabel (w : Equiv.Perm (OrbitProfilePoints criticalActionPoints
      p.multiplicity)) K.1) B hBK T hfixT
  rw [hTW] at h
  have hcard : (Fintype.card (ProfileCanonicalSubgroups (m := p.multiplicity)
      criticalBinaryQuotients) : ℝ) = Nat.card (CriticalCanonicalModelSubgroups p) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast profileCanonicalSubgroups_card_eq p
  rw [hcard] at h
  rw [finsum_eq_sum_of_fintype (fun K : ProfileCanonicalSubgroups (m := p.multiplicity)
    criticalBinaryQuotients ↦ f K.1)]
  exact h

/-- The canonical full model subgroups, as the canonical critical model subgroups. -/
def profileCanonicalEquivCritical (p : CriticalProfile) :
    ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients ≃
      CriticalCanonicalModelSubgroups p where
  toFun K := ⟨⟨K.1, K.2.1⟩, (profileCanonical_iff_critical p ⟨K.1, K.2.1⟩).mp K.2.2⟩
  invFun H := ⟨H.1.1, H.1.2, (profileCanonical_iff_critical p H.1).mpr H.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The subspaces whose canonical model subgroup projects onto every local group. -/
def CanonicalLiftFull (p : CriticalProfile) (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2)) :
    Prop :=
  ∀ x, (canonicalLift (criticalOccurrenceProductQuotient p) U).map
    (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤

/-- The sum of `f` over the canonical full model subgroups is its sum over the subspaces whose
canonical model subgroup is full. -/
theorem canonical_invariantSum_eq (p : CriticalProfile) (hf : IsGroupInvariant f) :
    ∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients, f K.1 =
      ∑ᶠ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // CanonicalLiftFull p U},
        f (canonicalLift (criticalOccurrenceProductQuotient p) U.1) := by
  have hπ : Function.Surjective (criticalOccurrenceProductQuotient p) :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  have h1 : ∑ᶠ K : ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients,
      f K.1 = ∑ᶠ H : CriticalCanonicalModelSubgroups p, f H.1.1 :=
    finsum_comp_equiv (profileCanonicalEquivCritical p) (f := fun H ↦ f H.1.1)
  have h2 : ∑ᶠ H : CriticalCanonicalModelSubgroups p, f H.1.1 =
      ∑ᶠ H : {H : Subgroup (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) //
        (criticalOccurrenceProductQuotient p).ker ≤ H ∧
          ∀ x, H.map (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤}, f H.1 := by
    refine (finsum_congr fun K ↦ ?_).trans
      (finsum_comp_equiv (criticalCanonicalModelEquivOccurrences p) (f := fun H ↦ f H.1))
    exact (criticalModelSubgroupsEquivOccurrences_invariant p hf K.1).symm
  have h3 := finsum_comp_equiv (canonicalLiftFilterEquiv (criticalOccurrenceProductQuotient p) hπ
    (fun H ↦ ∀ x, H.map (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤))
    (f := fun H ↦ f H.1)
  exact h1.trans (h2.trans h3.symm)

/-- The sum of `f` over the subspaces with a full canonical model subgroup is the model sum, up to
`B` times the number of the other subspaces. -/
theorem canonicalLift_invariantSum_sub_le (p : CriticalProfile) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * p.rank).factorial → |f G| ≤ B) :
    |∑ᶠ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // CanonicalLiftFull p U},
        f (canonicalLift (criticalOccurrenceProductQuotient p) U.1) -
      criticalProfileModelSum p f| ≤
      B * ((binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p)) := by
  classical
  have hπ : Function.Surjective (criticalOccurrenceProductQuotient p) :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  letI : Fintype (Submodule (ZMod 2) (Fin p.rank → ZMod 2)) := Fintype.ofFinite _
  have hlift : ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
      |f (canonicalLift (criticalOccurrenceProductQuotient p) U)| ≤ B :=
    fun U ↦ hB _ ((Subgroup.card_le_card_group _).trans (criticalOccurrenceProduct_card_le p))
  have hfull : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // CanonicalLiftFull p U} =
      Nat.card (CriticalCanonicalModelSubgroups p) :=
    Nat.card_congr ((canonicalLiftFilterEquiv (criticalOccurrenceProductQuotient p) hπ
      (fun H ↦ ∀ x, H.map (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤)).trans
      (criticalCanonicalModelEquivOccurrences p).symm)
  have hsplit : (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      ¬ CanonicalLiftFull p U} : ℝ) =
      (binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) := by
    have h := Nat.card_congr (Equiv.sumCompl (CanonicalLiftFull p))
    rw [Nat.card_sum] at h
    unfold binarySubspaceCount
    rw [← h, hfull]
    push_cast
    ring
  have hbad : |∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CanonicalLiftFull p U},
      f (canonicalLift (criticalOccurrenceProductQuotient p) U.1)| ≤
      B * Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ CanonicalLiftFull p U} := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun U _ ↦ hlift U.1)
  unfold criticalProfileModelSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (CanonicalLiftFull p)
      (fun U ↦ f (canonicalLift (criticalOccurrenceProductQuotient p) U)), ← hsplit]
  rw [show ∀ a b : ℝ, a - (a + b) = -b from fun a b ↦ by ring, abs_neg]
  exact hbad

/-- The error of a split class sum from the errors of its parts. -/
theorem abs_weighted_split_le {Φc Φn Sc S w B Oc On can nc full G X Y E K D : ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hG : 0 < G)
    (h1 : |Φc - w * Sc| ≤ B * (Oc - w * can)) (h2 : |Φn| ≤ B * On)
    (h3 : |Sc - S| ≤ B * (G - can))
    (hoc : Oc - w * can ≤ w * (G * X)) (hon : On ≤ w * K * G * D)
    (hfull : |full / G - 1| ≤ Y) (hsplit : full = can + nc) (hnc : nc ≤ E * G * D) :
    |Φc + Φn - w * S| ≤ B * (w * G * (X + Y + (E + K) * D)) := by
  have hfG : G - full ≤ Y * G := by
    have h : full / G - 1 = (full - G) / G := by rw [sub_div, div_self hG.ne']
    rw [h, abs_div, abs_of_pos hG, div_le_iff₀ hG] at hfull
    linarith [(abs_le.mp hfull).1]
  have hGc : G - can ≤ Y * G + E * G * D := by
    rw [hsplit] at hfG
    linarith
  have a1 := mul_le_mul_of_nonneg_left hoc hB
  have a2 := mul_le_mul_of_nonneg_left hon hB
  have a3 := mul_le_mul_of_nonneg_left hGc (mul_nonneg hw hB)
  have h3' : |w * (Sc - S)| ≤ w * B * (G - can) := by
    rw [abs_mul, abs_of_nonneg hw, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hw
  calc |Φc + Φn - w * S| = |(Φc - w * Sc) + Φn + w * (Sc - S)| := by
        congr 1
        ring
    _ ≤ |Φc - w * Sc| + |Φn| + |w * (Sc - S)| := abs_add_three _ _ _
    _ ≤ B * (Oc - w * can) + B * On + w * B * (G - can) := by linarith [h1, h2, h3']
    _ ≤ B * (w * (G * X)) + B * (w * K * G * D) + w * B * (Y * G + E * G * D) := by
        linarith [a1, a2, a3]
    _ = B * (w * G * (X + Y + (E + K) * D)) := by ring

/-- The rigidity error against `G_R`. -/
theorem rigidityError_le_gaussian (p : CriticalProfile) :
    2 * rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4) ≤
      (binaryGaussianSum p.rank : ℝ) * (4 / eulerProduct * (rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2))) := by
  have hφ := euler_positive
  have hB := one_le_rigidityBase p.rank
  have ht0 : 0 ≤ rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hs : 0 ≤ 2 * rigidityBase p.rank *
      (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg ht0 _)
  calc
    _ ≤ 2 * rigidityBase p.rank *
          (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
          (2 * (binaryGaussianSum p.rank : ℝ) / eulerProduct) :=
      mul_le_mul_of_nonneg_left (two_pow_quadratic_le p.rank) hs
    _ = _ := by ring

/-- The sum of `f` over the classes of one critical profile is its class weight times the model
sum, up to `B` times the error of the class count of the profile. -/
theorem criticalProfileInvariantClasses_sub_le (R : ℕ) (p : CriticalProfile) (hp : p.rank = R)
    (a C : ℝ)
    (hfull : |(Nat.card (CriticalModelSubgroups p) : ℝ) / (binaryGaussianSum R : ℝ) - 1| ≤
      C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) + (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))))
    (hR : 2 ≤ R)
    (hP : rigidityBase R ^ 33 * ((24 : ℝ) * R) ^ 8 ≤ (2 : ℝ) ^ ((R : ℝ) / 32))
    (ha : 72 * ((24 : ℝ) * R) ^ 256 ≤ (2 : ℝ) ^ a)
    (hf : IsGroupInvariant f) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) :
    |criticalProfileInvariantClasses p f - (p.classWeight : ℝ) * criticalProfileModelSum p f| ≤
      B * ((p.classWeight : ℝ) * binaryGaussianSum R *
        (4 / eulerProduct *
            (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
          C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
          (C + exceptionalGaussianConstant / eulerProduct + criticalNoncanonicalConstant R a) *
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
  subst hp
  have hR1 : 1 ≤ p.rank := by omega
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hw := classWeight_nonneg p
  have hG : (0 : ℝ) < binaryGaussianSum p.rank := by exact_mod_cast binaryGaussianSum_pos p.rank
  have hGs : (binaryGaussianSum p.rank : ℝ) = binarySubspaceCount p.rank := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum p.rank).symm
  -- The class counts.
  have hcan := criticalCanonicalClasses_sub_le p (rigidity_le_one hR1 hP)
    (canonical_small_of_le hR1 hP)
  have hnon := criticalNoncanonicalClasses_le p a hR (rigidity_le_one hR1 hP)
    (noncanonical_small_of_le hR1 hP) ha
  have hoc := ((abs_le.mp hcan).2).trans
    (mul_le_mul_of_nonneg_left (rigidityError_le_gaussian p) hw)
  -- The invariant sums.
  have hsplit := sum_orbitProfile_orbits_split (ProfileCanonical criticalBinaryQuotients)
    (orbitProfileFull_family_natural p.multiplicity criticalActionSubgroup)
    (profileCanonicalFull_natural criticalBinaryQuotients)
    (profileNoncanonicalFull_natural criticalBinaryQuotients) hf
  have h1 := canonicalOrbits_invariant_sub_le p hf B hB
  have h2 : |∑ᶠ q : @orbitRel.Quotient
      (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
      (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
      (profileNoncanonicalAction criticalBinaryQuotients), f q.out.1| ≤
      B * Nat.card (@orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (profileNoncanonicalAction criticalBinaryQuotients)) := by
    haveI : Finite (@orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileNoncanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) _
        (profileNoncanonicalAction criticalBinaryQuotients)) :=
      Quotient.finite _
    exact finsum_abs_le_card _ B fun q ↦ hB _ (criticalModel_card_le p q.out.1)
  have h3 := canonicalLift_invariantSum_sub_le p B hB
  rw [← canonical_invariantSum_eq p hf] at h3
  rw [← hGs] at h3
  have hfull' : (Nat.card (CriticalModelSubgroups p) : ℝ) =
      Nat.card (CriticalCanonicalModelSubgroups p) +
        Nat.card (CriticalNoncanonicalModelSubgroups p) := by
    exact_mod_cast criticalModelSubgroups_card_split p
  unfold criticalProfileInvariantClasses
  rw [hsplit]
  refine (abs_weighted_split_le hB0 hw hG h1 h2 h3 hoc hnon hfull hfull'
    (criticalNoncanonicalModelSubgroups_card_le p)).trans (le_of_eq ?_)
  ring

/-! ### All critical profiles -/

/-- The sum of `f` over the classes of even critical subgroups is the sum over the profiles. -/
theorem evenCriticalClasses_invariantSum (R : ℕ) (hf : IsGroupInvariant f) :
    ∑ᶠ c : EvenCriticalClasses R, f c.1.out =
      ∑ p ∈ criticalProfiles R, criticalProfileInvariantClasses p f := by
  have hm : Function.Injective (fun p : (criticalProfiles R) ↦ p.1.multiplicity) :=
    fun p q h ↦ Subtype.ext (CriticalProfile.multiplicity_injective h)
  refine (sum_assembledOrbitProfilesClasses
    (X := Fin (2 * R))
    (P := fun p ↦ OrbitProfileFull (m := p.1.multiplicity) criticalActionSubgroup 1)
    hm (fun _ _ h ↦ h) criticalAction_transitive criticalAction_types_separated
    (fun c ↦ f c.out)).trans ?_
  rw [← Finset.sum_coe_sort (criticalProfiles R)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcard : Nat.card (OrbitProfilePoints criticalActionPoints p.1.multiplicity) = 2 * R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [p.1.physical_degree, (mem_criticalProfiles R p.1).mp p.2]
  exact sum_assembledOrbitProfileClasses (fun _ h ↦ h)
    (orbitProfileFull_family_natural p.1.multiplicity criticalActionSubgroup)
    criticalAction_transitive criticalAction_types_separated (Finite.equivFinOfCardEq hcard) hf

/-- Errors of the profiles, summed against the class weights. -/
theorem sum_profile_weighted_error_le {s : Finset CriticalProfile} (o w S D : CriticalProfile → ℝ)
    {G Z V B : ℝ} (h : ∀ p ∈ s, |o p - w p * S p| ≤ B * (w p * G * (Z + V * D p))) :
    |∑ p ∈ s, o p - ∑ p ∈ s, w p * S p| ≤
      B * (G * Z * ∑ p ∈ s, w p + G * V * ∑ p ∈ s, w p * D p) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The sum of `f` over the classes of even critical subgroups of `S_{2R}` is the class model sum
up to `O(B 2^{-R/64} G_R c̃_R)`. -/
theorem evenCriticalClasses_invariantSum_error :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      |∑ᶠ c : EvenCriticalClasses R, f c.1.out -
          ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * criticalProfileModelSum p f| ≤
        B * (K * (2 : ℝ) ^ (-(R : ℝ) / 64) * ((binaryGaussianSum R : ℝ) * classCoefficient R)) := by
  obtain ⟨C, hC, N₁, -, hfull⟩ := criticalModelSubgroups_relative_error
  obtain ⟨A, hA, hcoef⟩ := perturbedClassCoefficient_le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_rigidityBase_pow_le.and eventually_parameter_le)
  have hφ := euler_positive
  have hEGC := exceptionalGaussianConstant_pos
  have hH := halfLatticeGaussianSum_pos
  refine ⟨evenCriticalClassConstant A C, by unfold evenCriticalClassConstant; positivity,
    max (max N₁ N₂) 25, fun R hR f hf B hB ↦ ?_⟩
  have hR₁ : N₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR₂ : N₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR25 : 25 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨hP, ha⟩ := hN₂ R hR₂
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hKn : 0 ≤ criticalNoncanonicalConstant R (criticalClassParameter R) := by
    unfold criticalNoncanonicalConstant
    have hB' : 0 ≤ rigidityBase R := le_trans zero_le_one (one_le_rigidityBase R)
    positivity
  have hsum := sum_profile_weighted_error_le (s := criticalProfiles R)
    (fun p ↦ criticalProfileInvariantClasses p f) (fun p ↦ (p.classWeight : ℝ))
    (fun p ↦ criticalProfileModelSum p f)
    (fun p ↦ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) (G := (binaryGaussianSum R : ℝ))
    (Z := 4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)))
    (V := C + exceptionalGaussianConstant / eulerProduct +
      criticalNoncanonicalConstant R (criticalClassParameter R)) (B := B) fun p hp ↦ by
      have hpR := (mem_criticalProfiles R p).mp hp
      refine criticalProfileInvariantClasses_sub_le R p hpR (criticalClassParameter R) C ?_
        (by omega) hP ha hf B hB
      have h := hfull p (by rw [hpR]; exact hR₁)
      rw [hpR] at h
      exact h
  beta_reduce at hsum
  rw [← evenCriticalClasses_invariantSum R hf] at hsum
  have hw : ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) = classCoefficient R := rfl
  rw [hw] at hsum
  have hV : (0 : ℝ) ≤ (binaryGaussianSum R : ℝ) *
      (C + exceptionalGaussianConstant / eulerProduct +
        criticalNoncanonicalConstant R (criticalClassParameter R)) := by
    positivity
  have hcoefR := mul_le_mul_of_nonneg_left (hcoef R) hV
  have herr := criticalClassError_le hR25 hA.le hC.le hP
  have hc := classCoefficient_pos R
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hB0)
  have hGc : 0 ≤ (binaryGaussianSum R : ℝ) * classCoefficient R := (mul_pos hG hc).le
  calc (binaryGaussianSum R : ℝ) *
        (4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2))) * classCoefficient R +
        (binaryGaussianSum R : ℝ) * (C + exceptionalGaussianConstant / eulerProduct +
          criticalNoncanonicalConstant R (criticalClassParameter R)) *
          ∑ p ∈ criticalProfiles R,
            (p.classWeight : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))
      ≤ (binaryGaussianSum R : ℝ) *
        (4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2))) * classCoefficient R +
        (binaryGaussianSum R : ℝ) * (C + exceptionalGaussianConstant / eulerProduct +
          criticalNoncanonicalConstant R (criticalClassParameter R)) *
          (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16) * classCoefficient R) := by
        linarith [hcoefR]
    _ = ((binaryGaussianSum R : ℝ) * classCoefficient R) *
        (4 / eulerProduct *
          (rigidityBase R * (rigidityBase R * (2 : ℝ) ^ (-(R : ℝ) / 16)) ^ ((1 : ℝ) / 2)) +
        C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2)) +
        (C + exceptionalGaussianConstant / eulerProduct +
          criticalNoncanonicalConstant R (criticalClassParameter R)) *
          (A * (2 : ℝ) ^ (-(3 * (R : ℝ)) / 16))) := by ring
    _ ≤ ((binaryGaussianSum R : ℝ) * classCoefficient R) *
        (evenCriticalClassConstant A C * (2 : ℝ) ^ (-(R : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_left herr hGc
    _ = _ := by ring

/-! ### The transfer -/

/-- The sum of `f` over the conjugacy classes of subgroups of `S_n`: `∑_H |N(H)|/n! f(H)`. -/
def classInvariantSum (n : ℕ) (f : ∀ (G : Type) [Group G], ℝ) : ℝ :=
  ∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), classTerm 0 H * f H

/-- The class model mean of `f` at degree `2R`: the mean of `f` of the canonical model subgroup
over `U`, with the profile `p` of rank `R` chosen with probability proportional to its class
weight and the subspace `U` of `F_2^R` uniformly. -/
def evenClassInvariantModelMean (R : ℕ) (f : ∀ (G : Type) [Group G], ℝ) : ℝ :=
  (∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * criticalProfileModelSum p f) /
    ((binaryGaussianSum R : ℝ) * classCoefficient R)

theorem evenClassInvariantModelMean_abs_le (R : ℕ) (f : ∀ (G : Type) [Group G], ℝ) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) :
    |evenClassInvariantModelMean R f| ≤ B := by
  unfold evenClassInvariantModelMean
  have hc := classCoefficient_pos R
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  rw [abs_div, abs_of_pos (mul_pos hG hc), div_le_iff₀ (mul_pos hG hc)]
  calc _ ≤ ∑ p ∈ criticalProfiles R,
        |(p.classWeight : ℝ) * criticalProfileModelSum p f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * (B * binaryGaussianSum R) := by
        apply Finset.sum_le_sum
        intro p hp
        have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
        have hw := classWeight_nonneg p
        rw [abs_mul, abs_of_nonneg hw]
        refine mul_le_mul_of_nonneg_left ?_ hw
        have h := finsum_abs_le_card
          (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦
            f (canonicalLift (criticalOccurrenceProductQuotient p) U)) B
          (fun U ↦ hB _ ((Subgroup.card_le_card_group _).trans
            (by rw [← hr]; exact criticalOccurrenceProduct_card_le p)))
        have hcard : (Nat.card (Submodule (ZMod 2) (Fin p.rank → ZMod 2)) : ℝ) =
            binaryGaussianSum R := by
          have h0 := binarySubspaceCount_eq_gaussianSum p.rank
          unfold binarySubspaceCount at h0
          rw [← hr]
          exact_mod_cast h0
        rw [hcard] at h
        exact h
    _ = B * (binaryGaussianSum R * classCoefficient R) := by
        rw [← Finset.sum_mul]
        change classCoefficient R * (B * binaryGaussianSum R) = _
        ring

/-- The critical subgroups of `S_{2R}` are closed under relabelling. -/
theorem isCriticalSubgroup_even_relabel (R : ℕ) (σ : Equiv.Perm (Fin (2 * R)))
    (H : Subgroup (Equiv.Perm (Fin (2 * R)))) (hH : IsCriticalSubgroup (2 * R) H) :
    IsCriticalSubgroup (2 * R) (relabelSubgroup σ H) :=
  (isCriticalSubgroup_relabel_iff _ σ H).mpr hH

/-- The classes met by the critical subgroups of `S_{2R}` are the even critical classes. -/
theorem familyClasses_critical_even (R : ℕ) :
    familyClasses (IsCriticalSubgroup (2 * R)) = EvenCriticalClasses R := by
  ext c
  constructor
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨J, rfl⟩ := (isCriticalSubgroup_even_iff R H).mp hH
    exact ⟨J, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.val, (isCriticalSubgroup_even_iff R _).mpr ⟨J, rfl⟩, rfl⟩

/-- The class sum over the critical subgroups of `S_{2R}` is the sum over the even critical
classes. -/
theorem criticalClassInvariantSum_even (R : ℕ) (hf : IsGroupInvariant f) :
    ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) // IsCriticalSubgroup (2 * R) H},
        classTerm 0 H.1 * f H.1 =
      ∑ᶠ c : EvenCriticalClasses R, f c.1.out := by
  rw [sum_classTerm_mul_eq (IsCriticalSubgroup (2 * R)) (isCriticalSubgroup_even_relabel R) hf,
    familyClasses_critical_even]

/-- The class sum over the noncritical subgroups is at most `B` times the number of their
classes. -/
theorem noncriticalClassInvariantSum_abs_le (n : ℕ) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ n.factorial → |f G| ≤ B) :
    |∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H},
        classTerm 0 H.1 * f H.1| ≤
      B * Nat.card (familyClasses (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
        ¬ IsCriticalSubgroup n H)) := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H} :=
    Fintype.ofFinite _
  rw [noncriticalClasses_card_eq]
  unfold remainderClassMoment
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ ↦ ?_)
  have hH : |f H.1| ≤ B := by
    refine hB _ ?_
    calc Nat.card H.1 ≤ Nat.card (Equiv.Perm (Fin n)) := Subgroup.card_le_card_group _
      _ = _ := by rw [Nat.card_perm, Nat.card_fin]
  rw [abs_mul, abs_of_nonneg (classTerm_nonneg 0 H.1), mul_comm B]
  exact mul_le_mul_of_nonneg_left hH (classTerm_nonneg 0 H.1)

/-- The class sum splits into the critical and the noncritical subgroups. -/
theorem classInvariantSum_split (n : ℕ) (f : ∀ (G : Type) [Group G], ℝ) :
    classInvariantSum n f =
      ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // IsCriticalSubgroup n H},
          classTerm 0 H.1 * f H.1 +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H},
          classTerm 0 H.1 * f H.1 := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold classInvariantSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_subtype_add_sum_subtype (IsCriticalSubgroup n)
    (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ classTerm 0 H * f H)).symm

/-- If the class form of T1 holds, the mean of `f` over the conjugacy classes of subgroups of
`S_{2R}` is the class model mean up to `O(B 2^{-cR})`, for every isomorphism invariant `f` with
`|f| ≤ B` on the finite groups of order at most `(2R)!`. -/
theorem even_classInvariantMean_transfer_of_classT1 (hT : ClassT1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      |classInvariantSum (2 * R) f / subgroupClassCount (2 * R) -
          evenClassInvariantModelMean R f| ≤ K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c1, K1, hc1, hK1, N1, hnon⟩ := noncriticalClassCount_le_of_classT1 hT
  obtain ⟨cT, KT, hcT, hKT, NT, hTn⟩ := hT
  obtain ⟨K2, hK2, N2, hcrit⟩ := evenCriticalClasses_invariantSum_error
  obtain ⟨Nh, hNh⟩ := eventually_small (K := KT) (by linarith : (0 : ℝ) < 2 * cT)
  set c : ℝ := min (min (2 * c1) (2 * cT)) (1 / 64) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hc1' : c ≤ 2 * c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : c ≤ 2 * cT := (min_le_left _ _).trans (min_le_right _ _)
  have hc64 : c ≤ 1 / 64 := min_le_right _ _
  refine ⟨c, K1 + 2 * K2 + 2 * KT, hc0, by linarith,
    max (max NT N1) (max N2 Nh), fun R hR f hf B hB ↦ ?_⟩
  have hm1 : NT ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hm2 : N1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR2 : N2 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hRh : Nh ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have hRT : NT ≤ 2 * R := by omega
  have hR1 : N1 ≤ 2 * R := by omega
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hcast : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  set s : ℝ := (subgroupClassCount (2 * R) : ℝ) with hs
  set L : ℝ := classBenchmark 0 (2 * R) with hLdef
  set μ := evenClassInvariantModelMean R f with hμ
  have hs0 : 0 < s := by
    have h : 0 < subgroupClassCount (2 * R) :=
      Nat.card_pos_iff.mpr ⟨⟨subgroupConjClass ⊥⟩, inferInstance⟩
    rw [hs]
    exact_mod_cast h
  have hc := classCoefficient_pos R
  have hG : (0 : ℝ) < binaryGaussianSum R := by exact_mod_cast binaryGaussianSum_pos R
  have hL : L = (binaryGaussianSum R : ℝ) * classCoefficient R := classBenchmark_zero_even R
  have hL0 : 0 < L := by rw [hL]; exact mul_pos hG hc
  have hLμ : L * μ = ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * criticalProfileModelSum p f := by
    have hGc0 : (binaryGaussianSum R : ℝ) * classCoefficient R ≠ 0 := (mul_pos hG hc).ne'
    rw [hμ, evenClassInvariantModelMean, hL, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hGc0
  have hnc := noncriticalClassInvariantSum_abs_le (2 * R) B hB
  have hnc' := hnon (2 * R) hR1
  rw [hcast] at hnc'
  have hcr := hcrit R hR2 hf B hB
  rw [← criticalClassInvariantSum_even R hf] at hcr
  have hA : |classInvariantSum (2 * R) f - L * μ| ≤
      B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R))) * s + B * (K2 * (2 : ℝ) ^ (-(R : ℝ) / 64)) * L := by
    rw [classInvariantSum_split, hLμ]
    have hid : ∀ x y z : ℝ, x + y - z = (x - z) + y := fun x y z ↦ by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) // IsCriticalSubgroup (2 * R) H},
          classTerm 0 H.1 * f H.1 -
        ∑ p ∈ criticalProfiles R, (p.classWeight : ℝ) * criticalProfileModelSum p f| ≤
        B * (K2 * (2 : ℝ) ^ (-(R : ℝ) / 64)) * L := by
      refine hcr.trans (le_of_eq ?_)
      rw [hL]
      ring
    have h2 := mul_le_mul_of_nonneg_left hnc' hB0
    have h3 : B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R)) * (subgroupClassCount (2 * R) : ℝ)) =
        B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R))) * s := by rw [hs]; ring
    linarith [hnc]
  have hTR := hTn (2 * R) hRT
  rw [hcast] at hTR
  have hsmall : KT * (2 : ℝ) ^ (-(2 * cT) * R) ≤ 1 / 2 := hNh R hRh
  have hTR' : |s / L - 1| ≤ KT * (2 : ℝ) ^ (-(2 * cT) * R) := by
    rw [show -(2 * cT) * (R : ℝ) = -cT * (2 * R) by ring]
    exact hTR
  have hμB : |μ| ≤ B := evenClassInvariantModelMean_abs_le R f B hB
  have he₂0 : 0 ≤ K2 * (2 : ℝ) ^ (-(R : ℝ) / 64) := mul_nonneg hK2.le (by positivity)
  have hmain := transfer_algebra hs0 hL0 hB0 he₂0 hsmall hμB hA hTR'
  refine hmain.trans ?_
  have hx1 : (2 : ℝ) ^ (-c1 * (2 * R)) ≤ (2 : ℝ) ^ (-c * R) := by
    rw [show -c1 * (2 * (R : ℝ)) = -(2 * c1) * R by ring]
    exact two_rpow_mono hR0 hc1'
  have hx2 : (2 : ℝ) ^ (-(2 * cT) * R) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hcT'
  have hx3 : (2 : ℝ) ^ (-(R : ℝ) / 64) ≤ (2 : ℝ) ^ (-c * R) := by
    rw [show -(R : ℝ) / 64 = -(1 / 64) * R by ring]
    exact two_rpow_mono hR0 hc64
  calc B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R)) + 2 * (K2 * (2 : ℝ) ^ (-(R : ℝ) / 64)) +
        2 * (KT * (2 : ℝ) ^ (-(2 * cT) * R)))
      ≤ B * (K1 * (2 : ℝ) ^ (-c * R) + 2 * (K2 * (2 : ℝ) ^ (-c * R)) +
          2 * (KT * (2 : ℝ) ^ (-c * R))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB0
        have := mul_le_mul_of_nonneg_left hx1 hK1.le
        have := mul_le_mul_of_nonneg_left hx2 hKT.le
        have := mul_le_mul_of_nonneg_left hx3 hK2.le
        linarith
    _ = _ := by ring

end SymmetricSubgroupAsymptotics
