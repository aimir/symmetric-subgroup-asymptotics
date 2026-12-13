import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiGTwoNaturalD4ProjectiveInjection
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiD4OriginalAdjointGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalFieldCovariance
import CFSG.HardMathSupport.Seitz.TrialityOdd.Inner.D4G2All
import CFSG.LieType.Chevalley.RootCharacterKernelProduct
import CFSG.LieType.Chevalley.TwistUnipotent
import Lean.Elab.Tactic.Omega

/-! The original G2 source enters projective natural D4 injectively, then
the actual D4 adjoint group. Its image is precisely the pure-triality
fixed group, proved on both signed orbit families. Pinned all-characteristic
D4→G2 restriction gives the actual G2 group in characteristic three. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.TauCetiGTwoOriginalAdjointGroup
open TauCeti CFSG.Models.Chevalley CFSGSerreModelRootGeneration
open TauCetiGTwoNaturalD4ProjectiveInjection CFSGGTwoSerreMatrices CFSGGTwoD4Inclusion
open CFSGOrthogonalDOriginalProjectiveEquivalenceAllFields CFSGOrthogonalDOriginalFieldCovariance
open CFSGOrthogonalDBinaryElements
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.RankThree.PartTwo.KFacts CFSG.HardMathSupport.Seitz.TrialityOdd.Inner
private instance : NeZero Tag.D4.rank := by
  change NeZero 4
  infer_instance
private instance : NeZero Tag.G2.rank := by
  change NeZero 2
  infer_instance

variable (K : Type) [Field K] [Finite K]

def d4ProjectiveEquivAdjoint : CFSGOrthogonalDSerreMatrices.elementaryProjective K 4 ≃*
    adjointGroup .D4 K :=
  (sourceEquivElementaryProjective K 0).symm.trans
    (TauCetiD4OriginalAdjointGroup.originalEquivAdjoint K)

theorem d4ProjectiveEquivAdjoint_root (neg : Bool) (i : Fin 4) (c : K) :
    d4ProjectiveEquivAdjoint K (matrixRoot K 0 neg i c) =
      TauCetiD4OriginalAdjointGroup.adjointRoot K neg i c := by
  have h := congrArg (sourceEquivElementaryProjective K 0).symm
    (sourceEquiv_root K 0 neg i c)
  have hi : (sourceEquivElementaryProjective K 0).symm (matrixRoot K 0 neg i c) =
      modelRoot (CartanMatrix.D 4) K neg i c :=
    h.symm.trans ((sourceEquivElementaryProjective K 0).symm_apply_apply _)
  exact (congrArg (TauCetiD4OriginalAdjointGroup.originalEquivAdjoint K) hi).trans
    (TauCetiD4OriginalAdjointGroup.originalEquivAdjoint_root K neg i c)

def sourceMap : Model CartanMatrix.G₂ K →* ModGL .D4 K :=
  (adjointGroup .D4 K).subtype.comp
    ((d4ProjectiveEquivAdjoint K).toMonoidHom.comp (sourceIntoProjective K))

def nativeOrbit (neg : Bool) (i : Fin 2) (c : K) : ModGL .D4 K :=
  if neg then g2OrbitYUnit K (Fin.rev i) c else g2OrbitXUnit K (Fin.rev i) c

omit [Finite K] in
private theorem nativeOrbit_outer (neg : Bool) (c : K) :
    nativeOrbit K neg 0 c =
      if neg then yUnit .D4 K 0 c * yUnit .D4 K 1 c * yUnit .D4 K 3 c
      else xUnit .D4 K 0 c * xUnit .D4 K 1 c * xUnit .D4 K 3 c := by
  cases neg
  · change [xUnit .D4 K 0 c, xUnit .D4 K 1 c, xUnit .D4 K 3 c].prod = _
    simp [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  · change [yUnit .D4 K 0 c, yUnit .D4 K 1 c, yUnit .D4 K 3 c].prod = _
    simp [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

omit [Finite K] in
private theorem nativeOrbit_central (neg : Bool) (c : K) :
    nativeOrbit K neg 1 c = if neg then yUnit .D4 K 2 c else xUnit .D4 K 2 c := by
  cases neg
  · change [xUnit .D4 K 2 c].prod = _
    simp [List.prod_cons, List.prod_nil, mul_one]
  · change [yUnit .D4 K 2 c].prod = _
    simp [List.prod_cons, List.prod_nil, mul_one]

private theorem native_y_commute {τ : Tag} {K : Type} [Field K] {i j : Fin τ.rank} (hij : i ≠ j)
    (h0 : τ.cartan i j = 0) (c d : K) : Commute (yUnit τ K i c) (yUnit τ K j d) := by
  have hne : (-Pi.single i 1 : Fin τ.rank → ℤ) ≠ -Pi.single j 1 := fun h => by
    have := congrFun h i
    simp [hij] at this
  have hne' : (-Pi.single i 1 : Fin τ.rank → ℤ) ≠ -(-Pi.single j 1) := fun h => by
    have := congrFun h i
    simp [hij] at this
  have hcomm := commute_of_forall_not_isRoot (isRoot_neg_single τ i) (isRoot_neg_single τ j) hne
    hne' (fun a b ha hb h => by
      have e : a • (-Pi.single i 1 : Fin τ.rank → ℤ) + b • (-Pi.single j 1) =
          -(a • Pi.single i 1 + b • Pi.single j 1) := by
        rw [smul_neg, smul_neg, neg_add]
      rw [e, isRoot_neg_iff] at h
      exact not_isRoot_nsmul_single_add_nsmul_single hij h0 ha hb h) K
  rw [← pinnedX_neg_single, ← pinnedX_neg_single]
  exact hcomm _ (mem_rootSubgroup.2 ⟨c, rfl⟩) _ (mem_rootSubgroup.2 ⟨d, rfl⟩)


omit [Finite K] in
private theorem reverse_negative_outer (c : K) :
    yUnit .D4 K 3 c * yUnit .D4 K 1 c * yUnit .D4 K 0 c =
      yUnit .D4 K 0 c * yUnit .D4 K 1 c * yUnit .D4 K 3 c := by
  have h01 : Commute (yUnit .D4 K 0 c) (yUnit .D4 K 1 c) :=
    native_y_commute (by decide) (by rfl) c c
  have h03 : Commute (yUnit .D4 K 0 c) (yUnit .D4 K 3 c) :=
    native_y_commute (by decide) (by rfl) c c
  have h13 : Commute (yUnit .D4 K 1 c) (yUnit .D4 K 3 c) :=
    native_y_commute (by decide) (by rfl) c c
  rw [mul_assoc, h01.symm.eq, ← mul_assoc, h03.symm.eq, mul_assoc, h13.symm.eq, ← mul_assoc]

theorem sourceMap_root (neg : Bool) (i : Fin 2) (c : K) :
    sourceMap K (modelRoot CartanMatrix.G₂ K neg i c) = nativeOrbit K neg i c := by
  change (d4ProjectiveEquivAdjoint K (naturalIntoProjective K
    (CFSGGTwoOriginalNaturalEquivalence.modelEquivNatural K
      (modelRoot CartanMatrix.G₂ K neg i c)))).val = _
  rw [CFSGGTwoOriginalNaturalEquivalence.modelEquivNatural_root]
  change (d4ProjectiveEquivAdjoint K
    (QuotientGroup.mk' (Subgroup.center (CFSGOrthogonalDSerreMatrices.elementaryRootGroup K 4))
      (naturalIntoD4 K (naturalRoot K neg i c)))).val = _
  rw [naturalIntoD4_root]
  fin_cases i <;> cases neg
  · change (d4ProjectiveEquivAdjoint K
      (matrixRoot K 0 false 0 c * matrixRoot K 0 false 2 c * matrixRoot K 0 false 3 c)).val = _
    simp only [map_mul, Subgroup.coe_mul, d4ProjectiveEquivAdjoint_root]
    change xUnit .D4 K 0 c * xUnit .D4 K 1 c * xUnit .D4 K 3 c = nativeOrbit K false 0 c
    exact (nativeOrbit_outer K false c).symm
  · change (d4ProjectiveEquivAdjoint K
      (matrixRoot K 0 true 3 c * matrixRoot K 0 true 2 c * matrixRoot K 0 true 0 c)).val = _
    simp only [map_mul, Subgroup.coe_mul, d4ProjectiveEquivAdjoint_root]
    change yUnit .D4 K 3 c * yUnit .D4 K 1 c * yUnit .D4 K 0 c = nativeOrbit K true 0 c
    exact (reverse_negative_outer K c).trans (nativeOrbit_outer K true c).symm
  · change (d4ProjectiveEquivAdjoint K (matrixRoot K 0 false 1 c)).val = _
    rw [d4ProjectiveEquivAdjoint_root]
    change xUnit .D4 K 2 c = nativeOrbit K false 1 c
    exact (nativeOrbit_central K false c).symm
  · change (d4ProjectiveEquivAdjoint K (matrixRoot K 0 true 1 c)).val = _
    rw [d4ProjectiveEquivAdjoint_root]
    change yUnit .D4 K 2 c = nativeOrbit K true 1 c
    exact (nativeOrbit_central K true c).symm

theorem sourceMap_injective : Function.Injective (sourceMap K) := by
  intro g h he
  apply sourceIntoProjective_injective K
  apply (d4ProjectiveEquivAdjoint K).injective
  exact Subtype.ext he

theorem sourceMap_mem_fixed (g : Model CartanMatrix.G₂ K) :
    sourceMap K g ∈ twistedFixedGroup .D4 K (RingHom.id K) := by
  have hle : Subgroup.closure (rootSet CartanMatrix.G₂ K) ≤
      (twistedFixedGroup .D4 K (RingHom.id K)).comap (sourceMap K) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨neg, i, c, rfl⟩
    change sourceMap K (modelRoot CartanMatrix.G₂ K neg i c) ∈ twistedFixedGroup .D4 K (RingHom.id K)
    rw [sourceMap_root]
    cases neg
    · exact g2OrbitXUnit_mem _ _
    · exact g2OrbitYUnit_mem _ _
  apply hle
  rw [rootSet_generate]
  trivial

theorem fixed_le_sourceMap_range :
    twistedFixedGroup .D4 K (RingHom.id K) ≤ (sourceMap K).range := by
  rw [d4_twistedFixedGroup_id_eq_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, c, rfl | rfl⟩
  · refine ⟨modelRoot CartanMatrix.G₂ K false (Fin.rev j) c, ?_⟩
    have h := sourceMap_root K false (Fin.rev j) c
    change sourceMap K (modelRoot CartanMatrix.G₂ K false (Fin.rev j) c) =
      g2OrbitXUnit K (Fin.rev (Fin.rev j)) c at h
    exact h.trans (congrArg (fun a : Fin 2 => g2OrbitXUnit K a c) (Fin.rev_rev j))
  · refine ⟨modelRoot CartanMatrix.G₂ K true (Fin.rev j) c, ?_⟩
    have h := sourceMap_root K true (Fin.rev j) c
    change sourceMap K (modelRoot CartanMatrix.G₂ K true (Fin.rev j) c) =
      g2OrbitYUnit K (Fin.rev (Fin.rev j)) c at h
    exact h.trans (congrArg (fun a : Fin 2 => g2OrbitYUnit K a c) (Fin.rev_rev j))

def sourceToNativeFixed : Model CartanMatrix.G₂ K →*
    twistedFixedGroup .D4 K (RingHom.id K) :=
  (sourceMap K).codRestrict _ (sourceMap_mem_fixed K)

def sourceEquivNativeFixed : Model CartanMatrix.G₂ K ≃*
    twistedFixedGroup .D4 K (RingHom.id K) :=
  MulEquiv.ofBijective (sourceToNativeFixed K)
    ⟨by
      intro x y he
      have hxy := congrArg
        (fun z : twistedFixedGroup .D4 K (RingHom.id K) => z.val) he
      change sourceMap K x = sourceMap K y at hxy
      exact sourceMap_injective K hxy, fun g => by
      obtain ⟨x, hx⟩ := fixed_le_sourceMap_range K g.property
      exact ⟨x, Subtype.ext hx⟩⟩

variable [CharP K 3]

theorem three_le_card : (3 : ℕ∞) ≤ ENat.card K := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨n, _, hn⟩ := FiniteField.card K 3
  have h3 : 3 ≤ 3 ^ (n : ℕ) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt n.pos)
    rw [ha, pow_succ]
    have hp : 0 < 3 ^ a := pow_pos (by decide) a
    omega
  rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hn]
  exact_mod_cast h3

def originalEquivAdjoint : Model CartanMatrix.G₂ K ≃* adjointGroup .G2 K :=
  (sourceEquivNativeFixed K).trans (d4FixedG2EquivAll K (three_le_card K))

def adjointRoot (neg : Bool) (i : Fin 2) (c : K) : adjointGroup .G2 K :=
  ⟨if neg then yUnit .G2 K (Fin.rev i) c else xUnit .G2 K (Fin.rev i) c, by
    cases neg
    · exact xUnit_mem_adjointGroup (τ := .G2) _ _
    · exact yUnit_mem_adjointGroup (τ := .G2) _ _⟩

theorem originalEquivAdjoint_root (neg : Bool) (i : Fin 2) (c : K) :
    originalEquivAdjoint K (modelRoot CartanMatrix.G₂ K neg i c) = adjointRoot K neg i c := by
  apply Subtype.ext
  cases neg
  · have he : sourceToNativeFixed K (modelRoot CartanMatrix.G₂ K false i c) =
        ⟨g2OrbitXUnit K (Fin.rev i) c, g2OrbitXUnit_mem _ _⟩ :=
      Subtype.ext (sourceMap_root K false i c)
    change d4FixedToG2 K (sourceToNativeFixed K (modelRoot CartanMatrix.G₂ K false i c)) = _
    rw [he]
    exact d4FixedToG2_g2OrbitXUnitAll _ _
  · have he : sourceToNativeFixed K (modelRoot CartanMatrix.G₂ K true i c) =
        ⟨g2OrbitYUnit K (Fin.rev i) c, g2OrbitYUnit_mem _ _⟩ :=
      Subtype.ext (sourceMap_root K true i c)
    change d4FixedToG2 K (sourceToNativeFixed K (modelRoot CartanMatrix.G₂ K true i c)) = _
    rw [he]
    exact d4FixedToG2_g2OrbitYUnitAll _ _

end SymmetricSubgroupAsymptotics.TauCetiGTwoOriginalAdjointGroup
