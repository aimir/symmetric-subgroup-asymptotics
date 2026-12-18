module

public import SymmetricSubgroupAsymptotics.GroupTheory.AlmostAllSubgroupsCritical
public import SymmetricSubgroupAsymptotics.Markers.EvenCriticalLiteral
public import SymmetricSubgroupAsymptotics.Markers.OddCriticalLiteral
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-!
# The structure of critical subgroups

Every orbit of a critical subgroup of `S_n` has length at most 8
(`IsCriticalSubgroup.orbit_ncard_le_eight`). For even `n` a critical subgroup is a 2-group
(`IsCriticalSubgroup.isPGroup_two`), and for odd `n` it is a 2-group or has a nilpotent normal
subgroup of index 2 (`IsCriticalSubgroup.isPGroup_two_or_nilpotent`). By
`card_not_le_of_T1`, T1 gives each of these properties to all but an `O(2^{-cn})` fraction of the
subgroups of `S_n`.

The proofs use the action of a subgroup on each block of a full orbit profile,
`OrbitProfileFullOn.blockHom`.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics

namespace OrbitProfileFullOn

variable {ι X : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
  {e : OrbitProfilePoints Ω m ≃ X} {H : Subgroup (Equiv.Perm X)}

/-- A permutation acts on a block through at most one permutation of the block's points. -/
theorem block_unique (e : OrbitProfilePoints Ω m ≃ X) {i : ι} {j : Fin (m i)}
    {p : Equiv.Perm X} {v w : Equiv.Perm (Ω i)}
    (hv : ∀ x, p (e ⟨i, j, x⟩) = e ⟨i, j, v x⟩) (hw : ∀ x, p (e ⟨i, j, x⟩) = e ⟨i, j, w x⟩) :
    v = w := by
  apply Equiv.ext
  intro x
  have h := e.injective ((hv x).symm.trans (hw x))
  simpa using h

/-- The action of `H` on the block `(i, j)`. -/
def blockHom (hH : OrbitProfileFullOn U e H) (i : ι) (j : Fin (m i)) :
    H →* Equiv.Perm (Ω i) where
  toFun h := ((hH.maps h i j).choose : Equiv.Perm (Ω i))
  map_one' := by
    show ((hH.maps 1 i j).choose : Equiv.Perm (Ω i)) = 1
    exact block_unique e (hH.maps 1 i j).choose_spec (w := 1) (fun x => by simp)
  map_mul' g h := by
    show ((hH.maps (g * h) i j).choose : Equiv.Perm (Ω i)) =
      ((hH.maps g i j).choose : Equiv.Perm (Ω i)) * ((hH.maps h i j).choose : Equiv.Perm (Ω i))
    refine block_unique e (hH.maps (g * h) i j).choose_spec (fun x => ?_)
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, (hH.maps h i j).choose_spec x,
      (hH.maps g i j).choose_spec, Equiv.Perm.mul_apply]

theorem blockHom_apply (hH : OrbitProfileFullOn U e H) (i : ι) (j : Fin (m i)) (h : H)
    (x : Ω i) : (h : Equiv.Perm X) (e ⟨i, j, x⟩) = e ⟨i, j, hH.blockHom i j h x⟩ :=
  (hH.maps h i j).choose_spec x

theorem blockHom_mem (hH : OrbitProfileFullOn U e H) (i : ι) (j : Fin (m i)) (h : H) :
    hH.blockHom i j h ∈ U i :=
  (hH.maps h i j).choose.property

/-- Every element of `U i` is the action on the block `(i, j)` of some element of `H`. -/
theorem exists_blockHom_eq (hH : OrbitProfileFullOn U e H) (i : ι) (j : Fin (m i))
    {u : Equiv.Perm (Ω i)} (hu : u ∈ U i) : ∃ h : H, hH.blockHom i j h = u := by
  obtain ⟨h, hh⟩ := hH.full i j ⟨u, hu⟩
  exact ⟨h, block_unique e (hH.blockHom_apply i j h) hh⟩

/-- An element of `H` that acts trivially on every block is trivial. -/
theorem eq_one_of_blockHom (hH : OrbitProfileFullOn U e H) (h : H)
    (hb : ∀ i j, hH.blockHom i j h = 1) : h = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨⟨i, j, x⟩, rfl⟩ := e.surjective y
  rw [hH.blockHom_apply i j h x, hb i j]
  simp

theorem pow_eq_one (hH : OrbitProfileFullOn U e H) (h : H) {E : ℕ}
    (hb : ∀ i j, hH.blockHom i j h ^ E = 1) : h ^ E = 1 :=
  hH.eq_one_of_blockHom (h ^ E) (fun i j => by rw [map_pow]; exact hb i j)

/-- The orbit of a point lies in the point's block. -/
theorem orbit_subset (hH : OrbitProfileFullOn U e H) (i : ι) (j : Fin (m i)) (x : Ω i) :
    MulAction.orbit H (e ⟨i, j, x⟩) ⊆ Set.range (fun y : Ω i => e ⟨i, j, y⟩) := by
  rintro _ ⟨h, rfl⟩
  exact ⟨hH.blockHom i j h x, (hH.blockHom_apply i j h x).symm⟩

theorem orbit_ncard_le [∀ i, Finite (Ω i)] (hH : OrbitProfileFullOn U e H) {B : ℕ}
    (hB : ∀ i, Fin (m i) → Nat.card (Ω i) ≤ B) (y : X) :
    (MulAction.orbit H y).ncard ≤ B := by
  obtain ⟨⟨i, j, x⟩, rfl⟩ := e.surjective y
  calc (MulAction.orbit H (e ⟨i, j, x⟩)).ncard
      ≤ (Set.range (fun y : Ω i => e ⟨i, j, y⟩)).ncard :=
        Set.ncard_le_ncard (hH.orbit_subset i j x) (Set.finite_range _)
    _ = ((fun y : Ω i => e ⟨i, j, y⟩) '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Ω i)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card (Ω i) := Set.ncard_univ _
    _ ≤ B := hB i j

end OrbitProfileFullOn

/-- An element of a subgroup `K` has order dividing `Nat.card K`. -/
theorem pow_natCard_eq_one_of_mem {G : Type*} [Group G] {K : Subgroup G} {g : G} (hg : g ∈ K) :
    g ^ Nat.card K = 1 := by
  have h := congrArg Subtype.val (pow_card_eq_one' (G := K) (x := ⟨g, hg⟩))
  rwa [Subgroup.coe_pow, Subgroup.coe_one] at h

/-- An even permutation of three points has order dividing 3. -/
theorem perm_pow_three_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) {σ : Equiv.Perm α} (hσ : Equiv.Perm.sign σ = 1) : σ ^ 3 = 1 := by
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard : Nat.card (alternatingGroup α) = 3 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := α)
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α), hα,
      show (3 : ℕ).factorial = 6 from rfl] at h2
    omega
  have h := pow_natCard_eq_one_of_mem (Equiv.Perm.mem_alternatingGroup.mpr hσ)
  rwa [hcard] at h

private theorem pow_eq_one_of_val {G : Type*} [Group G] {K : Subgroup G} {g : K} {E : ℕ}
    (h : (g : G) ^ E = 1) : g ^ E = 1 :=
  Subtype.ext (by simpa using h)

/-- The four critical actions are 2-groups of exponent dividing 32. -/
theorem criticalAction_pow_eq_one (i : CriticalActionKind)
    {v : Equiv.Perm (criticalActionPoints i)} (hv : v ∈ criticalActionSubgroup i) :
    v ^ 2 ^ 5 = 1 := by
  have h := pow_natCard_eq_one_of_mem hv
  rw [criticalAction_group_card] at h
  have hd : criticalActionOrder i ∣ 2 ^ 5 := by cases i <;> decide
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_mul, h, one_pow]

theorem criticalAction_natCard_le_eight (i : CriticalActionKind) :
    Nat.card (criticalActionPoints i) ≤ 8 := by
  rw [Nat.card_eq_fintype_card, criticalAction_point_card]
  cases i <;> decide

theorem oddCriticalAction_natCard_le_eight (i : OddCriticalActionKind) :
    Nat.card (oddCriticalActionPoints i) ≤ 8 := by
  cases i with
  | fixed => show Nat.card (Fin 1) ≤ 8; simp
  | marker => show Nat.card (Fin 3) ≤ 8; simp
  | binary k => exact criticalAction_natCard_le_eight k

namespace IsCriticalSubgroup

/-- A critical subgroup of even degree has a full orbit profile with the four critical actions. -/
theorem exists_even {N : ℕ} {H : Subgroup (Equiv.Perm (Fin (2 * N)))}
    (hH : IsCriticalSubgroup (2 * N) H) :
    ∃ (m : CriticalActionKind → ℕ) (e : OrbitProfilePoints criticalActionPoints m ≃ Fin (2 * N)),
      OrbitProfileFullOn criticalActionSubgroup e H := by
  obtain ⟨J, rfl⟩ := (isCriticalSubgroup_even_iff N H).mp hH
  obtain ⟨t, e, K, hK, hKJ⟩ := J.property
  have hfull := ((orbitProfileFullOn_iff criticalActionSubgroup 1 K).mpr hK).relabel e
  rw [hKJ] at hfull
  exact ⟨_, _, hfull⟩

/-- A critical subgroup of odd degree has a full orbit profile with the four critical actions and
either one fixed point (`b = false`) or one orbit of length 3 with the action of `S₃`
(`b = true`). -/
theorem exists_odd {N : ℕ} {H : Subgroup (Equiv.Perm (Fin (2 * N + 1)))}
    (hH : IsCriticalSubgroup (2 * N + 1) H) :
    ∃ (b : Bool) (q : CriticalProfile)
      (e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity b q) ≃
        Fin (2 * N + 1)),
      OrbitProfileFullOn oddCriticalActionSubgroup e H := by
  obtain ⟨J, rfl⟩ := (isCriticalSubgroup_odd_iff N H).mp hH
  obtain ⟨t, e, K, hK, hKJ⟩ := J.property
  have hfull := ((orbitProfileFullOn_iff oddCriticalActionSubgroup 1 K).mpr hK).relabel e
  rw [hKJ] at hfull
  exact ⟨(oddCriticalIndexPair N t).1, (oddCriticalIndexPair N t).2, _, hfull⟩

/-- Every orbit of a critical subgroup has length at most 8. -/
theorem orbit_ncard_le_eight {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hH : IsCriticalSubgroup n H) (x : Fin n) : (MulAction.orbit H x).ncard ≤ 8 := by
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, e, hfull⟩ := exists_even hH
    exact hfull.orbit_ncard_le (fun i _ => criticalAction_natCard_le_eight i) x
  · obtain ⟨b, q, e, hfull⟩ := exists_odd hH
    exact hfull.orbit_ncard_le (fun i _ => oddCriticalAction_natCard_le_eight i) x

/-- A critical subgroup of even degree is a 2-group. -/
theorem isPGroup_two {n : ℕ} (hn : Even n) {H : Subgroup (Equiv.Perm (Fin n))}
    (hH : IsCriticalSubgroup n H) : IsPGroup 2 H := by
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, e, hfull⟩ := exists_even hH
    intro h
    exact ⟨5, hfull.pow_eq_one h
      (fun i j => criticalAction_pow_eq_one i (hfull.blockHom_mem i j h))⟩
  · exact absurd hn (Nat.not_even_iff_odd.mpr ⟨N, rfl⟩)

/-- A critical subgroup with a fixed point instead of an orbit of length 3 is a 2-group. -/
private theorem isPGroup_two_of_fixed {X : Type*} {q : CriticalProfile}
    {e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity false q) ≃ X}
    {H : Subgroup (Equiv.Perm X)} (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    IsPGroup 2 H := by
  intro h
  refine ⟨5, hH.pow_eq_one h (fun i j => ?_)⟩
  cases i with
  | fixed =>
    have h1 : hH.blockHom .fixed j h = 1 :=
      Equiv.ext fun x => Subsingleton.elim (α := Fin 1) _ _
    rw [h1, one_pow]
  | marker => exact absurd j.isLt (by simp [oddCriticalMultiplicity])
  | binary k => exact criticalAction_pow_eq_one k (hH.blockHom_mem (.binary k) j h)

section Marker

variable {X : Type*} [Finite X] {q : CriticalProfile}
  {e : OrbitProfilePoints oddCriticalActionPoints (oddCriticalMultiplicity true q) ≃ X}
  {H : Subgroup (Equiv.Perm X)}

private theorem card_markerPoints : Fintype.card (oddCriticalActionPoints .marker) = 3 := by
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Fin 3) = 3
  simp

/-- The only orbit of length 3. -/
private def markerBlock (q : CriticalProfile) : Fin (oddCriticalMultiplicity true q .marker) :=
  ⟨0, by simp [oddCriticalMultiplicity]⟩

private theorem eq_markerBlock (j : Fin (oddCriticalMultiplicity true q .marker)) :
    j = markerBlock q := by
  apply Fin.ext
  have h := j.isLt
  simp [oddCriticalMultiplicity] at h
  simp [markerBlock, h]

/-- The sign of the action on the orbit of length 3. -/
private def markerSign (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) : H →* ℤˣ :=
  Equiv.Perm.sign.comp (hH.blockHom .marker (markerBlock q))

private theorem pow_eq_one_of_blocks (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H)
    (h : H) {E : ℕ} (hmark : hH.blockHom .marker (markerBlock q) h ^ E = 1)
    (hbin : ∀ k j, hH.blockHom (.binary k) j h ^ E = 1) : h ^ E = 1 :=
  hH.pow_eq_one h (fun i j => by
    cases i with
    | fixed => exact absurd j.isLt (by simp [oddCriticalMultiplicity])
    | marker => rw [eq_markerBlock j]; exact hmark
    | binary k => exact hbin k j)

private theorem markerSign_ker_index (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    (markerSign hH).ker.index = 2 := by
  have hrange : (markerSign hH).range = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_mem _
    · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card
        (α := oddCriticalActionPoints .marker) (by rw [card_markerPoints]; norm_num)
      obtain ⟨h, hh⟩ := hH.exists_blockHom_eq .marker (markerBlock q)
        (u := Equiv.swap a b) (Subgroup.mem_top _)
      exact MonoidHom.mem_range.mpr ⟨h, by
        simp only [markerSign, MonoidHom.comp_apply, hh, Equiv.Perm.sign_swap hab]⟩
  rw [Subgroup.index_ker, hrange, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

private theorem markerSign_ker_isNilpotent
    (hH : OrbitProfileFullOn oddCriticalActionSubgroup e H) :
    Group.IsNilpotent (markerSign hH).ker := by
  set M := (markerSign hH).ker with hM
  -- the action on the orbit of length 3 is even, so it has order dividing 3
  have hmark3 : ∀ g : M, hH.blockHom .marker (markerBlock q) (g : H) ^ 3 = 1 := by
    intro g
    apply perm_pow_three_eq_one card_markerPoints
    exact (MonoidHom.mem_ker).mp g.2
  have hbin : ∀ (g : H) k j, hH.blockHom (.binary k) j g ^ 2 ^ 5 = 1 :=
    fun g k j => criticalAction_pow_eq_one k (hH.blockHom_mem (.binary k) j g)
  -- the elements of `M` acting trivially on the orbit of length 3 form a normal 2-subgroup
  let A : Subgroup M := ((hH.blockHom .marker (markerBlock q)).comp M.subtype).ker
  have hA : IsPGroup 2 A := by
    intro a
    refine ⟨5, pow_eq_one_of_val (pow_eq_one_of_val ?_)⟩
    refine pow_eq_one_of_blocks hH _ ?_ (fun k j => hbin _ k j)
    have ha : hH.blockHom .marker (markerBlock q) ((a : M) : H) = 1 := (MonoidHom.mem_ker).mp a.2
    rw [ha, one_pow]
  -- the elements of `M` acting trivially off the orbit of length 3 form a normal 3-subgroup
  let B : Subgroup M := ⨅ (k : CriticalActionKind) (j : Fin (oddCriticalMultiplicity true q (.binary k))),
    ((hH.blockHom (.binary k) j).comp M.subtype).ker
  have hBnormal : B.Normal :=
    Subgroup.normal_iInf_normal fun k => Subgroup.normal_iInf_normal fun j => inferInstance
  have hB : IsPGroup 3 B := by
    intro b
    refine ⟨1, pow_eq_one_of_val (pow_eq_one_of_val ?_)⟩
    rw [pow_one]
    refine pow_eq_one_of_blocks hH _ (hmark3 b) (fun k j => ?_)
    have hb : hH.blockHom (.binary k) j ((b : M) : H) = 1 :=
      (MonoidHom.mem_ker).mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp b.2 k) j)
    rw [hb, one_pow]
  -- every Sylow subgroup of `M` is normal
  rw [(Group.isNilpotent_of_finite_tfae (G := M)).out 1 4 rfl rfl]
  intro p hp P
  have hPpow : ∀ g ∈ (P : Subgroup M), ∃ k : ℕ, g ^ p ^ k = 1 := by
    intro g hg
    obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hsylow : ∀ {C : Subgroup M}, IsPGroup p C → (P : Subgroup M) ≤ C → (P : Subgroup M) = C :=
    fun hC hPC => le_antisymm hPC (P.maximal_isPGroup.2 hC hPC)
  by_cases h2 : p = 2
  · subst h2
    have hPA : (P : Subgroup M) ≤ A := by
      intro g hg
      obtain ⟨k, hk⟩ := hPpow g hg
      have hk' : hH.blockHom .marker (markerBlock q) (g : H) ^ 2 ^ k = 1 := by
        rw [← map_pow, ← Subgroup.coe_pow, hk, OneMemClass.coe_one, map_one]
      have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by norm_num)
      exact (MonoidHom.mem_ker).mpr
        ((pow_eq_one_iff_of_coprime hcop).mp ⟨hk', hmark3 g⟩)
    rw [hsylow hA hPA]
    infer_instance
  by_cases h3 : p = 3
  · subst h3
    have hPB : (P : Subgroup M) ≤ B := by
      intro g hg
      obtain ⟨k, hk⟩ := hPpow g hg
      refine Subgroup.mem_iInf.mpr fun k' => Subgroup.mem_iInf.mpr fun j => ?_
      have hk' : hH.blockHom (.binary k') j (g : H) ^ 3 ^ k = 1 := by
        rw [← map_pow, ← Subgroup.coe_pow, hk, OneMemClass.coe_one, map_one]
      have hcop : Nat.Coprime (3 ^ k) (2 ^ 5) := Nat.Coprime.pow k 5 (by norm_num)
      exact (MonoidHom.mem_ker).mpr ((pow_eq_one_iff_of_coprime hcop).mp ⟨hk', hbin _ k' j⟩)
    rw [hsylow hB hPB]
    exact hBnormal
  -- for any other prime the Sylow subgroup is trivial, since every element has order dividing 96
  have hbot : (P : Subgroup M) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    obtain ⟨k, hk⟩ := hPpow g hg
    have h96 : g ^ 96 = 1 := by
      apply pow_eq_one_of_val
      refine pow_eq_one_of_blocks hH _ ?_ (fun k' j => ?_)
      · rw [show (96 : ℕ) = 3 * 32 by norm_num, pow_mul, hmark3 g, one_pow]
      · rw [show (96 : ℕ) = 2 ^ 5 * 3 by norm_num, pow_mul, hbin _ k' j, one_pow]
    have hndvd : ¬ p ∣ 96 := by
      intro hd
      rw [show (96 : ℕ) = 2 ^ 5 * 3 by norm_num] at hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with hd | hd
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
          (hp.out.dvd_of_dvd_pow hd))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hd)
    have hcop : Nat.Coprime (p ^ k) 96 :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hndvd)
    exact Subgroup.mem_bot.mpr ((pow_eq_one_iff_of_coprime hcop).mp ⟨hk, h96⟩)
  rw [hbot]
  infer_instance

end Marker

/-- A critical subgroup is a 2-group or has a nilpotent normal subgroup of index 2. -/
theorem isPGroup_two_or_nilpotent {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hH : IsCriticalSubgroup n H) :
    IsPGroup 2 H ∨ ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M := by
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact Or.inl (isPGroup_two ⟨N, by ring⟩ hH)
  · obtain ⟨b, q, e, hfull⟩ := exists_odd hH
    cases b with
    | false => exact Or.inl (isPGroup_two_of_fixed hfull)
    | true =>
      exact Or.inr ⟨(markerSign hfull).ker, inferInstance, markerSign_ker_index hfull,
        markerSign_ker_isNilpotent hfull⟩

end IsCriticalSubgroup

/-- If T1 holds, then all but an `O(2^{-cn})` fraction of the subgroups of `S_n` have all
orbits of length at most 8. -/
theorem card_orbit_gt_eight_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := card_not_le_of_T1 hT1
    (fun n H => ∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8)
    (fun n H hH x => hH.orbit_ncard_le_eight x)
  refine ⟨c, K, hc, hK, N, fun n hn => ?_⟩
  have hcard : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
      ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard} =
      Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        ¬ ∀ x : Fin n, (MulAction.orbit H x).ncard ≤ 8} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun H => by simp only [not_forall, not_le])
  rw [hcard]
  exact h n hn

/-- If T1 holds, then for even `n` all but an `O(2^{-cn})` fraction of the subgroups of `S_n`
are 2-groups. -/
theorem card_not_isPGroup_two_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsPGroup 2 H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := card_not_le_of_T1 hT1
    (fun n H => Even n → IsPGroup 2 H) (fun n H hH hn => hH.isPGroup_two hn)
  refine ⟨c, K, hc, hK, N, fun n hn he => ?_⟩
  have hcard : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsPGroup 2 H} =
      Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (Even n → IsPGroup 2 H)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun H => by simp [he])
  rw [hcard]
  exact h n hn

/-- If T1 holds, then all but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups or
have a nilpotent normal subgroup of index 2. -/
theorem card_not_isPGroup_two_or_nilpotent_le_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∨
          ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_not_le_of_T1 hT1
    (fun n H => IsPGroup 2 H ∨ ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)
    (fun n H hH => hH.isPGroup_two_or_nilpotent)

end SymmetricSubgroupAsymptotics
