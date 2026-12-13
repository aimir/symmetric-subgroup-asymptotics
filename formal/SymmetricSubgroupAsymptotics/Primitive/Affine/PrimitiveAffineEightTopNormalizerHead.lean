import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameRowTopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.CoinducedTwoOrbitNormalizerHead
import SymmetricSubgroupAsymptotics.Binary.Plane.BinaryPlaneTernaryInvariants
import SymmetricSubgroupAsymptotics.GroupTheory.CoinducedGroupLocalTransport
import SymmetricSubgroupAsymptotics.Primitive.Affine.CyclicThreeNormalizerPointCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.GeneratedSylowNormalizerPointCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop8To9TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop10To16TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop17TopCertificate
section

/-! A small original-frame certificate for historical top1/frame0.
The actual point stabilizer has order three. Its simultaneous action with
the central block swap has one killed orbit and one free orbit on the
eight cosets. The resulting local-plane evaluation bound replaces the
historical module and submodule registries, preserving every local epi
and faithful binary-plane representation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop1NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow0TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow0TopCertificate.group

abbrev Literal := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameRow0TopCertificate.generators)
abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)

def stabilizer : Subgroup Source := literalStabilizer.comap
  PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.toMonoidHom

instance stabilizerMembership (x : Source) : Decidable (x ∈ stabilizer) :=
  decidable_of_iff
    (PrimitiveAffineEightFrameRow0TopCertificate.certificate.toCayley.elements x.index 0 = 0)
    (by rfl)

theorem stabilizer_card : Nat.card stabilizer = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

def swap : Source := PrimitiveAffineEightFrameRow0TopCertificate.ambient 3
def movingRepresentative : Source := PrimitiveAffineEightFrameRow0TopCertificate.ambient 2

theorem swap_normalizes : swap ∈ Subgroup.normalizer (stabilizer : Set Source) := by
  change ∀ x : Source, x ∈ stabilizer ↔ swap * x * swap⁻¹ ∈ stabilizer
  decide +kernel

/-- Only the retained twenty-four original rows are checked here. The
four shapes use the original stabilizer and the two literal generators. -/
theorem twoOrbitCover :
    CoinducedTwoOrbitNormalizerHead.Cover stabilizer swap movingRepresentative := by
  unfold CoinducedTwoOrbitNormalizerHead.Cover
  decide +kernel

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 := by
  have hcard : Nat.card L ≤ 3 := by
    simpa only [stabilizer_card] using! Nat.card_le_card_of_surjective f hf
  have hthree : Nat.card L = 3 := by omega
  have hz := BinaryPlaneTernaryInvariants.invariants_eq_bot_of_card_three
    rho hthree hdim hrho
  have hzero : Representation.invariants (rho.comp f) = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hvL : v ∈ Representation.invariants rho := by
      intro l
      obtain ⟨h, rfl⟩ := hf l
      exact hv h
    rw [hz] at hvL
    exact hvL
  have hunit : IsUnit (Nat.card stabilizer : ZMod 2) := by
    have hthreeMod : (3 : ZMod 2) = 1 := by decide
    rw [stabilizer_card]
    change IsUnit (3 : ZMod 2)
    rw [hthreeMod]
    exact isUnit_one
  simpa only [hdim] using!
    CoinducedTwoOrbitNormalizerHead.subrepresentation_head_le_local_dimension
      stabilizer (rho.comp f) swap movingRepresentative hunit swap_normalizes hzero twoOrbitCover B

/-- The arbitrary original local map is on the literal point stabilizer.
The computational model is used only through the exact commuting maps. -/
theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow0TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop1NormalizerHead

end

end

section

/-! Selected original top2 point-cover pilot. Its cyclic Sylow generator,
normalizer word and eight physical point words are checked in the retained
24-element source. All local epimorphisms and faithful planes stay arbitrary. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop2NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow1TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow1TopCertificate.group
abbrev Literal := Subgroup.closure
  (Set.range PrimitiveAffineEightFrameRow1TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.toMonoidHom

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  revert x y
  decide +kernel⟩

def generator : Source := PrimitiveAffineEightFrameRow1TopCertificate.ambient 0
def normalizer : Source := PrimitiveAffineEightFrameRow1TopCertificate.ambient 2 *
  PrimitiveAffineEightFrameRow1TopCertificate.ambient 3

local instance threePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem generator_order : orderOf generator = 3 :=
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)

theorem cyclic_membership (x : Source) :
    x ∈ Subgroup.zpowers generator ↔ x = 1 ∨ x = generator ∨ x = generator ^ 2 := by
  rw [mem_zpowers_iff_mem_range_orderOf, generator_order]
  constructor
  · intro hx
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    have ha3 : a < 3 := Finset.mem_range.mp ha
    interval_cases a <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), by simp⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by decide), by simp⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by decide), rfl⟩

local instance cyclicMembership (x : Source) :
    Decidable (x ∈ Subgroup.zpowers generator) :=
  decidable_of_iff (x = 1 ∨ x = generator ∨ x = generator ^ 2) (cyclic_membership x).symm

theorem normalizes : normalizer ∈
    Subgroup.normalizer (Subgroup.zpowers generator : Set Source) := by
  change ∀ x : Source, x ∈ Subgroup.zpowers generator ↔
    normalizer * x * normalizer⁻¹ ∈ Subgroup.zpowers generator
  decide +kernel

def path : Fin 8 → List (Fin 4) :=
  ![[], [], [1], [0], [2], [], [2, 0], [0, 2]]

def pointCertificate : CyclicThreeNormalizerPointCertificate.Certificate (G := Source) (Fin 8) where
  generator := generator
  generator_order := generator_order
  group_factorization := by
    rw [PrimitiveAffineEightFrameRow1TopCertificate.source_card]
    decide +kernel
  normalizer := normalizer
  normalizes := normalizes
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow1TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop2NormalizerHead

end

end

section

/-! Selected top 3: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop3NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow2TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow2TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow2TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 6) :=
  ![[], [4], [0, 3], [3], [5], [5, 4], [5, 0, 3], [5, 3]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow2TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow2TopCertificate.ambient 0]
def normalizer : Source := PrimitiveAffineEightFrameRow2TopCertificate.ambient 5

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [.inl 0, .inl 0], [.inl 0], [], [.inr 0], [.inr 0, .inl 0, .inl 0], [.inl 0, .inr 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow2TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow2TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop3NormalizerHead

end

end

section

/-! Selected top 4: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop4NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow3TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow3TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow3TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 6) :=
  ![[], [4], [0, 3], [3], [5], [5, 4], [1, 5], [5, 3]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow3TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow3TopCertificate.ambient 0]
def normalizer : Source := PrimitiveAffineEightFrameRow3TopCertificate.ambient 5

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [.inl 0, .inl 0], [.inl 0], [], [.inr 0], [.inl 0, .inr 0], [.inr 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow3TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow3TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop4NormalizerHead

end

end

section

/-! Selected Sylow-nine point-cover pilot on the unchanged original
288-element action. The only new finite table has nine Sylow elements. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop5NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow4TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow4TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow4TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 7) :=
  ![[], [5], [3, 4], [4], [6], [6, 5], [6, 3, 4], [6, 4]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow4TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 2 → Source :=
  ![(PrimitiveAffineEightFrameRow4TopCertificate.ambient 0)⁻¹ * (PrimitiveAffineEightFrameRow4TopCertificate.ambient 3)⁻¹, PrimitiveAffineEightFrameRow4TopCertificate.ambient 0 * (PrimitiveAffineEightFrameRow4TopCertificate.ambient 3)⁻¹]
def normalizer : Source := PrimitiveAffineEightFrameRow4TopCertificate.ambient 6 * (PrimitiveAffineEightFrameRow4TopCertificate.ambient 0)⁻¹

def sylowElement (i : Fin 9) : Source :=
  sylowGenerator 0 ^ (i.val / 3) * sylowGenerator 1 ^ (i.val % 3)

def sylowNext : Fin 9 → Fin 2 → Fin 9 :=
  ![![3, 1], ![4, 2], ![5, 0], ![6, 4], ![7, 5], ![8, 3], ![0, 7], ![1, 8], ![2, 6]]

def sylowWord : Fin 9 → List (Fin 2) :=
  ![[], [1], [1, 1], [0], [0, 1], [0, 1, 1], [0, 0], [0, 0, 1], [0, 0, 1, 1]]

def cayley : FiniteCayleyCertificate sylowGenerator 9 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 2 ⊕ Fin 2) :=
  ![[], [], [.inl 0], [.inl 0, .inl 0], [], [.inr 0], [.inl 0, .inr 0], [.inr 1]]

def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 2 9 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow4TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨3, by decide +kernel⟩
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨3, by decide +kernel⟩
    · exact ⟨2, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow4TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop5NormalizerHead

end

end

section

/-! Selected top 6: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop6NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow8TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow8TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow8TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 5) :=
  ![[], [3], [0, 2], [2], [4], [4, 3], [4, 0, 2], [4, 2]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow8TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![(PrimitiveAffineEightFrameRow8TopCertificate.ambient 1)⁻¹]
def normalizer : Source := PrimitiveAffineEightFrameRow8TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow8TopCertificate.ambient 4

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [.inl 0], [.inl 0, .inl 0], [], [.inr 0], [.inl 0, .inr 0], [.inr 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow8TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow8TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop6NormalizerHead

end

end

section

/-! Selected top 7: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop7NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow9TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow9TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow9TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 7) :=
  ![[], [5], [0, 4], [4], [6], [6, 5], [6, 0, 4], [6, 4]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow9TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![(PrimitiveAffineEightFrameRow9TopCertificate.ambient 1)⁻¹]
def normalizer : Source := PrimitiveAffineEightFrameRow9TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow9TopCertificate.ambient 6

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [.inl 0], [.inl 0, .inl 0], [], [.inr 0], [.inl 0, .inr 0], [.inr 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow9TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow9TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop7NormalizerHead

end

end

section

/-! Selected top 8: unchanged literal action; only 9 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop8NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop8TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop8TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop8TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 8) :=
  ![[], [6], [0, 5], [5], [7], [7, 6], [7, 0, 5], [7, 5]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop8TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 2 → Source :=
  ![(PrimitiveAffineEightFrameTop8TopCertificate.ambient 4)⁻¹, (PrimitiveAffineEightFrameTop8TopCertificate.ambient 1)⁻¹]
def normalizer : Source := PrimitiveAffineEightFrameTop8TopCertificate.ambient 0 * PrimitiveAffineEightFrameTop8TopCertificate.ambient 7 * (PrimitiveAffineEightFrameTop8TopCertificate.ambient 1)⁻¹

def sylowWord : Fin 9 → List (Fin 2) :=
  ![[], [0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 1], [0, 1, 1], [0, 0, 1, 1]]
def sylowElement (i : Fin 9) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 9 → Fin 2 → Fin 9 :=
  ![![1, 2], ![3, 4], ![4, 5], ![0, 6], ![6, 7], ![7, 0], ![2, 8], ![8, 1], ![5, 3]]
def cayley : FiniteCayleyCertificate sylowGenerator 9 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 2 ⊕ Fin 2) :=
  ![[], [], [.inl 0], [.inl 0, .inl 0], [], [.inl 0, .inr 0], [.inl 1, .inl 1, .inr 1], [.inr 1]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 2 9 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop8TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨5, by decide +kernel⟩
    · exact ⟨3, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨5, by decide +kernel⟩
    · exact ⟨3, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop8TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop8NormalizerHead

end

end

section

/-! Selected top 9: unchanged literal action; only 9 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop9NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop9TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop9TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop9TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 8) :=
  ![[], [6], [0, 5], [5], [7, 6], [7], [2, 7], [7, 5]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop9TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 2 → Source :=
  ![(PrimitiveAffineEightFrameTop9TopCertificate.ambient 4)⁻¹, (PrimitiveAffineEightFrameTop9TopCertificate.ambient 1)⁻¹]
def normalizer : Source := PrimitiveAffineEightFrameTop9TopCertificate.ambient 3 * PrimitiveAffineEightFrameTop9TopCertificate.ambient 7 * (PrimitiveAffineEightFrameTop9TopCertificate.ambient 1)⁻¹

def sylowWord : Fin 9 → List (Fin 2) :=
  ![[], [0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 1], [0, 1, 1], [0, 0, 1, 1]]
def sylowElement (i : Fin 9) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 9 → Fin 2 → Fin 9 :=
  ![![1, 2], ![3, 4], ![4, 5], ![0, 6], ![6, 7], ![7, 0], ![2, 8], ![8, 1], ![5, 3]]
def cayley : FiniteCayleyCertificate sylowGenerator 9 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 2 ⊕ Fin 2) :=
  ![[], [], [.inl 0], [.inl 0, .inl 0], [], [.inl 1, .inr 1], [.inl 1, .inl 1, .inr 1], [.inr 1]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 2 9 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop9TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨5, by decide +kernel⟩
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
    · exact ⟨3, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop9TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop9NormalizerHead

end

end

section

/-! Selected top 10: unchanged literal action; only 9 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop10NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop10TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop10TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop10TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 9) :=
  ![[], [5], [3, 4], [4], [8], [8, 5], [8, 3, 4], [8, 4]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop10TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 2 → Source :=
  ![PrimitiveAffineEightFrameTop10TopCertificate.ambient 0 * (PrimitiveAffineEightFrameTop10TopCertificate.ambient 3)⁻¹, PrimitiveAffineEightFrameTop10TopCertificate.ambient 0]
def normalizer : Source := PrimitiveAffineEightFrameTop10TopCertificate.ambient 2 * PrimitiveAffineEightFrameTop10TopCertificate.ambient 3 * PrimitiveAffineEightFrameTop10TopCertificate.ambient 7 * PrimitiveAffineEightFrameTop10TopCertificate.ambient 8

def sylowWord : Fin 9 → List (Fin 2) :=
  ![[], [0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 1], [0, 1, 1], [0, 0, 1, 1]]
def sylowElement (i : Fin 9) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 9 → Fin 2 → Fin 9 :=
  ![![1, 2], ![3, 4], ![4, 5], ![0, 6], ![6, 7], ![7, 0], ![2, 8], ![8, 1], ![5, 3]]
def cayley : FiniteCayleyCertificate sylowGenerator 9 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 2 ⊕ Fin 2) :=
  ![[], [], [.inl 0], [.inl 0, .inl 0], [], [.inr 1, .inl 0, .inl 0], [.inr 1], [.inr 1, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 2 9 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop10TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨8, by decide +kernel⟩
    · exact ⟨6, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨4, by decide +kernel⟩
    · exact ⟨7, by decide +kernel⟩
  representative := 1
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop10TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop10NormalizerHead

end

end

section

/-! Selected top 11: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop11NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow20TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow20TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow20TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [1, 0], [1, 1], [1, 1, 0], [2, 1, 1], [2, 1, 1, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow20TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![(PrimitiveAffineEightFrameRow20TopCertificate.ambient 2)⁻¹ * PrimitiveAffineEightFrameRow20TopCertificate.ambient 1]
def normalizer : Source := PrimitiveAffineEightFrameRow20TopCertificate.ambient 0

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inr 0, .inl 0, .inl 0], [.inl 0, .inl 0], [.inl 0, .inr 0], [.inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow20TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow20TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop11NormalizerHead

end

end

section

/-! Selected top 12: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop12NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow21TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow21TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow21TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 5) :=
  ![[], [0], [3], [3, 0], [3, 3], [3, 3, 0], [4, 3, 3], [4, 3, 3, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow21TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow21TopCertificate.ambient 4 * PrimitiveAffineEightFrameRow21TopCertificate.ambient 3]
def normalizer : Source := PrimitiveAffineEightFrameRow21TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow21TopCertificate.ambient 2

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0, .inl 0], [.inr 0, .inl 0, .inl 0], [.inl 0], [.inl 0, .inr 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow21TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow21TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop12NormalizerHead

end

end

section

/-! Selected top 13: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop13NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop13TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop13TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop13TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 6) :=
  ![[], [0], [4], [4, 0], [4, 4], [4, 4, 0], [5, 4, 4], [5, 4, 4, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop13TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameTop13TopCertificate.ambient 5 * PrimitiveAffineEightFrameTop13TopCertificate.ambient 4]
def normalizer : Source := PrimitiveAffineEightFrameTop13TopCertificate.ambient 1 * PrimitiveAffineEightFrameTop13TopCertificate.ambient 2 * PrimitiveAffineEightFrameTop13TopCertificate.ambient 3

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0, .inl 0], [.inr 0, .inl 0, .inl 0], [.inl 0], [.inl 0, .inr 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop13TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop13TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop13NormalizerHead

end

end

section

/-! Selected top 14: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop14NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow23TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow23TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow23TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 1, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow23TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow23TopCertificate.ambient 2 * PrimitiveAffineEightFrameRow23TopCertificate.ambient 1]
def normalizer : Source := PrimitiveAffineEightFrameRow23TopCertificate.ambient 1 * PrimitiveAffineEightFrameRow23TopCertificate.ambient 1 * PrimitiveAffineEightFrameRow23TopCertificate.ambient 2 * (PrimitiveAffineEightFrameRow23TopCertificate.ambient 1)⁻¹ * (PrimitiveAffineEightFrameRow23TopCertificate.ambient 1)⁻¹

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0], [.inl 0, .inr 0], [.inr 0, .inl 0], [.inl 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow23TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow23TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop14NormalizerHead

end

end

section

/-! Selected top 15: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop15NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop15TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop15TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop15TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 5) :=
  ![[], [0], [3], [3, 0], [3, 3], [3, 3, 0], [3, 3, 3], [3, 3, 3, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop15TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![(PrimitiveAffineEightFrameTop15TopCertificate.ambient 3)⁻¹ * PrimitiveAffineEightFrameTop15TopCertificate.ambient 4]
def normalizer : Source := PrimitiveAffineEightFrameTop15TopCertificate.ambient 0 * PrimitiveAffineEightFrameTop15TopCertificate.ambient 2

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0, .inl 0], [.inr 0, .inl 0, .inl 0], [.inl 0], [.inl 0, .inr 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop15TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop15TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop15NormalizerHead

end

end

section

/-! Selected top 16: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop16NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop16TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop16TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop16TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 5) :=
  ![[], [0], [3], [3, 0], [3, 3], [3, 3, 0], [3, 3, 3], [3, 3, 3, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop16TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameTop16TopCertificate.ambient 1 * PrimitiveAffineEightFrameTop16TopCertificate.ambient 4 * PrimitiveAffineEightFrameTop16TopCertificate.ambient 3]
def normalizer : Source := PrimitiveAffineEightFrameTop16TopCertificate.ambient 3 * PrimitiveAffineEightFrameTop16TopCertificate.ambient 3 * PrimitiveAffineEightFrameTop16TopCertificate.ambient 4 * (PrimitiveAffineEightFrameTop16TopCertificate.ambient 3)⁻¹ * (PrimitiveAffineEightFrameTop16TopCertificate.ambient 3)⁻¹

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0, .inr 0], [.inl 0], [.inl 0, .inl 0], [.inr 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop16TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop16TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop16NormalizerHead

end

end

section

/-! Selected top 17: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop17NormalizerHead

abbrev Source := PrimitiveAffineEightFrameTop17TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameTop17TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameTop17TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 6) :=
  ![[], [0], [4], [4, 0], [4, 4], [4, 4, 0], [4, 4, 4], [4, 4, 4, 0]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameTop17TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![(PrimitiveAffineEightFrameTop17TopCertificate.ambient 4)⁻¹ * PrimitiveAffineEightFrameTop17TopCertificate.ambient 5]
def normalizer : Source := PrimitiveAffineEightFrameTop17TopCertificate.ambient 1 * PrimitiveAffineEightFrameTop17TopCertificate.ambient 2 * PrimitiveAffineEightFrameTop17TopCertificate.ambient 3

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0, .inl 0], [.inr 0, .inl 0, .inl 0], [.inl 0], [.inl 0, .inr 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameTop17TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameTop17TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop17NormalizerHead

end

end

section

/-! Selected top 19: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop19NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow27TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow27TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow27TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 3) :=
  ![[], [2], [1, 1, 2], [1, 2], [0, 1, 0, 2], [1, 0, 2], [0, 2], [2, 0, 2]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow27TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow27TopCertificate.ambient 1 * (PrimitiveAffineEightFrameRow27TopCertificate.ambient 0)⁻¹]
def normalizer : Source := PrimitiveAffineEightFrameRow27TopCertificate.ambient 2

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0], [.inl 0, .inr 0], [.inr 0, .inl 0, .inl 0], [.inl 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow27TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨1, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow27TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop19NormalizerHead

end

end

section

/-! Selected top 21: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop21NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow28TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow28TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow28TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 3) :=
  ![[], [0], [0, 0], [0, 0, 0], [1, 0, 0], [1, 2, 0], [2, 0], [2]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow28TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow28TopCertificate.ambient 1 * PrimitiveAffineEightFrameRow28TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow28TopCertificate.ambient 2 * PrimitiveAffineEightFrameRow28TopCertificate.ambient 0]
def normalizer : Source := (PrimitiveAffineEightFrameRow28TopCertificate.ambient 0)⁻¹ * (PrimitiveAffineEightFrameRow28TopCertificate.ambient 0)⁻¹ * PrimitiveAffineEightFrameRow28TopCertificate.ambient 2 * PrimitiveAffineEightFrameRow28TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow28TopCertificate.ambient 0

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inr 0, .inl 0], [.inl 0, .inr 0], [.inl 0], [.inl 0, .inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow28TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow28TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop21NormalizerHead

end

end

section

/-! Selected top 22: unchanged literal action; only 3 Sylow rows.
Generated from SHA-checked selected producer data. All finite identities are kernel checked. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop22NormalizerHead

abbrev Source := PrimitiveAffineEightFrameRow29TopCertificate.Source
local instance : Group Source := PrimitiveAffineEightFrameRow29TopCertificate.group
abbrev Literal := Subgroup.closure (Set.range PrimitiveAffineEightFrameRow29TopCertificate.generators)

local instance sourceAction : MulAction Source (Fin 8) :=
  MulAction.compHom (Fin 8) PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.toMonoidHom

def transporterWord : Fin 8 → List (Fin 3) :=
  ![[], [0], [0, 0], [1, 0], [0, 1, 0], [0, 0, 1, 0], [2, 0], [2]]
def transporter (x : Fin 8) : Source :=
  ((transporterWord x).map PrimitiveAffineEightFrameRow29TopCertificate.ambient).prod

theorem transporter_point : ∀ x : Fin 8, transporter x • (0 : Fin 8) = x := by
  decide +kernel

local instance sourceTransitive : MulAction.IsPretransitive Source (Fin 8) := ⟨by
  intro x y
  refine ⟨transporter y * (transporter x)⁻¹, ?_⟩
  have hx : (transporter x)⁻¹ • x = (0 : Fin 8) := by
    calc
      (transporter x)⁻¹ • x = (transporter x)⁻¹ • (transporter x • (0 : Fin 8)) :=
        congrArg (fun z : Fin 8 => (transporter x)⁻¹ • z) (transporter_point x).symm
      _ = 0 := inv_smul_smul _ _
  rw [mul_smul, hx, transporter_point]⟩

def sylowGenerator : Fin 1 → Source :=
  ![PrimitiveAffineEightFrameRow29TopCertificate.ambient 2 * PrimitiveAffineEightFrameRow29TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow29TopCertificate.ambient 1 * PrimitiveAffineEightFrameRow29TopCertificate.ambient 1 * PrimitiveAffineEightFrameRow29TopCertificate.ambient 2]
def normalizer : Source := (PrimitiveAffineEightFrameRow29TopCertificate.ambient 0)⁻¹ * (PrimitiveAffineEightFrameRow29TopCertificate.ambient 0)⁻¹ * PrimitiveAffineEightFrameRow29TopCertificate.ambient 2 * PrimitiveAffineEightFrameRow29TopCertificate.ambient 0 * PrimitiveAffineEightFrameRow29TopCertificate.ambient 0

def sylowWord : Fin 3 → List (Fin 1) :=
  ![[], [0], [0, 0]]
def sylowElement (i : Fin 3) : Source :=
  ((sylowWord i).map sylowGenerator).prod
def sylowNext : Fin 3 → Fin 1 → Fin 3 :=
  ![![1], ![2], ![0]]
def cayley : FiniteCayleyCertificate sylowGenerator 3 where
  elements := sylowElement
  identity := 0
  identity_eq := by decide +kernel
  next := sylowNext
  next_eq := by decide +kernel
  words := sylowWord
  words_eq := by decide +kernel

theorem rows_injective : Function.Injective cayley.elements := by decide +kernel

def path : Fin 8 → List (Fin 1 ⊕ Fin 2) :=
  ![[], [], [], [.inr 0], [.inl 0, .inr 0], [.inr 0, .inl 0], [.inl 0, .inl 0], [.inl 0]]
def pointCertificate :
    GeneratedSylowNormalizerPointCertificate.Certificate (G := Source) (Fin 8) 1 3 where
  generators := sylowGenerator
  cayley := cayley
  rows_injective := rows_injective
  group_factorization := by rw [PrimitiveAffineEightFrameRow29TopCertificate.source_card]; decide +kernel
  normalizer := normalizer
  forward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  backward := by
    intro j
    apply (cayley.mem_closure_iff _).mpr
    fin_cases j
    · exact ⟨2, by decide +kernel⟩
  representative := 2
  path := path
  covers := by decide +kernel

abbrev literalStabilizer := MulAction.stabilizer Literal (0 : Fin 8)
abbrev stabilizer := MulAction.stabilizer Source (0 : Fin 8)

def stabilizerEquiv : stabilizer ≃* literalStabilizer where
  toFun h := ⟨PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv h.1, h.2⟩
  invFun h := ⟨PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.symm h.1, by
    change PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv
      (PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.symm h.1) ∈ literalStabilizer
    rw [MulEquiv.apply_symm_apply]
    exact h.2⟩
  left_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.symm_apply_apply h.1)
  right_inv h := Subtype.ext
    (PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.apply_symm_apply h.1)
  map_mul' h k := Subtype.ext
    (PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.map_mul h.1 k.1)

theorem source_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : stabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind stabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Source (ZMod 2))) ≤ 2 :=
  pointCertificate.head_le_two 0 f hf rho hL hdim hrho B

theorem literal_head_le_two {L V : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (f : literalStabilizer →* L) (hf : Function.Surjective f)
    (hL : Nat.card L = 3 ∨ Nat.card L = 6)
    (rho : Representation (ZMod 2) L V)
    (hdim : Module.finrank (ZMod 2) V = 2) (hrho : Function.Injective rho)
    (B : Subrepresentation (Representation.coind literalStabilizer.subtype (rho.comp f))) :
    Module.finrank (ZMod 2)
      (B.toRepresentation.IntertwiningMap (Representation.trivial (ZMod 2) Literal (ZMod 2))) ≤ 2 := by
  let eG := PrimitiveAffineEightFrameRow29TopCertificate.originalEquiv.symm
  let f' := f.comp stabilizerEquiv.toMonoidHom
  let eV : Representation.Equiv (rho.comp f)
      ((rho.comp f').comp stabilizerEquiv.symm.toMonoidHom) := {
    toLinearEquiv := LinearEquiv.refl (ZMod 2) V
    isIntertwining' := by
      intro h
      ext v
      change rho (f h) v = rho (f (stabilizerEquiv (stabilizerEquiv.symm h))) v
      rw [stabilizerEquiv.apply_symm_apply] }
  exact CoinducedGroupLocalTransport.uniform_head_le literalStabilizer stabilizer
    eG stabilizerEquiv.symm (fun _ => rfl) (rho.comp f) (rho.comp f') eV 2
    (fun A => source_head_le_two f' (hf.comp stabilizerEquiv.surjective) hL rho hdim hrho A) B

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop22NormalizerHead

end

end
