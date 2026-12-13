import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow1To22TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.FiniteNormalJoinWordRegistry
import SymmetricSubgroupAsymptotics.Primitive.Affine.FinitePermutationCodeGroup
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow23To24TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow25To26TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineSixteenFrameRow27TopCertificate
section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow2TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow2TopCertificate.group

def topAmbient : Fin 3 → Source := PrimitiveAffineSixteenFrameRow2TopCertificate.ambient
def topRepresentative : Fin 8 → Source := PrimitiveAffineSixteenFrameRow2TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow2TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow2TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow2TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow2TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow2TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 11 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow2TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 11 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow2TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 11,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow2TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow2TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 11 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 11 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5000969291085756810 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229785231184589925 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140522453682364720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531481147413097980 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306394160385775175 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059598923212932950 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136273564845565300 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 11) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 11) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 11) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 11) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow2TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow2TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow2TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow2TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow2TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow2TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 11) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 11) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 11 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 8 then 5
    else if x.index.val = 10 then 6
    else if x.index.val = 18 then 7
    else if x.index.val = 23 then 8
    else if x.index.val = 35 then 9
    else if x.index.val = 47 then 10
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 11,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 11) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 4 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))

private def state0Used : Fin 4 → Fin 11 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))

private def state1Generators : Fin 4 → Source :=
  (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨35⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))

private def state1Used : Fin 4 → Fin 11 :=
  (Fin.cases (6) (Fin.cases (9) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))

private def state2Generators : Fin 4 → Source :=
  (Fin.cases ((⟨23⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨35⟩ : Source)) (fun i => Fin.elim0 i)))))

private def state2Used : Fin 4 → Fin 11 :=
  (Fin.cases (8) (Fin.cases (5) (Fin.cases (6) (Fin.cases (9) (fun i => Fin.elim0 i)))))

private def state3Generators : Fin 4 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))

private def state3Used : Fin 4 → Fin 11 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (0) (fun i => Fin.elim0 i)))))

def stateGenerators : Fin 4 → Fin 4 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (fun i => Fin.elim0 i)))))

def stateUsed : Fin 4 → Fin 4 → Fin 11 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (fun i => Fin.elim0 i)))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 4) (k : Fin 4),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 8 → Fin 11 :=
  (Fin.cases (0) (Fin.cases (4) (Fin.cases (1) (Fin.cases (6) (Fin.cases (7) (Fin.cases (8) (Fin.cases (3) (Fin.cases (10) (fun i => Fin.elim0 i)))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 8,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 3 → Fin 11 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (fun i => Fin.elim0 i))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 3,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 4 → Fin 8 → Fin 4 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (3) (Fin.cases (3) (Fin.cases (1) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (fun i => Fin.elim0 i)))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (3) (Fin.cases (3) (Fin.cases (1) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (fun i => Fin.elim0 i)))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (3) (Fin.cases (3) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (Fin.cases (2) (fun i => Fin.elim0 i)))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))) (fun i => Fin.elim0 i)))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow2NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow3TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow3TopCertificate.group

def topAmbient : Fin 3 → Source := PrimitiveAffineSixteenFrameRow3TopCertificate.ambient
def topRepresentative : Fin 10 → Source := PrimitiveAffineSixteenFrameRow3TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow3TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow3TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow3TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow3TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow3TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 17 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow3TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 17 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow3TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 17,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow3TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow3TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 17 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 17 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445575125964165920 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8526492917087123850 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636070175845 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140522453682364720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3468281741907889050 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531514004418198765 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230666158518800 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748318804156720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306412779068999510 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770992866645575 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311268504689168350 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938744541475 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160528176500 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 17) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 17) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 17) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 17) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow3TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow3TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow3TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow3TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow3TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow3TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 17) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 17) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 17 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 8 then 6
    else if x.index.val = 10 then 7
    else if x.index.val = 22 then 8
    else if x.index.val = 40 then 9
    else if x.index.val = 48 then 10
    else if x.index.val = 75 then 11
    else if x.index.val = 76 then 12
    else if x.index.val = 88 then 13
    else if x.index.val = 92 then 14
    else if x.index.val = 93 then 15
    else if x.index.val = 95 then 16
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 17,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 17) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 5 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state0Used : Fin 5 → Fin 17 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state1Generators : Fin 5 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state1Used : Fin 5 → Fin 17 :=
  (Fin.cases (13) (Fin.cases (15) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state2Generators : Fin 5 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state2Used : Fin 5 → Fin 17 :=
  (Fin.cases (13) (Fin.cases (15) (Fin.cases (7) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state3Generators : Fin 5 → Source :=
  (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state3Used : Fin 5 → Fin 17 :=
  (Fin.cases (12) (Fin.cases (2) (Fin.cases (11) (Fin.cases (6) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state4Generators : Fin 5 → Source :=
  (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state4Used : Fin 5 → Fin 17 :=
  (Fin.cases (12) (Fin.cases (2) (Fin.cases (11) (Fin.cases (6) (Fin.cases (7) (fun i => Fin.elim0 i))))))

private def state5Generators : Fin 5 → Source :=
  (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state5Used : Fin 5 → Fin 17 :=
  (Fin.cases (4) (Fin.cases (12) (Fin.cases (2) (Fin.cases (11) (Fin.cases (6) (fun i => Fin.elim0 i))))))

private def state6Generators : Fin 5 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state6Used : Fin 5 → Fin 17 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

def stateGenerators : Fin 7 → Fin 5 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (fun i => Fin.elim0 i))))))))

def stateUsed : Fin 7 → Fin 5 → Fin 17 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (fun i => Fin.elim0 i))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 7) (k : Fin 5),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 10 → Fin 17 :=
  (Fin.cases (0) (Fin.cases (7) (Fin.cases (9) (Fin.cases (4) (Fin.cases (8) (Fin.cases (1) (Fin.cases (14) (Fin.cases (16) (Fin.cases (10) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 10,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 3 → Fin 17 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (fun i => Fin.elim0 i))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 3,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 7 → Fin 10 → Fin 7 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (1) (Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (1) (Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (2) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (2) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (3) (Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (fun i => Fin.elim0 i)))))))))))) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow3NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow4TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow4TopCertificate.group

def topAmbient : Fin 3 → Source := PrimitiveAffineSixteenFrameRow4TopCertificate.ambient
def topRepresentative : Fin 10 → Source := PrimitiveAffineSixteenFrameRow4TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow4TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow4TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow4TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow4TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow4TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 15 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow4TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 15 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow4TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 15,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow4TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow4TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 15 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 15 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445575125964165920 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086055326557976970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136240708629853285 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140522453682364720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938744541475 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230666158518800 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229752374968870260 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229785230967330375 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748318804156720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531462528479190735 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306427016601487190 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 15) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 15) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 15) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 15) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow4TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow4TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow4TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow4TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow4TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow4TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 15) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 15) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 15 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 8 then 5
    else if x.index.val = 12 then 6
    else if x.index.val = 13 then 7
    else if x.index.val = 35 then 8
    else if x.index.val = 36 then 9
    else if x.index.val = 64 then 10
    else if x.index.val = 65 then 11
    else if x.index.val = 73 then 12
    else if x.index.val = 75 then 13
    else if x.index.val = 91 then 14
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 15,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 15) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 5 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state0Used : Fin 5 → Fin 15 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state1Generators : Fin 5 → Source :=
  (Fin.cases ((⟨64⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state1Used : Fin 5 → Fin 15 :=
  (Fin.cases (10) (Fin.cases (6) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state2Generators : Fin 5 → Source :=
  (Fin.cases ((⟨64⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state2Used : Fin 5 → Fin 15 :=
  (Fin.cases (10) (Fin.cases (6) (Fin.cases (7) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state3Generators : Fin 5 → Source :=
  (Fin.cases ((⟨91⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state3Used : Fin 5 → Fin 15 :=
  (Fin.cases (14) (Fin.cases (13) (Fin.cases (6) (Fin.cases (5) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state4Generators : Fin 5 → Source :=
  (Fin.cases ((⟨91⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state4Used : Fin 5 → Fin 15 :=
  (Fin.cases (14) (Fin.cases (13) (Fin.cases (6) (Fin.cases (5) (Fin.cases (7) (fun i => Fin.elim0 i))))))

private def state5Generators : Fin 5 → Source :=
  (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨91⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state5Used : Fin 5 → Fin 15 :=
  (Fin.cases (4) (Fin.cases (14) (Fin.cases (13) (Fin.cases (6) (Fin.cases (5) (fun i => Fin.elim0 i))))))

private def state6Generators : Fin 5 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state6Used : Fin 5 → Fin 15 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

def stateGenerators : Fin 7 → Fin 5 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (fun i => Fin.elim0 i))))))))

def stateUsed : Fin 7 → Fin 5 → Fin 15 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (fun i => Fin.elim0 i))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 7) (k : Fin 5),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 10 → Fin 15 :=
  (Fin.cases (0) (Fin.cases (7) (Fin.cases (12) (Fin.cases (4) (Fin.cases (9) (Fin.cases (1) (Fin.cases (10) (Fin.cases (11) (Fin.cases (3) (Fin.cases (8) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 10,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 3 → Fin 15 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (fun i => Fin.elim0 i))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 3,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 7 → Fin 10 → Fin 7 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (1) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (1) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (2) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (2) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (fun i => Fin.elim0 i)))))))))))) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow4NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow5TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow5TopCertificate.group

def topAmbient : Fin 3 → Source := PrimitiveAffineSixteenFrameRow5TopCertificate.ambient
def topRepresentative : Fin 10 → Source := PrimitiveAffineSixteenFrameRow5TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow5TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow5TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow5TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow5TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow5TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 15 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow5TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 15 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow5TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 15,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow5TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow5TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 15 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 15 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445575125964165920 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441406881614903690 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770993652102245 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140522453682364720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230666158518800 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946947782215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311287123121732845 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748318804156720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222089946621300 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849650554710 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938744541475 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 15) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 15) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 15) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 15) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow5TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow5TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow5TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow5TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow5TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow5TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 15) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 15) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 15 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 11 then 5
    else if x.index.val = 27 then 6
    else if x.index.val = 30 then 7
    else if x.index.val = 34 then 8
    else if x.index.val = 52 then 9
    else if x.index.val = 59 then 10
    else if x.index.val = 72 then 11
    else if x.index.val = 88 then 12
    else if x.index.val = 92 then 13
    else if x.index.val = 93 then 14
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 15,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 15) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 5 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state0Used : Fin 5 → Fin 15 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state1Generators : Fin 5 → Source :=
  (Fin.cases ((⟨52⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state1Used : Fin 5 → Fin 15 :=
  (Fin.cases (9) (Fin.cases (14) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state2Generators : Fin 5 → Source :=
  (Fin.cases ((⟨52⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨11⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state2Used : Fin 5 → Fin 15 :=
  (Fin.cases (9) (Fin.cases (14) (Fin.cases (5) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state3Generators : Fin 5 → Source :=
  (Fin.cases ((⟨30⟩ : Source)) (Fin.cases ((⟨34⟩ : Source)) (Fin.cases ((⟨92⟩ : Source)) (Fin.cases ((⟨52⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state3Used : Fin 5 → Fin 15 :=
  (Fin.cases (7) (Fin.cases (8) (Fin.cases (13) (Fin.cases (9) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state4Generators : Fin 5 → Source :=
  (Fin.cases ((⟨30⟩ : Source)) (Fin.cases ((⟨34⟩ : Source)) (Fin.cases ((⟨92⟩ : Source)) (Fin.cases ((⟨52⟩ : Source)) (Fin.cases ((⟨11⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state4Used : Fin 5 → Fin 15 :=
  (Fin.cases (7) (Fin.cases (8) (Fin.cases (13) (Fin.cases (9) (Fin.cases (5) (fun i => Fin.elim0 i))))))

private def state5Generators : Fin 5 → Source :=
  (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨30⟩ : Source)) (Fin.cases ((⟨34⟩ : Source)) (Fin.cases ((⟨92⟩ : Source)) (Fin.cases ((⟨52⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state5Used : Fin 5 → Fin 15 :=
  (Fin.cases (4) (Fin.cases (7) (Fin.cases (8) (Fin.cases (13) (Fin.cases (9) (fun i => Fin.elim0 i))))))

private def state6Generators : Fin 5 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state6Used : Fin 5 → Fin 15 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

def stateGenerators : Fin 7 → Fin 5 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (fun i => Fin.elim0 i))))))))

def stateUsed : Fin 7 → Fin 5 → Fin 15 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (fun i => Fin.elim0 i))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 7) (k : Fin 5),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 10 → Fin 15 :=
  (Fin.cases (0) (Fin.cases (5) (Fin.cases (10) (Fin.cases (4) (Fin.cases (6) (Fin.cases (1) (Fin.cases (9) (Fin.cases (11) (Fin.cases (12) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 10,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 3 → Fin 15 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (fun i => Fin.elim0 i))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 3,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 7 → Fin 10 → Fin 7 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (1) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (1) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (2) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (2) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (fun i => Fin.elim0 i)))))))))))) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow5NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow6TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow6TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow6TopCertificate.ambient
def topRepresentative : Fin 9 → Source := PrimitiveAffineSixteenFrameRow6TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow6TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow6TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow6TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow6TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow6TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 25 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow6TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 25 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow6TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 25,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow6TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow6TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 25 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 25 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360489091245937440 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8526492917087123850 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636070175845 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364741986573291570 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445624668913283330 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849650554710 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531481147413097980 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378211813142490620 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655952174555905 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059580303744267365 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160528176500 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136240708629853285 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311319980126825980 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310711081721798960 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271338832400 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229785231184589925 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157984933357940220 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333259045212210 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306394160385775175 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839267903840530960 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924316701125456400 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 25) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 25) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 25) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 25) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow6TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow6TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow6TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow6TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow6TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow6TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 25) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 25) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 25 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 8 then 5
    else if x.index.val = 13 then 6
    else if x.index.val = 48 then 7
    else if x.index.val = 54 then 8
    else if x.index.val = 72 then 9
    else if x.index.val = 85 then 10
    else if x.index.val = 93 then 11
    else if x.index.val = 125 then 12
    else if x.index.val = 131 then 13
    else if x.index.val = 144 then 14
    else if x.index.val = 154 then 15
    else if x.index.val = 155 then 16
    else if x.index.val = 162 then 17
    else if x.index.val = 173 then 18
    else if x.index.val = 174 then 19
    else if x.index.val = 180 then 20
    else if x.index.val = 181 then 21
    else if x.index.val = 182 then 22
    else if x.index.val = 187 then 23
    else if x.index.val = 191 then 24
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 25,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 25) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 25 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨144⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 25 :=
  (Fin.cases (14) (Fin.cases (11) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨144⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨174⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 25 :=
  (Fin.cases (14) (Fin.cases (11) (Fin.cases (7) (Fin.cases (19) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨144⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨180⟩ : Source)) (Fin.cases ((⟨85⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 25 :=
  (Fin.cases (14) (Fin.cases (11) (Fin.cases (20) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨144⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨54⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 25 :=
  (Fin.cases (14) (Fin.cases (11) (Fin.cases (8) (Fin.cases (3) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨144⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨154⟩ : Source)) (Fin.cases ((⟨131⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 25 :=
  (Fin.cases (14) (Fin.cases (11) (Fin.cases (15) (Fin.cases (13) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨191⟩ : Source)) (Fin.cases ((⟨162⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 25 :=
  (Fin.cases (24) (Fin.cases (17) (Fin.cases (11) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨131⟩ : Source)) (Fin.cases ((⟨154⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨187⟩ : Source)) (Fin.cases ((⟨191⟩ : Source)) (Fin.cases ((⟨72⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 25 :=
  (Fin.cases (13) (Fin.cases (15) (Fin.cases (21) (Fin.cases (23) (Fin.cases (24) (Fin.cases (9) (fun i => Fin.elim0 i)))))))

private def state8Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state8Used : Fin 6 → Fin 25 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 9 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (fun i => Fin.elim0 i))))))))))

def stateUsed : Fin 9 → Fin 6 → Fin 25 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (fun i => Fin.elim0 i))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 9) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 9 → Fin 25 :=
  (Fin.cases (0) (Fin.cases (23) (Fin.cases (16) (Fin.cases (18) (Fin.cases (11) (Fin.cases (12) (Fin.cases (22) (Fin.cases (13) (Fin.cases (6) (fun i => Fin.elim0 i))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 9,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 25 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 9 → Fin 9 → Fin 9 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (6) (Fin.cases (8) (Fin.cases (8) (Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (5) (Fin.cases (3) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (6) (Fin.cases (8) (Fin.cases (8) (Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (5) (Fin.cases (3) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (7) (Fin.cases (8) (Fin.cases (8) (Fin.cases (2) (Fin.cases (7) (Fin.cases (2) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (7) (Fin.cases (8) (Fin.cases (8) (Fin.cases (3) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (3) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (7) (Fin.cases (8) (Fin.cases (8) (Fin.cases (4) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (7) (Fin.cases (8) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (5) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (8) (Fin.cases (8) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (8) (Fin.cases (8) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (fun i => Fin.elim0 i))))))))))) (fun i => Fin.elim0 i))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow6NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow7TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow7TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow7TopCertificate.ambient
def topRepresentative : Fin 17 → Source := PrimitiveAffineSixteenFrameRow7TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow7TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow7TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow7TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow7TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow7TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 24 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow7TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 24 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow7TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 24,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow7TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow7TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 24 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 24 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445575125964165920 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8526492917087123850 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636070175845 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258792579600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140522453682364720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3468281741907889050 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11005203506634036000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531514004418198765 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229752374467523685 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230666158518800 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6217201477468430640 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160528176500 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655951353721360 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748318804156720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360538632908247840 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306412779068999510 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136273565129659975 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090163865430 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770992866645575 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8387352866854609200 : Fin (16 ^ 16))) (fun i => Fin.elim0 i)))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 24) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 24) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 24) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 24) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow7TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow7TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow7TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow7TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow7TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow7TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 24) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 24) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 24 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 6 then 6
    else if x.index.val = 8 then 7
    else if x.index.val = 10 then 8
    else if x.index.val = 15 then 9
    else if x.index.val = 16 then 10
    else if x.index.val = 19 then 11
    else if x.index.val = 44 then 12
    else if x.index.val = 45 then 13
    else if x.index.val = 48 then 14
    else if x.index.val = 82 then 15
    else if x.index.val = 88 then 16
    else if x.index.val = 91 then 17
    else if x.index.val = 94 then 18
    else if x.index.val = 106 then 19
    else if x.index.val = 110 then 20
    else if x.index.val = 128 then 21
    else if x.index.val = 130 then 22
    else if x.index.val = 135 then 23
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 24,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 24) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 24 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨82⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 24 :=
  (Fin.cases (16) (Fin.cases (15) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨82⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 24 :=
  (Fin.cases (16) (Fin.cases (15) (Fin.cases (14) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨82⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 24 :=
  (Fin.cases (16) (Fin.cases (15) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨82⟩ : Source)) (Fin.cases ((⟨16⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 24 :=
  (Fin.cases (16) (Fin.cases (15) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨88⟩ : Source)) (Fin.cases ((⟨82⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨16⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 24 :=
  (Fin.cases (16) (Fin.cases (15) (Fin.cases (4) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 24 :=
  (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 24 :=
  (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (14) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state8Generators : Fin 6 → Source :=
  (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state8Used : Fin 6 → Fin 24 :=
  (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (4) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state9Generators : Fin 6 → Source :=
  (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨16⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state9Used : Fin 6 → Fin 24 :=
  (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (10) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state10Generators : Fin 6 → Source :=
  (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨16⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state10Used : Fin 6 → Fin 24 :=
  (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (4) (Fin.cases (10) (fun i => Fin.elim0 i)))))))

private def state11Generators : Fin 6 → Source :=
  (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state11Used : Fin 6 → Fin 24 :=
  (Fin.cases (5) (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state12Generators : Fin 6 → Source :=
  (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state12Used : Fin 6 → Fin 24 :=
  (Fin.cases (5) (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (14) (fun i => Fin.elim0 i)))))))

private def state13Generators : Fin 6 → Source :=
  (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state13Used : Fin 6 → Fin 24 :=
  (Fin.cases (5) (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (Fin.cases (4) (fun i => Fin.elim0 i)))))))

private def state14Generators : Fin 6 → Source :=
  (Fin.cases ((⟨16⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨128⟩ : Source)) (Fin.cases ((⟨130⟩ : Source)) (Fin.cases ((⟨10⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state14Used : Fin 6 → Fin 24 :=
  (Fin.cases (10) (Fin.cases (5) (Fin.cases (2) (Fin.cases (21) (Fin.cases (22) (Fin.cases (8) (fun i => Fin.elim0 i)))))))

private def state15Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state15Used : Fin 6 → Fin 24 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 16 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (Fin.cases (state13Generators) (Fin.cases (state14Generators) (Fin.cases (state15Generators) (fun i => Fin.elim0 i)))))))))))))))))

def stateUsed : Fin 16 → Fin 6 → Fin 24 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (Fin.cases (state13Used) (Fin.cases (state14Used) (Fin.cases (state15Used) (fun i => Fin.elim0 i)))))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 16) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 17 → Fin 24 :=
  (Fin.cases (0) (Fin.cases (4) (Fin.cases (10) (Fin.cases (14) (Fin.cases (17) (Fin.cases (11) (Fin.cases (23) (Fin.cases (5) (Fin.cases (13) (Fin.cases (7) (Fin.cases (18) (Fin.cases (1) (Fin.cases (15) (Fin.cases (12) (Fin.cases (20) (Fin.cases (9) (Fin.cases (19) (fun i => Fin.elim0 i))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 17,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 24 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 16 → Fin 17 → Fin 16 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (3) (Fin.cases (4) (Fin.cases (2) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (1) (Fin.cases (6) (Fin.cases (7) (Fin.cases (8) (Fin.cases (9) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (3) (Fin.cases (4) (Fin.cases (2) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (1) (Fin.cases (6) (Fin.cases (7) (Fin.cases (8) (Fin.cases (9) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (5) (Fin.cases (5) (Fin.cases (2) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (2) (Fin.cases (7) (Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (3) (Fin.cases (5) (Fin.cases (5) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (3) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (5) (Fin.cases (4) (Fin.cases (5) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (4) (Fin.cases (9) (Fin.cases (10) (Fin.cases (10) (Fin.cases (9) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (5) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (8) (Fin.cases (9) (Fin.cases (7) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (8) (Fin.cases (9) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (Fin.cases (7) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (10) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (10) (Fin.cases (9) (Fin.cases (10) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (9) (Fin.cases (9) (Fin.cases (10) (Fin.cases (10) (Fin.cases (9) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (13) (Fin.cases (14) (Fin.cases (12) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (14) (Fin.cases (15) (Fin.cases (14) (Fin.cases (15) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i))))))))))))))))))) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow7NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow8TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow8TopCertificate.group

def topAmbient : Fin 3 → Source := PrimitiveAffineSixteenFrameRow8TopCertificate.ambient
def topRepresentative : Fin 17 → Source := PrimitiveAffineSixteenFrameRow8TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow8TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow8TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow8TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow8TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow8TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 21 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow8TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 21 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow8TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 21,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow8TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow8TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 21 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 21 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445575125964165920 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441373767669692810 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090447975525 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140522453682364720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230666158518800 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770993150748020 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920134157078303520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360538632908247840 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748318804156720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378178957147962605 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306394160385775175 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223004799745 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8387352866854609200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6217201477468430640 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258792579600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946446427990 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655951353721360 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11005203506634036000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059631779211408485 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 21) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 21) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 21) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 21) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow8TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow8TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow8TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow8TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow8TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow8TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 21) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 21) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 21 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 8 then 5
    else if x.index.val = 12 then 6
    else if x.index.val = 25 then 7
    else if x.index.val = 33 then 8
    else if x.index.val = 78 then 9
    else if x.index.val = 80 then 10
    else if x.index.val = 84 then 11
    else if x.index.val = 90 then 12
    else if x.index.val = 99 then 13
    else if x.index.val = 115 then 14
    else if x.index.val = 143 then 15
    else if x.index.val = 159 then 16
    else if x.index.val = 165 then 17
    else if x.index.val = 173 then 18
    else if x.index.val = 181 then 19
    else if x.index.val = 189 then 20
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 21,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 21) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 21 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 21 :=
  (Fin.cases (13) (Fin.cases (5) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨173⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 21 :=
  (Fin.cases (13) (Fin.cases (5) (Fin.cases (18) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨159⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 21 :=
  (Fin.cases (13) (Fin.cases (5) (Fin.cases (16) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 21 :=
  (Fin.cases (13) (Fin.cases (5) (Fin.cases (6) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨159⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 21 :=
  (Fin.cases (13) (Fin.cases (5) (Fin.cases (16) (Fin.cases (6) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 21 :=
  (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨173⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 21 :=
  (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (18) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state8Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨159⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state8Used : Fin 6 → Fin 21 :=
  (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (16) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state9Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state9Used : Fin 6 → Fin 21 :=
  (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (6) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state10Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨159⟩ : Source)) (Fin.cases ((⟨12⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state10Used : Fin 6 → Fin 21 :=
  (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (16) (Fin.cases (6) (fun i => Fin.elim0 i)))))))

private def state11Generators : Fin 6 → Source :=
  (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state11Used : Fin 6 → Fin 21 :=
  (Fin.cases (4) (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state12Generators : Fin 6 → Source :=
  (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨173⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state12Used : Fin 6 → Fin 21 :=
  (Fin.cases (4) (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (18) (fun i => Fin.elim0 i)))))))

private def state13Generators : Fin 6 → Source :=
  (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (Fin.cases ((⟨159⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state13Used : Fin 6 → Fin 21 :=
  (Fin.cases (4) (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (Fin.cases (16) (fun i => Fin.elim0 i)))))))

private def state14Generators : Fin 6 → Source :=
  (Fin.cases ((⟨12⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨99⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state14Used : Fin 6 → Fin 21 :=
  (Fin.cases (6) (Fin.cases (4) (Fin.cases (12) (Fin.cases (11) (Fin.cases (13) (Fin.cases (5) (fun i => Fin.elim0 i)))))))

private def state15Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state15Used : Fin 6 → Fin 21 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 16 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (Fin.cases (state13Generators) (Fin.cases (state14Generators) (Fin.cases (state15Generators) (fun i => Fin.elim0 i)))))))))))))))))

def stateUsed : Fin 16 → Fin 6 → Fin 21 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (Fin.cases (state13Used) (Fin.cases (state14Used) (Fin.cases (state15Used) (fun i => Fin.elim0 i)))))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 16) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 17 → Fin 21 :=
  (Fin.cases (0) (Fin.cases (16) (Fin.cases (6) (Fin.cases (18) (Fin.cases (10) (Fin.cases (15) (Fin.cases (14) (Fin.cases (4) (Fin.cases (8) (Fin.cases (19) (Fin.cases (9) (Fin.cases (1) (Fin.cases (13) (Fin.cases (7) (Fin.cases (12) (Fin.cases (20) (Fin.cases (17) (fun i => Fin.elim0 i))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 17,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 3 → Fin 21 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (fun i => Fin.elim0 i))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 3,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 16 → Fin 17 → Fin 16 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (3) (Fin.cases (4) (Fin.cases (2) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (1) (Fin.cases (7) (Fin.cases (6) (Fin.cases (9) (Fin.cases (8) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (3) (Fin.cases (4) (Fin.cases (2) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (1) (Fin.cases (7) (Fin.cases (6) (Fin.cases (9) (Fin.cases (8) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (5) (Fin.cases (5) (Fin.cases (2) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (2) (Fin.cases (7) (Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (3) (Fin.cases (5) (Fin.cases (5) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (3) (Fin.cases (10) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (5) (Fin.cases (4) (Fin.cases (5) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (4) (Fin.cases (10) (Fin.cases (9) (Fin.cases (9) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (5) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (8) (Fin.cases (9) (Fin.cases (7) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (6) (Fin.cases (7) (Fin.cases (6) (Fin.cases (9) (Fin.cases (8) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (Fin.cases (7) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (10) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (10) (Fin.cases (9) (Fin.cases (10) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (9) (Fin.cases (10) (Fin.cases (9) (Fin.cases (9) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (13) (Fin.cases (14) (Fin.cases (12) (Fin.cases (14) (Fin.cases (13) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (13) (Fin.cases (14) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (14) (Fin.cases (13) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (Fin.cases (15) (Fin.cases (13) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (14) (Fin.cases (15) (Fin.cases (14) (Fin.cases (15) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (fun i => Fin.elim0 i))))))))))))))))))) (Fin.cases ((Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i))))))))))))))))))) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow8NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow14TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow14TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow14TopCertificate.ambient
def topRepresentative : Fin 10 → Source := PrimitiveAffineSixteenFrameRow14TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow14TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow14TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow14TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow14TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow14TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 20 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow14TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 20 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow14TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 20,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow14TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow14TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 20 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 20 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297112935027778320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920133061863609120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072142180 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522270792435480970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9987804056977355040 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13441295465931626340 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748252107745465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531512973625064685 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445595892068682425 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13302040536721448910 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378212843935624700 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311286092583194590 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157985963896463055 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441539476097868035 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160526210165 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090165835590 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (fun i => Fin.elim0 i)))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 20) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 20) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 20) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 20) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow14TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow14TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow14TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow14TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow14TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow14TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 20) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 20) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 20 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 6 then 6
    else if x.index.val = 9 then 7
    else if x.index.val = 12 then 8
    else if x.index.val = 14 then 9
    else if x.index.val = 18 then 10
    else if x.index.val = 32 then 11
    else if x.index.val = 41 then 12
    else if x.index.val = 44 then 13
    else if x.index.val = 46 then 14
    else if x.index.val = 47 then 15
    else if x.index.val = 52 then 16
    else if x.index.val = 73 then 17
    else if x.index.val = 77 then 18
    else if x.index.val = 95 then 19
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 20,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 20) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 5 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state0Used : Fin 5 → Fin 20 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state1Generators : Fin 5 → Source :=
  (Fin.cases ((⟨95⟩ : Source)) (Fin.cases ((⟨46⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state1Used : Fin 5 → Fin 20 :=
  (Fin.cases (19) (Fin.cases (14) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state2Generators : Fin 5 → Source :=
  (Fin.cases ((⟨47⟩ : Source)) (Fin.cases ((⟨73⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state2Used : Fin 5 → Fin 20 :=
  (Fin.cases (15) (Fin.cases (17) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state3Generators : Fin 5 → Source :=
  (Fin.cases ((⟨41⟩ : Source)) (Fin.cases ((⟨77⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state3Used : Fin 5 → Fin 20 :=
  (Fin.cases (12) (Fin.cases (18) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state4Generators : Fin 5 → Source :=
  (Fin.cases ((⟨44⟩ : Source)) (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨14⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state4Used : Fin 5 → Fin 20 :=
  (Fin.cases (13) (Fin.cases (10) (Fin.cases (3) (Fin.cases (9) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state5Generators : Fin 5 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨44⟩ : Source)) (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨14⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state5Used : Fin 5 → Fin 20 :=
  (Fin.cases (7) (Fin.cases (13) (Fin.cases (10) (Fin.cases (3) (Fin.cases (9) (fun i => Fin.elim0 i))))))

private def state6Generators : Fin 5 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state6Used : Fin 5 → Fin 20 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (fun i => Fin.elim0 i))))))

def stateGenerators : Fin 7 → Fin 5 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (fun i => Fin.elim0 i))))))))

def stateUsed : Fin 7 → Fin 5 → Fin 20 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (fun i => Fin.elim0 i))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 7) (k : Fin 5),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 10 → Fin 20 :=
  (Fin.cases (0) (Fin.cases (1) (Fin.cases (7) (Fin.cases (19) (Fin.cases (16) (Fin.cases (3) (Fin.cases (8) (Fin.cases (11) (Fin.cases (17) (Fin.cases (18) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 10,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 20 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 7 → Fin 10 → Fin 7 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (6) (Fin.cases (5) (Fin.cases (1) (Fin.cases (6) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (2) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (6) (Fin.cases (5) (Fin.cases (1) (Fin.cases (6) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (6) (Fin.cases (5) (Fin.cases (4) (Fin.cases (6) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (2) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (6) (Fin.cases (5) (Fin.cases (4) (Fin.cases (6) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (4) (Fin.cases (6) (Fin.cases (4) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (fun i => Fin.elim0 i)))))))))))) (fun i => Fin.elim0 i))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow14NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow15TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow15TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow15TopCertificate.ambient
def topRepresentative : Fin 10 → Source := PrimitiveAffineSixteenFrameRow15TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow15TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow15TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow15TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow15TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow15TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 16 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow15TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 16 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow15TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 16,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow15TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow15TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 16 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 16 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297112935027778320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920133061863609120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059580303742301540 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5005207843419109770 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140538944302128010 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531496416273485790 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946949744215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306412779288224885 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12216935882818645245 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441539476097868035 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849648592710 : Fin (16 ^ 16))) (fun i => Fin.elim0 i)))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 16) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 16) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 16) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 16) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow15TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow15TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow15TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow15TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow15TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow15TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 16) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 16) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 16 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 7 then 5
    else if x.index.val = 9 then 6
    else if x.index.val = 14 then 7
    else if x.index.val = 15 then 8
    else if x.index.val = 17 then 9
    else if x.index.val = 24 then 10
    else if x.index.val = 44 then 11
    else if x.index.val = 48 then 12
    else if x.index.val = 60 then 13
    else if x.index.val = 80 then 14
    else if x.index.val = 90 then 15
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 16,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 16) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 5 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state0Used : Fin 5 → Fin 16 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state1Generators : Fin 5 → Source :=
  (Fin.cases ((⟨80⟩ : Source)) (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state1Used : Fin 5 → Fin 16 :=
  (Fin.cases (14) (Fin.cases (9) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state2Generators : Fin 5 → Source :=
  (Fin.cases ((⟨24⟩ : Source)) (Fin.cases ((⟨15⟩ : Source)) (Fin.cases ((⟨14⟩ : Source)) (Fin.cases ((⟨80⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state2Used : Fin 5 → Fin 16 :=
  (Fin.cases (10) (Fin.cases (8) (Fin.cases (7) (Fin.cases (14) (Fin.cases (0) (fun i => Fin.elim0 i))))))

private def state3Generators : Fin 5 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨24⟩ : Source)) (Fin.cases ((⟨15⟩ : Source)) (Fin.cases ((⟨14⟩ : Source)) (Fin.cases ((⟨80⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state3Used : Fin 5 → Fin 16 :=
  (Fin.cases (6) (Fin.cases (10) (Fin.cases (8) (Fin.cases (7) (Fin.cases (14) (fun i => Fin.elim0 i))))))

private def state4Generators : Fin 5 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))

private def state4Used : Fin 5 → Fin 16 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (fun i => Fin.elim0 i))))))

def stateGenerators : Fin 5 → Fin 5 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (fun i => Fin.elim0 i))))))

def stateUsed : Fin 5 → Fin 5 → Fin 16 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (fun i => Fin.elim0 i))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 5) (k : Fin 5),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 10 → Fin 16 :=
  (Fin.cases (0) (Fin.cases (1) (Fin.cases (6) (Fin.cases (14) (Fin.cases (13) (Fin.cases (10) (Fin.cases (5) (Fin.cases (12) (Fin.cases (15) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 10,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 16 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 5 → Fin 10 → Fin 5 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (4) (Fin.cases (3) (Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (4) (Fin.cases (2) (Fin.cases (2) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (4) (Fin.cases (3) (Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (4) (Fin.cases (2) (Fin.cases (2) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (4) (Fin.cases (3) (Fin.cases (2) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (4) (Fin.cases (2) (Fin.cases (2) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (Fin.cases (4) (Fin.cases (3) (Fin.cases (4) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))) (fun i => Fin.elim0 i))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow15NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow16TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow16TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow16TopCertificate.ambient
def topRepresentative : Fin 14 → Source := PrimitiveAffineSixteenFrameRow16TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow16TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow16TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow16TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow16TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow16TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 24 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow16TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 24 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow16TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 24,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow16TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow16TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 24 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 24 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445592649428767520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072142180 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522270792435480970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086256081351086640 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297112935027778320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18288593626878994260 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531512973625064685 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238972199744905520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14906726159964840720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748252107745465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6217164301970480010 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441539476097868035 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059580304531670615 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311286092583194590 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770992864675415 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086222966900596995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160526210165 : Fin (16 ^ 16))) (fun i => Fin.elim0 i)))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 24) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 24) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 24) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 24) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow16TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow16TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow16TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow16TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow16TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow16TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 24) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 24) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 24 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 8 then 6
    else if x.index.val = 9 then 7
    else if x.index.val = 10 then 8
    else if x.index.val = 13 then 9
    else if x.index.val = 16 then 10
    else if x.index.val = 17 then 11
    else if x.index.val = 25 then 12
    else if x.index.val = 32 then 13
    else if x.index.val = 46 then 14
    else if x.index.val = 56 then 15
    else if x.index.val = 66 then 16
    else if x.index.val = 93 then 17
    else if x.index.val = 94 then 18
    else if x.index.val = 139 then 19
    else if x.index.val = 161 then 20
    else if x.index.val = 173 then 21
    else if x.index.val = 179 then 22
    else if x.index.val = 184 then 23
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 24,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 24) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 24 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨173⟩ : Source)) (Fin.cases ((⟨161⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 24 :=
  (Fin.cases (21) (Fin.cases (20) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨173⟩ : Source)) (Fin.cases ((⟨161⟩ : Source)) (Fin.cases ((⟨25⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 24 :=
  (Fin.cases (21) (Fin.cases (20) (Fin.cases (12) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨94⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 24 :=
  (Fin.cases (17) (Fin.cases (4) (Fin.cases (18) (Fin.cases (9) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨94⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (Fin.cases ((⟨25⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 24 :=
  (Fin.cases (17) (Fin.cases (4) (Fin.cases (18) (Fin.cases (9) (Fin.cases (12) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨94⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 24 :=
  (Fin.cases (7) (Fin.cases (17) (Fin.cases (4) (Fin.cases (18) (Fin.cases (9) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨94⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 24 :=
  (Fin.cases (7) (Fin.cases (17) (Fin.cases (4) (Fin.cases (18) (Fin.cases (9) (Fin.cases (6) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨94⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (Fin.cases ((⟨25⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 24 :=
  (Fin.cases (7) (Fin.cases (17) (Fin.cases (4) (Fin.cases (18) (Fin.cases (9) (Fin.cases (12) (fun i => Fin.elim0 i)))))))

private def state8Generators : Fin 6 → Source :=
  (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨94⟩ : Source)) (Fin.cases ((⟨13⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state8Used : Fin 6 → Fin 24 :=
  (Fin.cases (11) (Fin.cases (7) (Fin.cases (17) (Fin.cases (4) (Fin.cases (18) (Fin.cases (9) (fun i => Fin.elim0 i)))))))

private def state9Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state9Used : Fin 6 → Fin 24 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 10 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (fun i => Fin.elim0 i)))))))))))

def stateUsed : Fin 10 → Fin 6 → Fin 24 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 10) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 14 → Fin 24 :=
  (Fin.cases (0) (Fin.cases (12) (Fin.cases (6) (Fin.cases (11) (Fin.cases (7) (Fin.cases (10) (Fin.cases (22) (Fin.cases (15) (Fin.cases (19) (Fin.cases (3) (Fin.cases (16) (Fin.cases (13) (Fin.cases (14) (Fin.cases (23) (fun i => Fin.elim0 i)))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 14,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 24 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 10 → Fin 14 → Fin 10 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (2) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (1) (Fin.cases (6) (Fin.cases (8) (Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (8) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (2) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (1) (Fin.cases (6) (Fin.cases (8) (Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (8) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (2) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (2) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (3) (Fin.cases (6) (Fin.cases (8) (Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (8) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (7) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (5) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (9) (Fin.cases (9) (Fin.cases (8) (Fin.cases (8) (Fin.cases (9) (Fin.cases (8) (Fin.cases (9) (Fin.cases (8) (Fin.cases (8) (Fin.cases (9) (Fin.cases (9) (Fin.cases (8) (Fin.cases (8) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))) (fun i => Fin.elim0 i)))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow16NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow17TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow17TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow17TopCertificate.ambient
def topRepresentative : Fin 14 → Source := PrimitiveAffineSixteenFrameRow17TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow17TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow17TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow17TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow17TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow17TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 19 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow17TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 19 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow17TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 19,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow17TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow17TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 19 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 19 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445592649428767520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770993654068580 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445629006266546570 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297112935027778320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238972199744905520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14906726159964840720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8387373609776097465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140538944302128010 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441539476097868035 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946949744215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311269535231638765 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849648592710 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086222966900596995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 19) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 19) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 19) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 19) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow17TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow17TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow17TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow17TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow17TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow17TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 19) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 19) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 19 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 8 then 5
    else if x.index.val = 9 then 6
    else if x.index.val = 17 then 7
    else if x.index.val = 18 then 8
    else if x.index.val = 29 then 9
    else if x.index.val = 37 then 10
    else if x.index.val = 57 then 11
    else if x.index.val = 74 then 12
    else if x.index.val = 90 then 13
    else if x.index.val = 98 then 14
    else if x.index.val = 112 then 15
    else if x.index.val = 116 then 16
    else if x.index.val = 153 then 17
    else if x.index.val = 190 then 18
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 19,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 19) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 19 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 19 :=
  (Fin.cases (15) (Fin.cases (18) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 19 :=
  (Fin.cases (15) (Fin.cases (18) (Fin.cases (9) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨98⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 19 :=
  (Fin.cases (13) (Fin.cases (14) (Fin.cases (18) (Fin.cases (15) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨98⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 19 :=
  (Fin.cases (13) (Fin.cases (14) (Fin.cases (18) (Fin.cases (15) (Fin.cases (9) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨98⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 19 :=
  (Fin.cases (6) (Fin.cases (13) (Fin.cases (14) (Fin.cases (18) (Fin.cases (15) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨98⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨8⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 19 :=
  (Fin.cases (6) (Fin.cases (13) (Fin.cases (14) (Fin.cases (18) (Fin.cases (15) (Fin.cases (5) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨98⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨112⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 19 :=
  (Fin.cases (6) (Fin.cases (13) (Fin.cases (14) (Fin.cases (18) (Fin.cases (15) (Fin.cases (9) (fun i => Fin.elim0 i)))))))

private def state8Generators : Fin 6 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨90⟩ : Source)) (Fin.cases ((⟨98⟩ : Source)) (Fin.cases ((⟨190⟩ : Source)) (Fin.cases ((⟨112⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state8Used : Fin 6 → Fin 19 :=
  (Fin.cases (8) (Fin.cases (6) (Fin.cases (13) (Fin.cases (14) (Fin.cases (18) (Fin.cases (15) (fun i => Fin.elim0 i)))))))

private def state9Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state9Used : Fin 6 → Fin 19 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 10 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (fun i => Fin.elim0 i)))))))))))

def stateUsed : Fin 10 → Fin 6 → Fin 19 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (fun i => Fin.elim0 i)))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 10) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 14 → Fin 19 :=
  (Fin.cases (0) (Fin.cases (9) (Fin.cases (5) (Fin.cases (8) (Fin.cases (6) (Fin.cases (7) (Fin.cases (15) (Fin.cases (12) (Fin.cases (17) (Fin.cases (3) (Fin.cases (13) (Fin.cases (10) (Fin.cases (11) (Fin.cases (16) (fun i => Fin.elim0 i)))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 14,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 19 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 10 → Fin 14 → Fin 10 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (2) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (1) (Fin.cases (6) (Fin.cases (8) (Fin.cases (4) (Fin.cases (3) (Fin.cases (8) (Fin.cases (6) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (2) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (1) (Fin.cases (6) (Fin.cases (8) (Fin.cases (4) (Fin.cases (3) (Fin.cases (8) (Fin.cases (6) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (2) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (2) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (3) (Fin.cases (6) (Fin.cases (8) (Fin.cases (4) (Fin.cases (3) (Fin.cases (8) (Fin.cases (6) (Fin.cases (3) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (7) (Fin.cases (6) (Fin.cases (8) (Fin.cases (5) (Fin.cases (7) (Fin.cases (5) (Fin.cases (6) (Fin.cases (8) (Fin.cases (7) (Fin.cases (5) (Fin.cases (8) (Fin.cases (6) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (6) (Fin.cases (9) (Fin.cases (9) (Fin.cases (6) (Fin.cases (9) (Fin.cases (6) (Fin.cases (6) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (9) (Fin.cases (9) (Fin.cases (8) (Fin.cases (8) (Fin.cases (9) (Fin.cases (8) (Fin.cases (9) (Fin.cases (8) (Fin.cases (9) (Fin.cases (8) (Fin.cases (8) (Fin.cases (9) (Fin.cases (8) (fun i => Fin.elim0 i)))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))) (fun i => Fin.elim0 i)))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow17NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow18TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow18TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow18TopCertificate.ambient
def topRepresentative : Fin 11 → Source := PrimitiveAffineSixteenFrameRow18TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow18TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow18TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow18TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow18TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow18TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 22 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow18TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 22 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow18TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 22,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow18TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow18TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 22 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 22 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11208016699985375520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445607144943391520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613161031497060 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445595892319369610 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (16126957421119349520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238972199523721520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849364501860 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358881059120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306412779572315735 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5140576181668579995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2391639956225563275 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17076881673873269520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924370495843471410 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531463559272320990 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9996074734051446525 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271907016995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8387336372409645480 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (fun i => Fin.elim0 i)))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 22) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 22) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 22) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 22) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow18TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow18TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow18TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow18TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow18TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow18TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 22) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 22) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 22 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 9 then 6
    else if x.index.val = 10 then 7
    else if x.index.val = 19 then 8
    else if x.index.val = 22 then 9
    else if x.index.val = 24 then 10
    else if x.index.val = 45 then 11
    else if x.index.val = 49 then 12
    else if x.index.val = 51 then 13
    else if x.index.val = 68 then 14
    else if x.index.val = 74 then 15
    else if x.index.val = 85 then 16
    else if x.index.val = 108 then 17
    else if x.index.val = 126 then 18
    else if x.index.val = 149 then 19
    else if x.index.val = 177 then 20
    else if x.index.val = 179 then 21
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 22,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 22) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 22 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨177⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 22 :=
  (Fin.cases (20) (Fin.cases (8) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨177⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨85⟩ : Source)) (Fin.cases ((⟨22⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 22 :=
  (Fin.cases (20) (Fin.cases (8) (Fin.cases (16) (Fin.cases (9) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨177⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨51⟩ : Source)) (Fin.cases ((⟨85⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 22 :=
  (Fin.cases (20) (Fin.cases (8) (Fin.cases (13) (Fin.cases (16) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨179⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 22 :=
  (Fin.cases (5) (Fin.cases (21) (Fin.cases (8) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨22⟩ : Source)) (Fin.cases ((⟨85⟩ : Source)) (Fin.cases ((⟨126⟩ : Source)) (Fin.cases ((⟨74⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 22 :=
  (Fin.cases (9) (Fin.cases (16) (Fin.cases (18) (Fin.cases (15) (Fin.cases (5) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨108⟩ : Source)) (Fin.cases ((⟨22⟩ : Source)) (Fin.cases ((⟨85⟩ : Source)) (Fin.cases ((⟨126⟩ : Source)) (Fin.cases ((⟨74⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 22 :=
  (Fin.cases (17) (Fin.cases (9) (Fin.cases (16) (Fin.cases (18) (Fin.cases (15) (Fin.cases (5) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 22 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 8 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (fun i => Fin.elim0 i)))))))))

def stateUsed : Fin 8 → Fin 6 → Fin 22 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (fun i => Fin.elim0 i)))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 8) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 11 → Fin 22 :=
  (Fin.cases (0) (Fin.cases (5) (Fin.cases (6) (Fin.cases (14) (Fin.cases (10) (Fin.cases (7) (Fin.cases (21) (Fin.cases (3) (Fin.cases (11) (Fin.cases (19) (Fin.cases (12) (fun i => Fin.elim0 i))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 11,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 22 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 8 → Fin 11 → Fin 8 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (1) (Fin.cases (5) (Fin.cases (2) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (1) (Fin.cases (5) (Fin.cases (2) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (2) (Fin.cases (5) (Fin.cases (2) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (3) (Fin.cases (6) (Fin.cases (3) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow18NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow19TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow19TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow19TopCertificate.ambient
def topRepresentative : Fin 11 → Source := PrimitiveAffineSixteenFrameRow19TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow19TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow19TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow19TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow19TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow19TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 21 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow19TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 21 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow19TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 21,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow19TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow19TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 21 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 21 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11208016699985375520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445607144943391520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090449941860 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522237677986953610 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (16126957421119349520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238972199523721520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12158009242119647520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358881059120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9996056115368230350 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803850153870935 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6217201539336931995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17076881673873269520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311318949584359390 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924370495843471410 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364741987141493505 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271907016995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310711014741293480 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 21) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 21) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 21) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 21) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow19TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow19TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow19TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow19TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow19TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow19TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 21) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 21) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 21 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 9 then 6
    else if x.index.val = 10 then 7
    else if x.index.val = 19 then 8
    else if x.index.val = 20 then 9
    else if x.index.val = 24 then 10
    else if x.index.val = 39 then 11
    else if x.index.val = 45 then 12
    else if x.index.val = 48 then 13
    else if x.index.val = 69 then 14
    else if x.index.val = 73 then 15
    else if x.index.val = 74 then 16
    else if x.index.val = 84 then 17
    else if x.index.val = 122 then 18
    else if x.index.val = 137 then 19
    else if x.index.val = 159 then 20
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 21,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 21) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 6 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state0Used : Fin 6 → Fin 21 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state1Generators : Fin 6 → Source :=
  (Fin.cases ((⟨137⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state1Used : Fin 6 → Fin 21 :=
  (Fin.cases (19) (Fin.cases (8) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state2Generators : Fin 6 → Source :=
  (Fin.cases ((⟨137⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨73⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state2Used : Fin 6 → Fin 21 :=
  (Fin.cases (19) (Fin.cases (8) (Fin.cases (15) (Fin.cases (3) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state3Generators : Fin 6 → Source :=
  (Fin.cases ((⟨137⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨39⟩ : Source)) (Fin.cases ((⟨73⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state3Used : Fin 6 → Fin 21 :=
  (Fin.cases (19) (Fin.cases (8) (Fin.cases (11) (Fin.cases (15) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state4Generators : Fin 6 → Source :=
  (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨74⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state4Used : Fin 6 → Fin 21 :=
  (Fin.cases (5) (Fin.cases (17) (Fin.cases (16) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state5Generators : Fin 6 → Source :=
  (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨73⟩ : Source)) (Fin.cases ((⟨122⟩ : Source)) (Fin.cases ((⟨74⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state5Used : Fin 6 → Fin 21 :=
  (Fin.cases (3) (Fin.cases (15) (Fin.cases (18) (Fin.cases (16) (Fin.cases (5) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

private def state6Generators : Fin 6 → Source :=
  (Fin.cases ((⟨39⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨73⟩ : Source)) (Fin.cases ((⟨122⟩ : Source)) (Fin.cases ((⟨74⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state6Used : Fin 6 → Fin 21 :=
  (Fin.cases (11) (Fin.cases (3) (Fin.cases (15) (Fin.cases (18) (Fin.cases (16) (Fin.cases (5) (fun i => Fin.elim0 i)))))))

private def state7Generators : Fin 6 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))

private def state7Used : Fin 6 → Fin 21 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))

def stateGenerators : Fin 8 → Fin 6 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (fun i => Fin.elim0 i)))))))))

def stateUsed : Fin 8 → Fin 6 → Fin 21 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (fun i => Fin.elim0 i)))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 8) (k : Fin 6),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 11 → Fin 21 :=
  (Fin.cases (0) (Fin.cases (5) (Fin.cases (6) (Fin.cases (14) (Fin.cases (10) (Fin.cases (7) (Fin.cases (19) (Fin.cases (3) (Fin.cases (12) (Fin.cases (20) (Fin.cases (13) (fun i => Fin.elim0 i))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 11,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 21 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 8 → Fin 11 → Fin 8 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (1) (Fin.cases (2) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (1) (Fin.cases (2) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (2) (Fin.cases (2) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow19NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow20TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow20TopCertificate.group

def topAmbient : Fin 5 → Source := PrimitiveAffineSixteenFrameRow20TopCertificate.ambient
def topRepresentative : Fin 12 → Source := PrimitiveAffineSixteenFrameRow20TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow20TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow20TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow20TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow20TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow20TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 29 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow20TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 29 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow20TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 29,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow20TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow20TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 29 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 29 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920133061863609120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072142180 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522270792435480970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364741986825932850 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441506361647370800 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14906726159964840720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11005185982885343490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306412779288224885 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6217164301970480010 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279672508705276195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310711014741293480 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8526625511064805635 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655952174555905 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946949744215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157985963896463055 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378229401287188175 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059598923214903110 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271086191120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160526210165 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17076935468086010640 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924316701378097680 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459149666686673200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364704749206840065 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839267903840530960 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 29) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 29) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 29) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 29) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow20TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow20TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow20TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow20TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow20TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow20TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 29) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 29) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 29 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 6 then 6
    else if x.index.val = 10 then 7
    else if x.index.val = 11 then 8
    else if x.index.val = 14 then 9
    else if x.index.val = 22 then 10
    else if x.index.val = 35 then 11
    else if x.index.val = 101 then 12
    else if x.index.val = 113 then 13
    else if x.index.val = 115 then 14
    else if x.index.val = 116 then 15
    else if x.index.val = 149 then 16
    else if x.index.val = 150 then 17
    else if x.index.val = 151 then 18
    else if x.index.val = 242 then 19
    else if x.index.val = 269 then 20
    else if x.index.val = 295 then 21
    else if x.index.val = 316 then 22
    else if x.index.val = 326 then 23
    else if x.index.val = 341 then 24
    else if x.index.val = 356 then 25
    else if x.index.val = 360 then 26
    else if x.index.val = 368 then 27
    else if x.index.val = 378 then 28
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 29,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 29) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 7 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state0Used : Fin 7 → Fin 29 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state1Generators : Fin 7 → Source :=
  (Fin.cases ((⟨151⟩ : Source)) (Fin.cases ((⟨356⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state1Used : Fin 7 → Fin 29 :=
  (Fin.cases (18) (Fin.cases (25) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state2Generators : Fin 7 → Source :=
  (Fin.cases ((⟨151⟩ : Source)) (Fin.cases ((⟨356⟩ : Source)) (Fin.cases ((⟨150⟩ : Source)) (Fin.cases ((⟨316⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state2Used : Fin 7 → Fin 29 :=
  (Fin.cases (18) (Fin.cases (25) (Fin.cases (17) (Fin.cases (22) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state3Generators : Fin 7 → Source :=
  (Fin.cases ((⟨151⟩ : Source)) (Fin.cases ((⟨356⟩ : Source)) (Fin.cases ((⟨242⟩ : Source)) (Fin.cases ((⟨22⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state3Used : Fin 7 → Fin 29 :=
  (Fin.cases (18) (Fin.cases (25) (Fin.cases (19) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state4Generators : Fin 7 → Source :=
  (Fin.cases ((⟨341⟩ : Source)) (Fin.cases ((⟨295⟩ : Source)) (Fin.cases ((⟨368⟩ : Source)) (Fin.cases ((⟨356⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state4Used : Fin 7 → Fin 29 :=
  (Fin.cases (24) (Fin.cases (21) (Fin.cases (27) (Fin.cases (25) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state5Generators : Fin 7 → Source :=
  (Fin.cases ((⟨22⟩ : Source)) (Fin.cases ((⟨242⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨341⟩ : Source)) (Fin.cases ((⟨378⟩ : Source)) (Fin.cases ((⟨101⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state5Used : Fin 7 → Fin 29 :=
  (Fin.cases (10) (Fin.cases (19) (Fin.cases (15) (Fin.cases (24) (Fin.cases (28) (Fin.cases (12) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state6Generators : Fin 7 → Source :=
  (Fin.cases ((⟨11⟩ : Source)) (Fin.cases ((⟨22⟩ : Source)) (Fin.cases ((⟨242⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨341⟩ : Source)) (Fin.cases ((⟨378⟩ : Source)) (Fin.cases ((⟨101⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state6Used : Fin 7 → Fin 29 :=
  (Fin.cases (8) (Fin.cases (10) (Fin.cases (19) (Fin.cases (15) (Fin.cases (24) (Fin.cases (28) (Fin.cases (12) (fun i => Fin.elim0 i))))))))

private def state7Generators : Fin 7 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state7Used : Fin 7 → Fin 29 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

def stateGenerators : Fin 8 → Fin 7 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (fun i => Fin.elim0 i)))))))))

def stateUsed : Fin 8 → Fin 7 → Fin 29 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (fun i => Fin.elim0 i)))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 8) (k : Fin 7),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 12 → Fin 29 :=
  (Fin.cases (0) (Fin.cases (28) (Fin.cases (23) (Fin.cases (7) (Fin.cases (26) (Fin.cases (18) (Fin.cases (14) (Fin.cases (3) (Fin.cases (20) (Fin.cases (16) (Fin.cases (13) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 12,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 5 → Fin 29 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (fun i => Fin.elim0 i))))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 5,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 8 → Fin 12 → Fin 8 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (1) (Fin.cases (7) (Fin.cases (2) (Fin.cases (5) (Fin.cases (3) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (1) (Fin.cases (7) (Fin.cases (2) (Fin.cases (5) (Fin.cases (3) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (2) (Fin.cases (7) (Fin.cases (2) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (3) (Fin.cases (7) (Fin.cases (5) (Fin.cases (5) (Fin.cases (3) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (4) (Fin.cases (7) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (5) (Fin.cases (7) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i)))))))))))))) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow20NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow21TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow21TopCertificate.group

def topAmbient : Fin 5 → Source := PrimitiveAffineSixteenFrameRow21TopCertificate.ambient
def topRepresentative : Fin 16 → Source := PrimitiveAffineSixteenFrameRow21TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow21TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow21TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow21TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow21TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow21TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 31 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow21TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 31 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow21TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 31,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow21TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow21TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 31 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 31 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445592649428767520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072142180 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522270792435480970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364721306305761330 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297112935027778320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238972199744905520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14906726159964840720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310748252107745465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090165835590 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920133061863609120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441539476097868035 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059580304531670615 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920099947160482050 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157985963896463055 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229785231470647110 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8387352800659540635 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7297954248655957965 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459128985913860400 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17076881673873269520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655951606362640 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (16126957421119349520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258792579600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445625764131909890 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5068783572490920240 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 31) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 31) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 31) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 31) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow21TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow21TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow21TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow21TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow21TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow21TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 31) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 31) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 31 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 10 then 6
    else if x.index.val = 11 then 7
    else if x.index.val = 25 then 8
    else if x.index.val = 26 then 9
    else if x.index.val = 42 then 10
    else if x.index.val = 56 then 11
    else if x.index.val = 87 then 12
    else if x.index.val = 93 then 13
    else if x.index.val = 116 then 14
    else if x.index.val = 149 then 15
    else if x.index.val = 191 then 16
    else if x.index.val = 201 then 17
    else if x.index.val = 203 then 18
    else if x.index.val = 225 then 19
    else if x.index.val = 227 then 20
    else if x.index.val = 239 then 21
    else if x.index.val = 256 then 22
    else if x.index.val = 337 then 23
    else if x.index.val = 344 then 24
    else if x.index.val = 351 then 25
    else if x.index.val = 355 then 26
    else if x.index.val = 360 then 27
    else if x.index.val = 371 then 28
    else if x.index.val = 377 then 29
    else if x.index.val = 380 then 30
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 31,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 31) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 7 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state0Used : Fin 7 → Fin 31 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state1Generators : Fin 7 → Source :=
  (Fin.cases ((⟨201⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state1Used : Fin 7 → Fin 31 :=
  (Fin.cases (17) (Fin.cases (29) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state2Generators : Fin 7 → Source :=
  (Fin.cases ((⟨201⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨42⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state2Used : Fin 7 → Fin 31 :=
  (Fin.cases (17) (Fin.cases (29) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state3Generators : Fin 7 → Source :=
  (Fin.cases ((⟨201⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨351⟩ : Source)) (Fin.cases ((⟨42⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state3Used : Fin 7 → Fin 31 :=
  (Fin.cases (17) (Fin.cases (29) (Fin.cases (25) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state4Generators : Fin 7 → Source :=
  (Fin.cases ((⟨87⟩ : Source)) (Fin.cases ((⟨203⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨227⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state4Used : Fin 7 → Fin 31 :=
  (Fin.cases (12) (Fin.cases (18) (Fin.cases (29) (Fin.cases (20) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state5Generators : Fin 7 → Source :=
  (Fin.cases ((⟨87⟩ : Source)) (Fin.cases ((⟨203⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨227⟩ : Source)) (Fin.cases ((⟨42⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state5Used : Fin 7 → Fin 31 :=
  (Fin.cases (12) (Fin.cases (18) (Fin.cases (29) (Fin.cases (20) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state6Generators : Fin 7 → Source :=
  (Fin.cases ((⟨87⟩ : Source)) (Fin.cases ((⟨203⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨227⟩ : Source)) (Fin.cases ((⟨351⟩ : Source)) (Fin.cases ((⟨42⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state6Used : Fin 7 → Fin 31 :=
  (Fin.cases (12) (Fin.cases (18) (Fin.cases (29) (Fin.cases (20) (Fin.cases (25) (Fin.cases (10) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state7Generators : Fin 7 → Source :=
  (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨371⟩ : Source)) (Fin.cases ((⟨256⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state7Used : Fin 7 → Fin 31 :=
  (Fin.cases (13) (Fin.cases (28) (Fin.cases (22) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state8Generators : Fin 7 → Source :=
  (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨371⟩ : Source)) (Fin.cases ((⟨256⟩ : Source)) (Fin.cases ((⟨191⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state8Used : Fin 7 → Fin 31 :=
  (Fin.cases (13) (Fin.cases (28) (Fin.cases (22) (Fin.cases (16) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state9Generators : Fin 7 → Source :=
  (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨371⟩ : Source)) (Fin.cases ((⟨256⟩ : Source)) (Fin.cases ((⟨191⟩ : Source)) (Fin.cases ((⟨344⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state9Used : Fin 7 → Fin 31 :=
  (Fin.cases (13) (Fin.cases (28) (Fin.cases (22) (Fin.cases (16) (Fin.cases (24) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state10Generators : Fin 7 → Source :=
  (Fin.cases ((⟨93⟩ : Source)) (Fin.cases ((⟨371⟩ : Source)) (Fin.cases ((⟨256⟩ : Source)) (Fin.cases ((⟨191⟩ : Source)) (Fin.cases ((⟨351⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state10Used : Fin 7 → Fin 31 :=
  (Fin.cases (13) (Fin.cases (28) (Fin.cases (22) (Fin.cases (16) (Fin.cases (25) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state11Generators : Fin 7 → Source :=
  (Fin.cases ((⟨42⟩ : Source)) (Fin.cases ((⟨26⟩ : Source)) (Fin.cases ((⟨11⟩ : Source)) (Fin.cases ((⟨87⟩ : Source)) (Fin.cases ((⟨203⟩ : Source)) (Fin.cases ((⟨377⟩ : Source)) (Fin.cases ((⟨227⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state11Used : Fin 7 → Fin 31 :=
  (Fin.cases (10) (Fin.cases (9) (Fin.cases (7) (Fin.cases (12) (Fin.cases (18) (Fin.cases (29) (Fin.cases (20) (fun i => Fin.elim0 i))))))))

private def state12Generators : Fin 7 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state12Used : Fin 7 → Fin 31 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

def stateGenerators : Fin 13 → Fin 7 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (fun i => Fin.elim0 i))))))))))))))

def stateUsed : Fin 13 → Fin 7 → Fin 31 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (fun i => Fin.elim0 i))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 13) (k : Fin 7),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 16 → Fin 31 :=
  (Fin.cases (0) (Fin.cases (27) (Fin.cases (10) (Fin.cases (26) (Fin.cases (6) (Fin.cases (23) (Fin.cases (7) (Fin.cases (8) (Fin.cases (30) (Fin.cases (17) (Fin.cases (14) (Fin.cases (3) (Fin.cases (19) (Fin.cases (15) (Fin.cases (11) (Fin.cases (21) (fun i => Fin.elim0 i)))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 16,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 5 → Fin 31 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (fun i => Fin.elim0 i))))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 5,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 13 → Fin 16 → Fin 13 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (3) (Fin.cases (2) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (1) (Fin.cases (11) (Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (3) (Fin.cases (2) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (1) (Fin.cases (11) (Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (3) (Fin.cases (2) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (2) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (12) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (3) (Fin.cases (12) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (4) (Fin.cases (11) (Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (12) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (10) (Fin.cases (8) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (7) (Fin.cases (11) (Fin.cases (7) (Fin.cases (10) (Fin.cases (8) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (11) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (11) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (9) (Fin.cases (12) (Fin.cases (12) (Fin.cases (9) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (12) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (fun i => Fin.elim0 i))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow21NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow22TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow22TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow22TopCertificate.ambient
def topRepresentative : Fin 16 → Source := PrimitiveAffineSixteenFrameRow22TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow22TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow22TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow22TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow22TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow22TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 27 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow22TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 27 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow22TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 27,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow22TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow22TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 27 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 27 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445592649428767520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770993654068580 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6081866316104186250 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297112935027778320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6288940358659875120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238972199744905520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14906726159964840720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8387373609776097465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17148711520433122185 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7310694586491374235 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946949744215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441539476097868035 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238955642140692995 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8526625510496604720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360521110229098515 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459128985913860400 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (16126957421119349520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311269535231638765 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258792579600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306394160889091910 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5068783572490920240 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655951606362640 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 27) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 27) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 27) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 27) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow22TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow22TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow22TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow22TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow22TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow22TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 27) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 27) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 27 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 8 then 5
    else if x.index.val = 9 then 6
    else if x.index.val = 17 then 7
    else if x.index.val = 18 then 8
    else if x.index.val = 19 then 9
    else if x.index.val = 29 then 10
    else if x.index.val = 38 then 11
    else if x.index.val = 67 then 12
    else if x.index.val = 75 then 13
    else if x.index.val = 98 then 14
    else if x.index.val = 109 then 15
    else if x.index.val = 141 then 16
    else if x.index.val = 143 then 17
    else if x.index.val = 172 then 18
    else if x.index.val = 181 then 19
    else if x.index.val = 219 then 20
    else if x.index.val = 247 then 21
    else if x.index.val = 306 then 22
    else if x.index.val = 344 then 23
    else if x.index.val = 349 then 24
    else if x.index.val = 364 then 25
    else if x.index.val = 375 then 26
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 27,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 27) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 7 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state0Used : Fin 7 → Fin 27 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state1Generators : Fin 7 → Source :=
  (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state1Used : Fin 7 → Fin 27 :=
  (Fin.cases (7) (Fin.cases (13) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state2Generators : Fin 7 → Source :=
  (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state2Used : Fin 7 → Fin 27 :=
  (Fin.cases (7) (Fin.cases (13) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state3Generators : Fin 7 → Source :=
  (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨375⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state3Used : Fin 7 → Fin 27 :=
  (Fin.cases (7) (Fin.cases (13) (Fin.cases (26) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state4Generators : Fin 7 → Source :=
  (Fin.cases ((⟨109⟩ : Source)) (Fin.cases ((⟨306⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state4Used : Fin 7 → Fin 27 :=
  (Fin.cases (15) (Fin.cases (22) (Fin.cases (13) (Fin.cases (7) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state5Generators : Fin 7 → Source :=
  (Fin.cases ((⟨109⟩ : Source)) (Fin.cases ((⟨306⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state5Used : Fin 7 → Fin 27 :=
  (Fin.cases (15) (Fin.cases (22) (Fin.cases (13) (Fin.cases (7) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state6Generators : Fin 7 → Source :=
  (Fin.cases ((⟨109⟩ : Source)) (Fin.cases ((⟨306⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨17⟩ : Source)) (Fin.cases ((⟨375⟩ : Source)) (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state6Used : Fin 7 → Fin 27 :=
  (Fin.cases (15) (Fin.cases (22) (Fin.cases (13) (Fin.cases (7) (Fin.cases (26) (Fin.cases (10) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state7Generators : Fin 7 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨143⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state7Used : Fin 7 → Fin 27 :=
  (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state8Generators : Fin 7 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨143⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state8Used : Fin 7 → Fin 27 :=
  (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (19) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state9Generators : Fin 7 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨143⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨172⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state9Used : Fin 7 → Fin 27 :=
  (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (19) (Fin.cases (18) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state10Generators : Fin 7 → Source :=
  (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨143⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨375⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state10Used : Fin 7 → Fin 27 :=
  (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (19) (Fin.cases (26) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

private def state11Generators : Fin 7 → Source :=
  (Fin.cases ((⟨29⟩ : Source)) (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨9⟩ : Source)) (Fin.cases ((⟨109⟩ : Source)) (Fin.cases ((⟨306⟩ : Source)) (Fin.cases ((⟨75⟩ : Source)) (Fin.cases ((⟨17⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state11Used : Fin 7 → Fin 27 :=
  (Fin.cases (10) (Fin.cases (9) (Fin.cases (6) (Fin.cases (15) (Fin.cases (22) (Fin.cases (13) (Fin.cases (7) (fun i => Fin.elim0 i))))))))

private def state12Generators : Fin 7 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))

private def state12Used : Fin 7 → Fin 27 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))

def stateGenerators : Fin 13 → Fin 7 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (fun i => Fin.elim0 i))))))))))))))

def stateUsed : Fin 13 → Fin 7 → Fin 27 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (fun i => Fin.elim0 i))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 13) (k : Fin 7),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 16 → Fin 27 :=
  (Fin.cases (0) (Fin.cases (23) (Fin.cases (10) (Fin.cases (21) (Fin.cases (5) (Fin.cases (20) (Fin.cases (6) (Fin.cases (8) (Fin.cases (25) (Fin.cases (7) (Fin.cases (16) (Fin.cases (3) (Fin.cases (24) (Fin.cases (15) (Fin.cases (14) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 16,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 27 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 13 → Fin 16 → Fin 13 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (3) (Fin.cases (2) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (1) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (4) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (3) (Fin.cases (2) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (1) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (4) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (3) (Fin.cases (2) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (2) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (12) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (3) (Fin.cases (12) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (6) (Fin.cases (5) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (4) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (4) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (6) (Fin.cases (5) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (12) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (10) (Fin.cases (8) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (7) (Fin.cases (8) (Fin.cases (10) (Fin.cases (7) (Fin.cases (11) (Fin.cases (8) (Fin.cases (10) (Fin.cases (7) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (9) (Fin.cases (11) (Fin.cases (10) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (11) (Fin.cases (8) (Fin.cases (10) (Fin.cases (8) (Fin.cases (9) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (9) (Fin.cases (12) (Fin.cases (12) (Fin.cases (9) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (12) (Fin.cases (9) (Fin.cases (9) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (12) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (12) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (Fin.cases (12) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))) (fun i => Fin.elim0 i))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow22NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow23TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow23TopCertificate.group

def topAmbient : Fin 5 → Source := PrimitiveAffineSixteenFrameRow23TopCertificate.ambient
def topRepresentative : Fin 24 → Source := PrimitiveAffineSixteenFrameRow23TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow23TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow23TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow23TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow23TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow23TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 39 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow23TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 39 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow23TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 39,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow23TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow23TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 39 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 39 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360506614714471200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072142180 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522270792435480970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364758543672213795 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086237463236055600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459149666686673200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (221467886037076890 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531512973625064685 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531512973372415695 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353939312751120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924316701378097680 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12157994746889122080 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1162851566971959450 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12157976127921795360 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059598923214903110 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12149325449388162510 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311269535231638765 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1162851567477238155 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9987837171680482050 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (158018819894927055 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090165835590 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364704749206840065 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13369519473428848620 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11207998081523323650 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655952174555905 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271086191120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333259045212210 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258224378625 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849648592710 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378196545036090605 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378203266160341280 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2526630943583615130 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2526630944088893835 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378196545288724175 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 39) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 39) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 39) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 39) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow23TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow23TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow23TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow23TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow23TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow23TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 39) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 39) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 39 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 6 then 6
    else if x.index.val = 11 then 7
    else if x.index.val = 13 then 8
    else if x.index.val = 16 then 9
    else if x.index.val = 58 then 10
    else if x.index.val = 67 then 11
    else if x.index.val = 76 then 12
    else if x.index.val = 104 then 13
    else if x.index.val = 115 then 14
    else if x.index.val = 228 then 15
    else if x.index.val = 265 then 16
    else if x.index.val = 266 then 17
    else if x.index.val = 314 then 18
    else if x.index.val = 318 then 19
    else if x.index.val = 332 then 20
    else if x.index.val = 346 then 21
    else if x.index.val = 359 then 22
    else if x.index.val = 364 then 23
    else if x.index.val = 379 then 24
    else if x.index.val = 391 then 25
    else if x.index.val = 431 then 26
    else if x.index.val = 487 then 27
    else if x.index.val = 506 then 28
    else if x.index.val = 552 then 29
    else if x.index.val = 625 then 30
    else if x.index.val = 630 then 31
    else if x.index.val = 637 then 32
    else if x.index.val = 641 then 33
    else if x.index.val = 645 then 34
    else if x.index.val = 705 then 35
    else if x.index.val = 706 then 36
    else if x.index.val = 749 then 37
    else if x.index.val = 763 then 38
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 39,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 39) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 8 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state0Used : Fin 8 → Fin 39 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state1Generators : Fin 8 → Source :=
  (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state1Used : Fin 8 → Fin 39 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state2Generators : Fin 8 → Source :=
  (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨641⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state2Used : Fin 8 → Fin 39 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (33) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state3Generators : Fin 8 → Source :=
  (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨16⟩ : Source)) (Fin.cases ((⟨364⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state3Used : Fin 8 → Fin 39 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (9) (Fin.cases (23) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state4Generators : Fin 8 → Source :=
  (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨314⟩ : Source)) (Fin.cases ((⟨637⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state4Used : Fin 8 → Fin 39 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (18) (Fin.cases (32) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state5Generators : Fin 8 → Source :=
  (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨641⟩ : Source)) (Fin.cases ((⟨16⟩ : Source)) (Fin.cases ((⟨364⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state5Used : Fin 8 → Fin 39 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (33) (Fin.cases (9) (Fin.cases (23) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state6Generators : Fin 8 → Source :=
  (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨641⟩ : Source)) (Fin.cases ((⟨314⟩ : Source)) (Fin.cases ((⟨637⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state6Used : Fin 8 → Fin 39 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (33) (Fin.cases (18) (Fin.cases (32) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state7Generators : Fin 8 → Source :=
  (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨391⟩ : Source)) (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state7Used : Fin 8 → Fin 39 :=
  (Fin.cases (12) (Fin.cases (29) (Fin.cases (25) (Fin.cases (22) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state8Generators : Fin 8 → Source :=
  (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨391⟩ : Source)) (Fin.cases ((⟨359⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state8Used : Fin 8 → Fin 39 :=
  (Fin.cases (12) (Fin.cases (29) (Fin.cases (25) (Fin.cases (22) (Fin.cases (11) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state9Generators : Fin 8 → Source :=
  (Fin.cases ((⟨265⟩ : Source)) (Fin.cases ((⟨645⟩ : Source)) (Fin.cases ((⟨625⟩ : Source)) (Fin.cases ((⟨506⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state9Used : Fin 8 → Fin 39 :=
  (Fin.cases (16) (Fin.cases (34) (Fin.cases (30) (Fin.cases (28) (Fin.cases (12) (Fin.cases (29) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state10Generators : Fin 8 → Source :=
  (Fin.cases ((⟨265⟩ : Source)) (Fin.cases ((⟨645⟩ : Source)) (Fin.cases ((⟨625⟩ : Source)) (Fin.cases ((⟨506⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state10Used : Fin 8 → Fin 39 :=
  (Fin.cases (16) (Fin.cases (34) (Fin.cases (30) (Fin.cases (28) (Fin.cases (12) (Fin.cases (29) (Fin.cases (11) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state11Generators : Fin 8 → Source :=
  (Fin.cases ((⟨266⟩ : Source)) (Fin.cases ((⟨265⟩ : Source)) (Fin.cases ((⟨645⟩ : Source)) (Fin.cases ((⟨625⟩ : Source)) (Fin.cases ((⟨506⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state11Used : Fin 8 → Fin 39 :=
  (Fin.cases (17) (Fin.cases (16) (Fin.cases (34) (Fin.cases (30) (Fin.cases (28) (Fin.cases (12) (Fin.cases (29) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state12Generators : Fin 8 → Source :=
  (Fin.cases ((⟨266⟩ : Source)) (Fin.cases ((⟨265⟩ : Source)) (Fin.cases ((⟨645⟩ : Source)) (Fin.cases ((⟨625⟩ : Source)) (Fin.cases ((⟨506⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨104⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state12Used : Fin 8 → Fin 39 :=
  (Fin.cases (17) (Fin.cases (16) (Fin.cases (34) (Fin.cases (30) (Fin.cases (28) (Fin.cases (12) (Fin.cases (29) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))

private def state13Generators : Fin 8 → Source :=
  (Fin.cases ((⟨266⟩ : Source)) (Fin.cases ((⟨265⟩ : Source)) (Fin.cases ((⟨645⟩ : Source)) (Fin.cases ((⟨625⟩ : Source)) (Fin.cases ((⟨506⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (Fin.cases ((⟨67⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state13Used : Fin 8 → Fin 39 :=
  (Fin.cases (17) (Fin.cases (16) (Fin.cases (34) (Fin.cases (30) (Fin.cases (28) (Fin.cases (12) (Fin.cases (29) (Fin.cases (11) (fun i => Fin.elim0 i)))))))))

private def state14Generators : Fin 8 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨266⟩ : Source)) (Fin.cases ((⟨265⟩ : Source)) (Fin.cases ((⟨645⟩ : Source)) (Fin.cases ((⟨625⟩ : Source)) (Fin.cases ((⟨506⟩ : Source)) (Fin.cases ((⟨76⟩ : Source)) (Fin.cases ((⟨552⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state14Used : Fin 8 → Fin 39 :=
  (Fin.cases (1) (Fin.cases (17) (Fin.cases (16) (Fin.cases (34) (Fin.cases (30) (Fin.cases (28) (Fin.cases (12) (Fin.cases (29) (fun i => Fin.elim0 i)))))))))

private def state15Generators : Fin 8 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state15Used : Fin 8 → Fin 39 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

def stateGenerators : Fin 16 → Fin 8 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (Fin.cases (state13Generators) (Fin.cases (state14Generators) (Fin.cases (state15Generators) (fun i => Fin.elim0 i)))))))))))))))))

def stateUsed : Fin 16 → Fin 8 → Fin 39 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (Fin.cases (state13Used) (Fin.cases (state14Used) (Fin.cases (state15Used) (fun i => Fin.elim0 i)))))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 16) (k : Fin 8),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 24 → Fin 39 :=
  (Fin.cases (0) (Fin.cases (29) (Fin.cases (24) (Fin.cases (34) (Fin.cases (9) (Fin.cases (18) (Fin.cases (17) (Fin.cases (1) (Fin.cases (15) (Fin.cases (20) (Fin.cases (36) (Fin.cases (14) (Fin.cases (11) (Fin.cases (33) (Fin.cases (31) (Fin.cases (38) (Fin.cases (10) (Fin.cases (21) (Fin.cases (26) (Fin.cases (13) (Fin.cases (35) (Fin.cases (27) (Fin.cases (37) (Fin.cases (19) (fun i => Fin.elim0 i)))))))))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 24,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 5 → Fin 39 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (fun i => Fin.elim0 i))))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 5,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 16 → Fin 24 → Fin 16 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (7) (Fin.cases (1) (Fin.cases (9) (Fin.cases (3) (Fin.cases (4) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (8) (Fin.cases (2) (Fin.cases (8) (Fin.cases (5) (Fin.cases (10) (Fin.cases (6) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (7) (Fin.cases (1) (Fin.cases (9) (Fin.cases (3) (Fin.cases (4) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (8) (Fin.cases (2) (Fin.cases (8) (Fin.cases (5) (Fin.cases (10) (Fin.cases (6) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (8) (Fin.cases (2) (Fin.cases (10) (Fin.cases (5) (Fin.cases (6) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (2) (Fin.cases (8) (Fin.cases (5) (Fin.cases (10) (Fin.cases (6) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (9) (Fin.cases (3) (Fin.cases (9) (Fin.cases (3) (Fin.cases (9) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (10) (Fin.cases (5) (Fin.cases (10) (Fin.cases (5) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (9) (Fin.cases (4) (Fin.cases (9) (Fin.cases (9) (Fin.cases (4) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (10) (Fin.cases (6) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (6) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (10) (Fin.cases (5) (Fin.cases (10) (Fin.cases (5) (Fin.cases (10) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (10) (Fin.cases (5) (Fin.cases (10) (Fin.cases (5) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (10) (Fin.cases (6) (Fin.cases (10) (Fin.cases (10) (Fin.cases (6) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (10) (Fin.cases (6) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (6) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (8) (Fin.cases (8) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (9) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (fun i => Fin.elim0 i)))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow23NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow24TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow24TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow24TopCertificate.ambient
def topRepresentative : Fin 19 → Source := PrimitiveAffineSixteenFrameRow24TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow24TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow24TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow24TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow24TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow24TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 33 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow24TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 33 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow24TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 33,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow24TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow24TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 33 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 33 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360506614714471200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803850153882980 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445629006517221770 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086237463236055600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459149666686673200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (221467885786401690 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353939312751120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279672509020844560 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9987822675944681760 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924316701378097680 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839267903840530960 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (86242895756827320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333259045212210 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311318948830375420 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13369552329928670670 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11208016700490650370 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531463560026320380 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2526614257635662520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1162884681420479160 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3603256043808529080 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (158002520746683900 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9996041877551644110 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655952174555905 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160242115940 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714239902465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271086191120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12158027860581683970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223572992050 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 33) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 33) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 33) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 33) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow24TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow24TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow24TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow24TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow24TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow24TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 33) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 33) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 33 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 9 then 6
    else if x.index.val = 11 then 7
    else if x.index.val = 14 then 8
    else if x.index.val = 19 then 9
    else if x.index.val = 32 then 10
    else if x.index.val = 71 then 11
    else if x.index.val = 108 then 12
    else if x.index.val = 141 then 13
    else if x.index.val = 185 then 14
    else if x.index.val = 245 then 15
    else if x.index.val = 270 then 16
    else if x.index.val = 285 then 17
    else if x.index.val = 297 then 18
    else if x.index.val = 334 then 19
    else if x.index.val = 336 then 20
    else if x.index.val = 375 then 21
    else if x.index.val = 379 then 22
    else if x.index.val = 396 then 23
    else if x.index.val = 412 then 24
    else if x.index.val = 419 then 25
    else if x.index.val = 495 then 26
    else if x.index.val = 539 then 27
    else if x.index.val = 555 then 28
    else if x.index.val = 635 then 29
    else if x.index.val = 661 then 30
    else if x.index.val = 741 then 31
    else if x.index.val = 746 then 32
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 33,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 33) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 8 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state0Used : Fin 8 → Fin 33 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state1Generators : Fin 8 → Source :=
  (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨412⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state1Used : Fin 8 → Fin 33 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state2Generators : Fin 8 → Source :=
  (Fin.cases ((⟨379⟩ : Source)) (Fin.cases ((⟨412⟩ : Source)) (Fin.cases ((⟨555⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state2Used : Fin 8 → Fin 33 :=
  (Fin.cases (22) (Fin.cases (24) (Fin.cases (28) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state3Generators : Fin 8 → Source :=
  (Fin.cases ((⟨185⟩ : Source)) (Fin.cases ((⟨495⟩ : Source)) (Fin.cases ((⟨71⟩ : Source)) (Fin.cases ((⟨108⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state3Used : Fin 8 → Fin 33 :=
  (Fin.cases (14) (Fin.cases (26) (Fin.cases (11) (Fin.cases (12) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state4Generators : Fin 8 → Source :=
  (Fin.cases ((⟨19⟩ : Source)) (Fin.cases ((⟨661⟩ : Source)) (Fin.cases ((⟨555⟩ : Source)) (Fin.cases ((⟨412⟩ : Source)) (Fin.cases ((⟨746⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state4Used : Fin 8 → Fin 33 :=
  (Fin.cases (9) (Fin.cases (30) (Fin.cases (28) (Fin.cases (24) (Fin.cases (32) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state5Generators : Fin 8 → Source :=
  (Fin.cases ((⟨539⟩ : Source)) (Fin.cases ((⟨396⟩ : Source)) (Fin.cases ((⟨14⟩ : Source)) (Fin.cases ((⟨185⟩ : Source)) (Fin.cases ((⟨495⟩ : Source)) (Fin.cases ((⟨71⟩ : Source)) (Fin.cases ((⟨108⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state5Used : Fin 8 → Fin 33 :=
  (Fin.cases (27) (Fin.cases (23) (Fin.cases (8) (Fin.cases (14) (Fin.cases (26) (Fin.cases (11) (Fin.cases (12) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state6Generators : Fin 8 → Source :=
  (Fin.cases ((⟨270⟩ : Source)) (Fin.cases ((⟨539⟩ : Source)) (Fin.cases ((⟨396⟩ : Source)) (Fin.cases ((⟨14⟩ : Source)) (Fin.cases ((⟨185⟩ : Source)) (Fin.cases ((⟨495⟩ : Source)) (Fin.cases ((⟨71⟩ : Source)) (Fin.cases ((⟨108⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state6Used : Fin 8 → Fin 33 :=
  (Fin.cases (16) (Fin.cases (27) (Fin.cases (23) (Fin.cases (8) (Fin.cases (14) (Fin.cases (26) (Fin.cases (11) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))

private def state7Generators : Fin 8 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state7Used : Fin 8 → Fin 33 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

def stateGenerators : Fin 8 → Fin 8 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (fun i => Fin.elim0 i)))))))))

def stateUsed : Fin 8 → Fin 8 → Fin 33 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (fun i => Fin.elim0 i)))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 8) (k : Fin 8),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 19 → Fin 33 :=
  (Fin.cases (0) (Fin.cases (12) (Fin.cases (24) (Fin.cases (8) (Fin.cases (28) (Fin.cases (29) (Fin.cases (23) (Fin.cases (18) (Fin.cases (15) (Fin.cases (16) (Fin.cases (25) (Fin.cases (1) (Fin.cases (10) (Fin.cases (17) (Fin.cases (31) (Fin.cases (13) (Fin.cases (19) (Fin.cases (21) (Fin.cases (20) (fun i => Fin.elim0 i))))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 19,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 33 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 8 → Fin 19 → Fin 8 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (3) (Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (3) (Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (3) (Fin.cases (3) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow24NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow25TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow25TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow25TopCertificate.ambient
def topRepresentative : Fin 24 → Source := PrimitiveAffineSixteenFrameRow25TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow25TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow25TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow25TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow25TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow25TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 44 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow25TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 44 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow25TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 44,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow25TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow25TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 44 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 44 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12158027861086974240 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360521110229095200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613161031497060 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445595892319369610 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353939312751120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5001151428016476720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2391673070423411610 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378212843935624700 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378188770929815840 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136222090449941860 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11000921913080764260 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (82079143502370420 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12364635061046040420 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714239902465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849364501860 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (158035377246498300 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459149666465489200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271086191120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2522483877531702900 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531463559524969980 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924316701378097680 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839267903840530960 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12364653680514717540 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924370495843471410 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1310717608079977935 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1310750465081142735 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306412778782946660 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364721306558411280 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (225647872509996495 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11000940532549441380 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531496416526134780 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (225615015508831695 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (158002521248034300 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279672509020844560 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378179987937160700 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3463984623318920655 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3464017479317384655 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333259045212210 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839284461192094465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258224378625 : Fin (16 ^ 16))) (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 44) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 44) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 44) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 44) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow25TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow25TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow25TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow25TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow25TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow25TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 44) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 44) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 44 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 6 then 6
    else if x.index.val = 12 then 7
    else if x.index.val = 17 then 8
    else if x.index.val = 18 then 9
    else if x.index.val = 19 then 10
    else if x.index.val = 21 then 11
    else if x.index.val = 34 then 12
    else if x.index.val = 37 then 13
    else if x.index.val = 38 then 14
    else if x.index.val = 76 then 15
    else if x.index.val = 96 then 16
    else if x.index.val = 114 then 17
    else if x.index.val = 116 then 18
    else if x.index.val = 129 then 19
    else if x.index.val = 181 then 20
    else if x.index.val = 182 then 21
    else if x.index.val = 245 then 22
    else if x.index.val = 260 then 23
    else if x.index.val = 285 then 24
    else if x.index.val = 289 then 25
    else if x.index.val = 297 then 26
    else if x.index.val = 317 then 27
    else if x.index.val = 355 then 28
    else if x.index.val = 389 then 29
    else if x.index.val = 395 then 30
    else if x.index.val = 435 then 31
    else if x.index.val = 453 then 32
    else if x.index.val = 459 then 33
    else if x.index.val = 507 then 34
    else if x.index.val = 517 then 35
    else if x.index.val = 537 then 36
    else if x.index.val = 541 then 37
    else if x.index.val = 576 then 38
    else if x.index.val = 578 then 39
    else if x.index.val = 625 then 40
    else if x.index.val = 713 then 41
    else if x.index.val = 725 then 42
    else if x.index.val = 764 then 43
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 44,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 44) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 8 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state0Used : Fin 8 → Fin 44 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state1Generators : Fin 8 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state1Used : Fin 8 → Fin 44 :=
  (Fin.cases (9) (Fin.cases (29) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state2Generators : Fin 8 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨576⟩ : Source)) (Fin.cases ((⟨21⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state2Used : Fin 8 → Fin 44 :=
  (Fin.cases (9) (Fin.cases (29) (Fin.cases (38) (Fin.cases (11) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state3Generators : Fin 8 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨114⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state3Used : Fin 8 → Fin 44 :=
  (Fin.cases (9) (Fin.cases (29) (Fin.cases (18) (Fin.cases (17) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state4Generators : Fin 8 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨260⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state4Used : Fin 8 → Fin 44 :=
  (Fin.cases (9) (Fin.cases (29) (Fin.cases (20) (Fin.cases (23) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state5Generators : Fin 8 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨114⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨260⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state5Used : Fin 8 → Fin 44 :=
  (Fin.cases (9) (Fin.cases (29) (Fin.cases (18) (Fin.cases (17) (Fin.cases (20) (Fin.cases (23) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state6Generators : Fin 8 → Source :=
  (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨182⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨181⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state6Used : Fin 8 → Fin 44 :=
  (Fin.cases (9) (Fin.cases (29) (Fin.cases (21) (Fin.cases (18) (Fin.cases (20) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state7Generators : Fin 8 → Source :=
  (Fin.cases ((⟨297⟩ : Source)) (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state7Used : Fin 8 → Fin 44 :=
  (Fin.cases (26) (Fin.cases (9) (Fin.cases (29) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state8Generators : Fin 8 → Source :=
  (Fin.cases ((⟨297⟩ : Source)) (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨576⟩ : Source)) (Fin.cases ((⟨395⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state8Used : Fin 8 → Fin 44 :=
  (Fin.cases (26) (Fin.cases (9) (Fin.cases (29) (Fin.cases (38) (Fin.cases (30) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state9Generators : Fin 8 → Source :=
  (Fin.cases ((⟨297⟩ : Source)) (Fin.cases ((⟨18⟩ : Source)) (Fin.cases ((⟨389⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨114⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state9Used : Fin 8 → Fin 44 :=
  (Fin.cases (26) (Fin.cases (9) (Fin.cases (29) (Fin.cases (18) (Fin.cases (17) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state10Generators : Fin 8 → Source :=
  (Fin.cases ((⟨541⟩ : Source)) (Fin.cases ((⟨435⟩ : Source)) (Fin.cases ((⟨260⟩ : Source)) (Fin.cases ((⟨764⟩ : Source)) (Fin.cases ((⟨713⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state10Used : Fin 8 → Fin 44 :=
  (Fin.cases (37) (Fin.cases (31) (Fin.cases (23) (Fin.cases (43) (Fin.cases (41) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state11Generators : Fin 8 → Source :=
  (Fin.cases ((⟨114⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨297⟩ : Source)) (Fin.cases ((⟨725⟩ : Source)) (Fin.cases ((⟨435⟩ : Source)) (Fin.cases ((⟨541⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state11Used : Fin 8 → Fin 44 :=
  (Fin.cases (17) (Fin.cases (18) (Fin.cases (26) (Fin.cases (42) (Fin.cases (31) (Fin.cases (37) (Fin.cases (5) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state12Generators : Fin 8 → Source :=
  (Fin.cases ((⟨182⟩ : Source)) (Fin.cases ((⟨114⟩ : Source)) (Fin.cases ((⟨116⟩ : Source)) (Fin.cases ((⟨297⟩ : Source)) (Fin.cases ((⟨725⟩ : Source)) (Fin.cases ((⟨435⟩ : Source)) (Fin.cases ((⟨541⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state12Used : Fin 8 → Fin 44 :=
  (Fin.cases (21) (Fin.cases (17) (Fin.cases (18) (Fin.cases (26) (Fin.cases (42) (Fin.cases (31) (Fin.cases (37) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))

private def state13Generators : Fin 8 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state13Used : Fin 8 → Fin 44 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

def stateGenerators : Fin 14 → Fin 8 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (Fin.cases (state13Generators) (fun i => Fin.elim0 i)))))))))))))))

def stateUsed : Fin 14 → Fin 8 → Fin 44 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (Fin.cases (state13Used) (fun i => Fin.elim0 i)))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 14) (k : Fin 8),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 24 → Fin 44 :=
  (Fin.cases (0) (Fin.cases (5) (Fin.cases (24) (Fin.cases (13) (Fin.cases (29) (Fin.cases (16) (Fin.cases (18) (Fin.cases (22) (Fin.cases (38) (Fin.cases (36) (Fin.cases (34) (Fin.cases (8) (Fin.cases (21) (Fin.cases (14) (Fin.cases (27) (Fin.cases (40) (Fin.cases (32) (Fin.cases (28) (Fin.cases (39) (Fin.cases (35) (Fin.cases (25) (Fin.cases (33) (Fin.cases (15) (Fin.cases (12) (fun i => Fin.elim0 i)))))))))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 24,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 44 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 14 → Fin 24 → Fin 14 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (10) (Fin.cases (4) (Fin.cases (7) (Fin.cases (1) (Fin.cases (10) (Fin.cases (3) (Fin.cases (11) (Fin.cases (2) (Fin.cases (8) (Fin.cases (5) (Fin.cases (9) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (10) (Fin.cases (4) (Fin.cases (7) (Fin.cases (1) (Fin.cases (10) (Fin.cases (3) (Fin.cases (11) (Fin.cases (2) (Fin.cases (8) (Fin.cases (5) (Fin.cases (9) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (11) (Fin.cases (5) (Fin.cases (8) (Fin.cases (2) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (2) (Fin.cases (8) (Fin.cases (5) (Fin.cases (11) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (11) (Fin.cases (5) (Fin.cases (9) (Fin.cases (3) (Fin.cases (11) (Fin.cases (3) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (9) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (10) (Fin.cases (4) (Fin.cases (10) (Fin.cases (4) (Fin.cases (10) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (5) (Fin.cases (11) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (12) (Fin.cases (6) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (10) (Fin.cases (10) (Fin.cases (7) (Fin.cases (7) (Fin.cases (10) (Fin.cases (9) (Fin.cases (11) (Fin.cases (8) (Fin.cases (8) (Fin.cases (11) (Fin.cases (9) (Fin.cases (12) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (11) (Fin.cases (11) (Fin.cases (8) (Fin.cases (8) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (8) (Fin.cases (8) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (11) (Fin.cases (11) (Fin.cases (9) (Fin.cases (9) (Fin.cases (11) (Fin.cases (9) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (9) (Fin.cases (12) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (12) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (Fin.cases ((Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (fun i => Fin.elim0 i)))))))))))))))))))))))))) (fun i => Fin.elim0 i)))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow25NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow26TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow26TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow26TopCertificate.ambient
def topRepresentative : Fin 19 → Source := PrimitiveAffineSixteenFrameRow26TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow26TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow26TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow26TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow26TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow26TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 37 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow26TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 37 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow26TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 37,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow26TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow26TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 37 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 37 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12158027861086974240 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12360521110229095200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946949756260 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522237678237628810 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353939312751120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (5001151428016476720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2391673070674086810 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378188770929815840 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655952174555905 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459149666465489200 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839267903840530960 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12364653679729264245 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655951353712690 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271086191120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12364635061831485045 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072130135 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (225647872261291230 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364721306558411280 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279672509020844560 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2378915144696921310 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839284461192094465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3464017479566097630 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531480116872601295 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11000940531763988085 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378196544787373775 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1310717608328690910 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3607553227304691015 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364741987141493505 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714239902465 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924370495843471410 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11000921913866208885 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311302391984086735 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1167181865171248455 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 37) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 37) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 37) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 37) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow26TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow26TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow26TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow26TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow26TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow26TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 37) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 37) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 37 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 6 then 6
    else if x.index.val = 12 then 7
    else if x.index.val = 20 then 8
    else if x.index.val = 38 then 9
    else if x.index.val = 113 then 10
    else if x.index.val = 148 then 11
    else if x.index.val = 185 then 12
    else if x.index.val = 191 then 13
    else if x.index.val = 217 then 14
    else if x.index.val = 234 then 15
    else if x.index.val = 274 then 16
    else if x.index.val = 288 then 17
    else if x.index.val = 294 then 18
    else if x.index.val = 314 then 19
    else if x.index.val = 324 then 20
    else if x.index.val = 416 then 21
    else if x.index.val = 421 then 22
    else if x.index.val = 502 then 23
    else if x.index.val = 511 then 24
    else if x.index.val = 567 then 25
    else if x.index.val = 601 then 26
    else if x.index.val = 609 then 27
    else if x.index.val = 651 then 28
    else if x.index.val = 688 then 29
    else if x.index.val = 698 then 30
    else if x.index.val = 716 then 31
    else if x.index.val = 717 then 32
    else if x.index.val = 724 then 33
    else if x.index.val = 760 then 34
    else if x.index.val = 762 then 35
    else if x.index.val = 765 then 36
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 37,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 37) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 8 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state0Used : Fin 8 → Fin 37 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state1Generators : Fin 8 → Source :=
  (Fin.cases ((⟨765⟩ : Source)) (Fin.cases ((⟨760⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state1Used : Fin 8 → Fin 37 :=
  (Fin.cases (36) (Fin.cases (34) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state2Generators : Fin 8 → Source :=
  (Fin.cases ((⟨765⟩ : Source)) (Fin.cases ((⟨760⟩ : Source)) (Fin.cases ((⟨234⟩ : Source)) (Fin.cases ((⟨113⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state2Used : Fin 8 → Fin 37 :=
  (Fin.cases (36) (Fin.cases (34) (Fin.cases (15) (Fin.cases (10) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state3Generators : Fin 8 → Source :=
  (Fin.cases ((⟨38⟩ : Source)) (Fin.cases ((⟨716⟩ : Source)) (Fin.cases ((⟨688⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state3Used : Fin 8 → Fin 37 :=
  (Fin.cases (9) (Fin.cases (31) (Fin.cases (29) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state4Generators : Fin 8 → Source :=
  (Fin.cases ((⟨324⟩ : Source)) (Fin.cases ((⟨185⟩ : Source)) (Fin.cases ((⟨38⟩ : Source)) (Fin.cases ((⟨113⟩ : Source)) (Fin.cases ((⟨217⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state4Used : Fin 8 → Fin 37 :=
  (Fin.cases (20) (Fin.cases (12) (Fin.cases (9) (Fin.cases (10) (Fin.cases (14) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state5Generators : Fin 8 → Source :=
  (Fin.cases ((⟨288⟩ : Source)) (Fin.cases ((⟨601⟩ : Source)) (Fin.cases ((⟨716⟩ : Source)) (Fin.cases ((⟨421⟩ : Source)) (Fin.cases ((⟨314⟩ : Source)) (Fin.cases ((⟨324⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state5Used : Fin 8 → Fin 37 :=
  (Fin.cases (17) (Fin.cases (26) (Fin.cases (31) (Fin.cases (22) (Fin.cases (19) (Fin.cases (20) (Fin.cases (5) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

private def state6Generators : Fin 8 → Source :=
  (Fin.cases ((⟨762⟩ : Source)) (Fin.cases ((⟨288⟩ : Source)) (Fin.cases ((⟨601⟩ : Source)) (Fin.cases ((⟨716⟩ : Source)) (Fin.cases ((⟨421⟩ : Source)) (Fin.cases ((⟨314⟩ : Source)) (Fin.cases ((⟨324⟩ : Source)) (Fin.cases ((⟨5⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state6Used : Fin 8 → Fin 37 :=
  (Fin.cases (35) (Fin.cases (17) (Fin.cases (26) (Fin.cases (31) (Fin.cases (22) (Fin.cases (19) (Fin.cases (20) (Fin.cases (5) (fun i => Fin.elim0 i)))))))))

private def state7Generators : Fin 8 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i)))))))))

private def state7Used : Fin 8 → Fin 37 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i)))))))))

def stateGenerators : Fin 8 → Fin 8 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (fun i => Fin.elim0 i)))))))))

def stateUsed : Fin 8 → Fin 8 → Fin 37 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (fun i => Fin.elim0 i)))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 8) (k : Fin 8),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 19 → Fin 37 :=
  (Fin.cases (0) (Fin.cases (5) (Fin.cases (12) (Fin.cases (9) (Fin.cases (36) (Fin.cases (30) (Fin.cases (26) (Fin.cases (33) (Fin.cases (24) (Fin.cases (35) (Fin.cases (28) (Fin.cases (21) (Fin.cases (18) (Fin.cases (27) (Fin.cases (23) (Fin.cases (32) (Fin.cases (16) (Fin.cases (25) (Fin.cases (13) (fun i => Fin.elim0 i))))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 19,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 37 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 8 → Fin 19 → Fin 8 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (4) (Fin.cases (2) (Fin.cases (3) (Fin.cases (1) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (4) (Fin.cases (2) (Fin.cases (3) (Fin.cases (1) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (2) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (4) (Fin.cases (4) (Fin.cases (3) (Fin.cases (3) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (4) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (5) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (6) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (Fin.cases (7) (fun i => Fin.elim0 i))))))))))))))))))))) (fun i => Fin.elim0 i)))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow26NormalCore

end

end

section

/-! Executable normal-state core.  Generated from a selected certificate; Lean rechecks all words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalCore

abbrev Source := PrimitiveAffineSixteenFrameRow27TopCertificate.Source
local instance sourceGroup : Group Source := PrimitiveAffineSixteenFrameRow27TopCertificate.group

def topAmbient : Fin 4 → Source := PrimitiveAffineSixteenFrameRow27TopCertificate.ambient
def topRepresentative : Fin 33 → Source := PrimitiveAffineSixteenFrameRow27TopCertificate.representative
theorem topAmbient_full : Subgroup.closure (Set.range topAmbient) = ⊤ :=
  PrimitiveAffineSixteenFrameRow27TopCertificate.ambient_full
noncomputable def topConjugacy :
    FiniteConjugacyCentralizerCardinalCover topRepresentative :=
  PrimitiveAffineSixteenFrameRow27TopCertificate.conjugacy

def originalPermutationHom : Source →* Equiv.Perm (Fin 16) :=
  (Subgroup.subtype (Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow27TopCertificate.generators))).comp
    PrimitiveAffineSixteenFrameRow27TopCertificate.originalEquiv.toMonoidHom

theorem originalPermutationHom_injective :
    Function.Injective originalPermutationHom := by
  intro x y h
  apply PrimitiveAffineSixteenFrameRow27TopCertificate.originalEquiv.injective
  apply Subtype.ext
  exact h

def usedSource : Fin 61 → Source :=
  fun k ↦ ⟨PrimitiveAffineSixteenFrameRow27TopCertificate.normalUsedIndex k⟩

private def usedForwardCode : Fin 61 → Fin (16 ^ 16) :=
  PrimitiveAffineSixteenFrameRow27TopCertificate.normalUsedCode

private theorem usedForwardCode_matches : ∀ k : Fin 61,
    usedForwardCode k = PrimitiveAffineSixteenFrameRow27TopCertificate.certificate.rows (usedSource k).index := by
  intro k
  exact PrimitiveAffineSixteenFrameRow27TopCertificate.normalUsedCode_matches k

private def usedForwardFunction : Fin 61 → Fin 16 → Fin 16 :=
  fun k ↦ finFunctionFinEquiv.symm (usedForwardCode k)

private def usedInverseFunction : Fin 61 → Fin 16 → Fin 16 :=
  (Fin.cases (finFunctionFinEquiv.symm (18364758544493064720 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221885127668000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13445607145448674080 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306445636072142180 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8522270792435480970 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7441558094781092400 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3603289158257064090 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7238934962662547760 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3468314856592346010 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258792579600 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11208016700206559520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18364721306558411280 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445629005949017000 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (7445629006266546570 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531480116623899885 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12157976127921795360 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (8459166223564415280 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378229401535893470 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (18297129491811148560 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279635271086191120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924316701378097680 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9996023258868415950 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714808103440 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12149306830704922365 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059613160526210165 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1162867995727141560 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13306394160383805015 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311302392485437135 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (11136254946949744215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9987837171964588320 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311269535231638765 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (221500999984261560 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839230665905877520 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1378229401287188175 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333259045212210 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920133061863609120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279655952174555905 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (6086204348217365040 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839247223257441025 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229770992864675415 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (17279618714555453490 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157985963896463055 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938491900195 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (1162867995977820555 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (12229803849648592710 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9987837171680482050 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311302391731441630 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2526647372088125835 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157985963647750110 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353938744550145 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13369500854745623775 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2526647372338797240 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (2311302392232803565 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924353939312751120 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (13378221884843561730 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (10059598922709616215 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (9920118566127808770 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (3531480117125238750 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (157985964149112045 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (15924333258224378625 : Fin (16 ^ 16))) (Fin.cases (finFunctionFinEquiv.symm (14839267903524962595 : Fin (16 ^ 16))) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem usedPermutation_left : ∀ (k : Fin 61) (i : Fin 16),
    usedInverseFunction k (usedForwardFunction k i) = i := by
  decide +kernel

private theorem usedPermutation_right : ∀ (k : Fin 61) (i : Fin 16),
    usedForwardFunction k (usedInverseFunction k i) = i := by
  decide +kernel

def usedPermutation (k : Fin 61) : Equiv.Perm (Fin 16) where
  toFun := usedForwardFunction k
  invFun := usedInverseFunction k
  left_inv := usedPermutation_left k
  right_inv := usedPermutation_right k

theorem usedPermutation_eq_original (k : Fin 61) :
    usedPermutation k = originalPermutationHom (usedSource k) := by
  apply permutationCode_injective 16
  change permutationCode (usedPermutation k) =
    permutationCode
      (((PrimitiveAffineSixteenFrameRow27TopCertificate.originalEquiv (usedSource k) :
        Subgroup.closure (Set.range PrimitiveAffineSixteenFrameRow27TopCertificate.generators))) : Equiv.Perm (Fin 16))
  rw [PrimitiveAffineSixteenFrameRow27TopCertificate.originalEquiv_apply]
  have hcode :
      permutationCode (PrimitiveAffineSixteenFrameRow27TopCertificate.certificate.toCayley.elements (usedSource k).index) =
        PrimitiveAffineSixteenFrameRow27TopCertificate.certificate.rows (usedSource k).index := by
    simpa only [permutationGeneratorEncoding] using!
      PrimitiveAffineSixteenFrameRow27TopCertificate.certificate.encode_elements (usedSource k).index
  rw [hcode]
  change finFunctionFinEquiv (finFunctionFinEquiv.symm (usedForwardCode k)) = _
  rw [Equiv.apply_symm_apply]
  exact usedForwardCode_matches k

def sourceCode : FiniteGroupCode Source (PermutationFunctionPair 16) :=
  (permutationFunctionPairCode 16).pullback originalPermutationHom
    originalPermutationHom_injective

def usedCode (k : Fin 61) : PermutationFunctionPair 16 :=
  permutationFunctionPair (usedPermutation k)

@[simp] theorem sourceCode_encode_used (k : Fin 61) :
    sourceCode.encode (usedSource k) = usedCode k := by
  change permutationFunctionPair (originalPermutationHom (usedSource k)) =
    permutationFunctionPair (usedPermutation k)
  rw [usedPermutation_eq_original]

def usedIndexOfSource (x : Source) : Fin 61 :=
  if x.index.val = 0 then 0
    else if x.index.val = 1 then 1
    else if x.index.val = 2 then 2
    else if x.index.val = 3 then 3
    else if x.index.val = 4 then 4
    else if x.index.val = 5 then 5
    else if x.index.val = 7 then 6
    else if x.index.val = 9 then 7
    else if x.index.val = 11 then 8
    else if x.index.val = 24 then 9
    else if x.index.val = 39 then 10
    else if x.index.val = 48 then 11
    else if x.index.val = 64 then 12
    else if x.index.val = 84 then 13
    else if x.index.val = 117 then 14
    else if x.index.val = 121 then 15
    else if x.index.val = 129 then 16
    else if x.index.val = 144 then 17
    else if x.index.val = 191 then 18
    else if x.index.val = 228 then 19
    else if x.index.val = 250 then 20
    else if x.index.val = 414 then 21
    else if x.index.val = 433 then 22
    else if x.index.val = 487 then 23
    else if x.index.val = 502 then 24
    else if x.index.val = 510 then 25
    else if x.index.val = 518 then 26
    else if x.index.val = 538 then 27
    else if x.index.val = 547 then 28
    else if x.index.val = 583 then 29
    else if x.index.val = 618 then 30
    else if x.index.val = 621 then 31
    else if x.index.val = 629 then 32
    else if x.index.val = 664 then 33
    else if x.index.val = 693 then 34
    else if x.index.val = 771 then 35
    else if x.index.val = 781 then 36
    else if x.index.val = 795 then 37
    else if x.index.val = 816 then 38
    else if x.index.val = 817 then 39
    else if x.index.val = 825 then 40
    else if x.index.val = 827 then 41
    else if x.index.val = 840 then 42
    else if x.index.val = 863 then 43
    else if x.index.val = 867 then 44
    else if x.index.val = 993 then 45
    else if x.index.val = 1000 then 46
    else if x.index.val = 1011 then 47
    else if x.index.val = 1074 then 48
    else if x.index.val = 1075 then 49
    else if x.index.val = 1085 then 50
    else if x.index.val = 1110 then 51
    else if x.index.val = 1141 then 52
    else if x.index.val = 1218 then 53
    else if x.index.val = 1252 then 54
    else if x.index.val = 1291 then 55
    else if x.index.val = 1332 then 56
    else if x.index.val = 1338 then 57
    else if x.index.val = 1494 then 58
    else if x.index.val = 1534 then 59
    else if x.index.val = 1535 then 60
    else 0

@[simp] theorem usedIndexOfSource_used : ∀ k : Fin 61,
    usedIndexOfSource (usedSource k) = k := by
  decide +kernel

def usedEncode (x : Source) : PermutationFunctionPair 16 :=
  usedCode (usedIndexOfSource x)

@[simp] theorem usedEncode_used (k : Fin 61) :
    usedEncode (usedSource k) = sourceCode.encode (usedSource k) := by
  rw [usedEncode, usedIndexOfSource_used, sourceCode_encode_used]

private def state0Generators : Fin 9 → Source :=
  (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state0Used : Fin 9 → Fin 61 :=
  (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state1Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state1Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state2Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨629⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state2Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (32) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state3Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨24⟩ : Source)) (Fin.cases ((⟨629⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state3Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (9) (Fin.cases (32) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state4Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨664⟩ : Source)) (Fin.cases ((⟨547⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state4Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (33) (Fin.cases (28) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state5Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨827⟩ : Source)) (Fin.cases ((⟨817⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state5Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (41) (Fin.cases (39) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state6Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨629⟩ : Source)) (Fin.cases ((⟨664⟩ : Source)) (Fin.cases ((⟨547⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state6Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (32) (Fin.cases (33) (Fin.cases (28) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state7Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨629⟩ : Source)) (Fin.cases ((⟨827⟩ : Source)) (Fin.cases ((⟨817⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state7Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (32) (Fin.cases (41) (Fin.cases (39) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state8Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨84⟩ : Source)) (Fin.cases ((⟨1291⟩ : Source)) (Fin.cases ((⟨618⟩ : Source)) (Fin.cases ((⟨867⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state8Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (13) (Fin.cases (55) (Fin.cases (30) (Fin.cases (44) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state9Generators : Fin 9 → Source :=
  (Fin.cases ((⟨840⟩ : Source)) (Fin.cases ((⟨825⟩ : Source)) (Fin.cases ((⟨1141⟩ : Source)) (Fin.cases ((⟨64⟩ : Source)) (Fin.cases ((⟨502⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state9Used : Fin 9 → Fin 61 :=
  (Fin.cases (42) (Fin.cases (40) (Fin.cases (52) (Fin.cases (12) (Fin.cases (24) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state10Generators : Fin 9 → Source :=
  (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨816⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state10Used : Fin 9 → Fin 61 :=
  (Fin.cases (19) (Fin.cases (20) (Fin.cases (38) (Fin.cases (34) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state11Generators : Fin 9 → Source :=
  (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨816⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state11Used : Fin 9 → Fin 61 :=
  (Fin.cases (19) (Fin.cases (20) (Fin.cases (38) (Fin.cases (34) (Fin.cases (11) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state12Generators : Fin 9 → Source :=
  (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨816⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨433⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state12Used : Fin 9 → Fin 61 :=
  (Fin.cases (19) (Fin.cases (20) (Fin.cases (38) (Fin.cases (34) (Fin.cases (22) (Fin.cases (11) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state13Generators : Fin 9 → Source :=
  (Fin.cases ((⟨518⟩ : Source)) (Fin.cases ((⟨538⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨781⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state13Used : Fin 9 → Fin 61 :=
  (Fin.cases (26) (Fin.cases (27) (Fin.cases (34) (Fin.cases (36) (Fin.cases (20) (Fin.cases (19) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state14Generators : Fin 9 → Source :=
  (Fin.cases ((⟨518⟩ : Source)) (Fin.cases ((⟨538⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨781⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state14Used : Fin 9 → Fin 61 :=
  (Fin.cases (26) (Fin.cases (27) (Fin.cases (34) (Fin.cases (36) (Fin.cases (20) (Fin.cases (19) (Fin.cases (11) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state15Generators : Fin 9 → Source :=
  (Fin.cases ((⟨518⟩ : Source)) (Fin.cases ((⟨538⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨781⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨433⟩ : Source)) (Fin.cases ((⟨48⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state15Used : Fin 9 → Fin 61 :=
  (Fin.cases (26) (Fin.cases (27) (Fin.cases (34) (Fin.cases (36) (Fin.cases (20) (Fin.cases (19) (Fin.cases (22) (Fin.cases (11) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state16Generators : Fin 9 → Source :=
  (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨771⟩ : Source)) (Fin.cases ((⟨1332⟩ : Source)) (Fin.cases ((⟨547⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state16Used : Fin 9 → Fin 61 :=
  (Fin.cases (20) (Fin.cases (19) (Fin.cases (35) (Fin.cases (56) (Fin.cases (28) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state17Generators : Fin 9 → Source :=
  (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨771⟩ : Source)) (Fin.cases ((⟨1332⟩ : Source)) (Fin.cases ((⟨547⟩ : Source)) (Fin.cases ((⟨1535⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state17Used : Fin 9 → Fin 61 :=
  (Fin.cases (20) (Fin.cases (19) (Fin.cases (35) (Fin.cases (56) (Fin.cases (28) (Fin.cases (60) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state18Generators : Fin 9 → Source :=
  (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨771⟩ : Source)) (Fin.cases ((⟨1332⟩ : Source)) (Fin.cases ((⟨547⟩ : Source)) (Fin.cases ((⟨1535⟩ : Source)) (Fin.cases ((⟨795⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state18Used : Fin 9 → Fin 61 :=
  (Fin.cases (20) (Fin.cases (19) (Fin.cases (35) (Fin.cases (56) (Fin.cases (28) (Fin.cases (60) (Fin.cases (37) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state19Generators : Fin 9 → Source :=
  (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (Fin.cases ((⟨771⟩ : Source)) (Fin.cases ((⟨1332⟩ : Source)) (Fin.cases ((⟨547⟩ : Source)) (Fin.cases ((⟨1535⟩ : Source)) (Fin.cases ((⟨433⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state19Used : Fin 9 → Fin 61 :=
  (Fin.cases (20) (Fin.cases (19) (Fin.cases (35) (Fin.cases (56) (Fin.cases (28) (Fin.cases (60) (Fin.cases (22) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

private def state20Generators : Fin 9 → Source :=
  (Fin.cases ((⟨1218⟩ : Source)) (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨1085⟩ : Source)) (Fin.cases ((⟨518⟩ : Source)) (Fin.cases ((⟨538⟩ : Source)) (Fin.cases ((⟨693⟩ : Source)) (Fin.cases ((⟨781⟩ : Source)) (Fin.cases ((⟨250⟩ : Source)) (Fin.cases ((⟨228⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state20Used : Fin 9 → Fin 61 :=
  (Fin.cases (53) (Fin.cases (1) (Fin.cases (50) (Fin.cases (26) (Fin.cases (27) (Fin.cases (34) (Fin.cases (36) (Fin.cases (20) (Fin.cases (19) (fun i => Fin.elim0 i))))))))))

private def state21Generators : Fin 9 → Source :=
  (Fin.cases ((⟨1⟩ : Source)) (Fin.cases ((⟨2⟩ : Source)) (Fin.cases ((⟨3⟩ : Source)) (Fin.cases ((⟨4⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (Fin.cases ((⟨0⟩ : Source)) (fun i => Fin.elim0 i))))))))))

private def state21Used : Fin 9 → Fin 61 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (Fin.cases (0) (fun i => Fin.elim0 i))))))))))

def stateGenerators : Fin 22 → Fin 9 → Source :=
  (Fin.cases (state0Generators) (Fin.cases (state1Generators) (Fin.cases (state2Generators) (Fin.cases (state3Generators) (Fin.cases (state4Generators) (Fin.cases (state5Generators) (Fin.cases (state6Generators) (Fin.cases (state7Generators) (Fin.cases (state8Generators) (Fin.cases (state9Generators) (Fin.cases (state10Generators) (Fin.cases (state11Generators) (Fin.cases (state12Generators) (Fin.cases (state13Generators) (Fin.cases (state14Generators) (Fin.cases (state15Generators) (Fin.cases (state16Generators) (Fin.cases (state17Generators) (Fin.cases (state18Generators) (Fin.cases (state19Generators) (Fin.cases (state20Generators) (Fin.cases (state21Generators) (fun i => Fin.elim0 i)))))))))))))))))))))))

def stateUsed : Fin 22 → Fin 9 → Fin 61 :=
  (Fin.cases (state0Used) (Fin.cases (state1Used) (Fin.cases (state2Used) (Fin.cases (state3Used) (Fin.cases (state4Used) (Fin.cases (state5Used) (Fin.cases (state6Used) (Fin.cases (state7Used) (Fin.cases (state8Used) (Fin.cases (state9Used) (Fin.cases (state10Used) (Fin.cases (state11Used) (Fin.cases (state12Used) (Fin.cases (state13Used) (Fin.cases (state14Used) (Fin.cases (state15Used) (Fin.cases (state16Used) (Fin.cases (state17Used) (Fin.cases (state18Used) (Fin.cases (state19Used) (Fin.cases (state20Used) (Fin.cases (state21Used) (fun i => Fin.elim0 i)))))))))))))))))))))))

@[simp] theorem stateGenerators_eq_used : ∀ (s : Fin 22) (k : Fin 9),
    stateGenerators s k = usedSource (stateUsed s k) := by
  decide +kernel

def representativeUsed : Fin 33 → Fin 61 :=
  (Fin.cases (0) (Fin.cases (19) (Fin.cases (38) (Fin.cases (27) (Fin.cases (41) (Fin.cases (33) (Fin.cases (50) (Fin.cases (1) (Fin.cases (15) (Fin.cases (45) (Fin.cases (43) (Fin.cases (47) (Fin.cases (53) (Fin.cases (32) (Fin.cases (59) (Fin.cases (52) (Fin.cases (58) (Fin.cases (14) (Fin.cases (23) (Fin.cases (22) (Fin.cases (9) (Fin.cases (49) (Fin.cases (46) (Fin.cases (48) (Fin.cases (17) (Fin.cases (57) (Fin.cases (21) (Fin.cases (31) (Fin.cases (29) (Fin.cases (10) (Fin.cases (54) (Fin.cases (25) (Fin.cases (51) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))

@[simp] theorem topRepresentative_eq_used : ∀ j : Fin 33,
    topRepresentative j = usedSource (representativeUsed j) := by
  decide +kernel

def ambientUsed : Fin 4 → Fin 61 :=
  (Fin.cases (1) (Fin.cases (2) (Fin.cases (3) (Fin.cases (4) (fun i => Fin.elim0 i)))))

@[simp] theorem topAmbient_eq_used : ∀ j : Fin 4,
    topAmbient j = usedSource (ambientUsed j) := by
  decide +kernel

def child : Fin 22 → Fin 33 → Fin 22 :=
  (Fin.cases ((Fin.cases (0) (Fin.cases (10) (Fin.cases (1) (Fin.cases (13) (Fin.cases (5) (Fin.cases (4) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (11) (Fin.cases (2) (Fin.cases (11) (Fin.cases (7) (Fin.cases (14) (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (3) (Fin.cases (12) (Fin.cases (15) (Fin.cases (8) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (1) (Fin.cases (10) (Fin.cases (1) (Fin.cases (13) (Fin.cases (5) (Fin.cases (4) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (11) (Fin.cases (2) (Fin.cases (11) (Fin.cases (7) (Fin.cases (14) (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (3) (Fin.cases (12) (Fin.cases (15) (Fin.cases (8) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (2) (Fin.cases (11) (Fin.cases (2) (Fin.cases (14) (Fin.cases (7) (Fin.cases (6) (Fin.cases (17) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (11) (Fin.cases (2) (Fin.cases (11) (Fin.cases (7) (Fin.cases (14) (Fin.cases (6) (Fin.cases (17) (Fin.cases (12) (Fin.cases (3) (Fin.cases (12) (Fin.cases (15) (Fin.cases (8) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (3) (Fin.cases (12) (Fin.cases (3) (Fin.cases (15) (Fin.cases (9) (Fin.cases (8) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (12) (Fin.cases (3) (Fin.cases (12) (Fin.cases (9) (Fin.cases (15) (Fin.cases (8) (Fin.cases (19) (Fin.cases (12) (Fin.cases (3) (Fin.cases (12) (Fin.cases (15) (Fin.cases (8) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (4) (Fin.cases (13) (Fin.cases (4) (Fin.cases (13) (Fin.cases (13) (Fin.cases (4) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (14) (Fin.cases (6) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (6) (Fin.cases (17) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (5) (Fin.cases (13) (Fin.cases (5) (Fin.cases (13) (Fin.cases (5) (Fin.cases (13) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (14) (Fin.cases (7) (Fin.cases (14) (Fin.cases (7) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (6) (Fin.cases (14) (Fin.cases (6) (Fin.cases (14) (Fin.cases (14) (Fin.cases (6) (Fin.cases (17) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (14) (Fin.cases (6) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (6) (Fin.cases (17) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (7) (Fin.cases (14) (Fin.cases (7) (Fin.cases (14) (Fin.cases (7) (Fin.cases (14) (Fin.cases (17) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (14) (Fin.cases (7) (Fin.cases (14) (Fin.cases (7) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (8) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (19) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (8) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (9) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (9) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (10) (Fin.cases (10) (Fin.cases (10) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (11) (Fin.cases (11) (Fin.cases (11) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (12) (Fin.cases (12) (Fin.cases (12) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (13) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (14) (Fin.cases (17) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (15) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (16) (Fin.cases (16) (Fin.cases (16) (Fin.cases (16) (Fin.cases (16) (Fin.cases (16) (Fin.cases (16) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (17) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (Fin.cases (18) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (19) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (20) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (Fin.cases ((Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (Fin.cases (21) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))) (fun i => Fin.elim0 i)))))))))))))))))))))))

end SymmetricSubgroupAsymptotics.PrimitiveAffineSixteenFrameRow27NormalCore

end

end
