module

public import SymmetricSubgroupAsymptotics.Binary.PrimeRelativeRadicalFiniteCertificate
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierDerivedOrder16T
section

@[expose] public section

/-! Two literal original-point rows certify the relative radical of the
actual derived subgroup. This retains conjugation by the original group;
the intrinsic Frattini subgroup of the derived group is not substituted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1082

abbrev Original := BinaryCarrierDerivedOrder16T1082.Original
private abbrev g := BinaryActionData16.node1082Generators
private abbrev words := BinaryCarrierDerivedOrder16T1082.basisWords
private abbrev ambient := closureGenerators g
private abbrev basis := derivedWordGenerators g words

private def ambientBasis (j : Fin 4) : Equiv.Perm (Fin 16) := (words j).eval g
private def ambientZ : Equiv.Perm (Fin 16) := ⁅ambientBasis 0, g 4⁆
private def candidate (_ : Fin 1) : Original := ⁅basis 0, ambient 4⁆
private def rowWords (i : Fin 2) : List (Fin 1) := ![[], [0]] i
private def elements (i : Fin 2) : Original := ((rowWords i).map candidate).prod
private def ambientRows (i : Fin 2) : Equiv.Perm (Fin 16) :=
  ((rowWords i).map (fun _ => ambientZ)).prod
private def next (i : Fin 2) (_ : Fin 1) : Fin 2 := ![1,0] i
private def mixed (j : Fin 4) (i : Fin 6) : Fin 2 :=
  ![![0,0,0,0,1,0], ![0,0,0,1,0,0],
    ![0,0,0,0,1,1], ![0,0,0,0,1,0]] j i

private theorem basis_coe (j : Fin 4) :
    (basis j : Equiv.Perm (Fin 16)) = ambientBasis j :=
  closureGenerators_eval_coe g (words j)

private theorem candidate_coe (j : Fin 1) :
    (candidate j : Equiv.Perm (Fin 16)) = ambientZ := by
  change ⁅(basis 0 : Equiv.Perm (Fin 16)), g 4⁆ = _
  rw [basis_coe]
  rfl

private theorem elements_coe (i : Fin 2) :
    (elements i : Equiv.Perm (Fin 16)) = ambientRows i := by
  change Original.subtype (((rowWords i).map candidate).prod) = _
  have hf : Original.subtype ∘ candidate = fun _ => ambientZ := by
    funext j
    exact candidate_coe j
  rw [map_list_prod, List.map_map, hf]
  rfl

private theorem next_pointwise : ∀ (i : Fin 2) (j : Fin 1) (x : Fin 16),
    ambientRows (next i j) x = (ambientRows i * ambientZ) x := by decide +kernel
private theorem conjugate_pointwise : ∀ (i : Fin 6) (x : Fin 16),
    ambientRows 1 x = (g i * ambientZ * (g i)⁻¹) x := by decide +kernel
private theorem power_pointwise : ∀ (j : Fin 4) (x : Fin 16),
    ambientRows 0 x = (ambientBasis j ^ 2) x := by decide +kernel
private theorem mixed_pointwise : ∀ (j : Fin 4) (i : Fin 6) (x : Fin 16),
    ambientRows (mixed j i) x = ⁅ambientBasis j, g i⁆ x := by decide +kernel
private theorem rows_injective_pointwise : ∀ (i j : Fin 2),
    (∀ x : Fin 16, ambientRows i x = ambientRows j x) → i = j := by decide +kernel

private def cayley : FiniteCayleyCertificate candidate 2 where
  elements := elements
  identity := 0
  identity_eq := rfl
  next := next
  next_eq := by
    intro i j
    apply Subtype.ext
    change (elements (next i j) : Equiv.Perm (Fin 16)) =
      (elements i : Equiv.Perm (Fin 16)) * (candidate j : Equiv.Perm (Fin 16))
    rw [elements_coe, elements_coe, candidate_coe]
    exact Equiv.ext (next_pointwise i j)
  words := rowWords
  words_eq _ := rfl

private def certificate : PrimeRelativeRadicalFiniteCertificate 2
    (commutator Original) ambient basis candidate 2 where
  cayley := cayley
  rows_injective := by
    intro i j h
    have he := congrArg Subtype.val h
    change (elements i : Equiv.Perm (Fin 16)) = (elements j : Equiv.Perm (Fin 16)) at he
    rw [elements_coe, elements_coe] at he
    exact rows_injective_pointwise i j (fun x => congrArg (fun f => f x) he)
  candidate_mem := by
    intro j
    exact commutator_mem_primeRelativeRadical 2 (commutator Original)
      ⟨basis 0, (words 0).eval_mem_commutator ambient⟩ (ambient 4)
  conjugateRow := fun _ _ => 1
  conjugate_eq := by
    intro i j
    apply Subtype.ext
    change (elements 1 : Equiv.Perm (Fin 16)) =
      g i * (candidate j : Equiv.Perm (Fin 16)) * (g i)⁻¹
    rw [elements_coe, candidate_coe]
    exact Equiv.ext (conjugate_pointwise i)
  powerRow := fun _ => 0
  power_eq := by
    intro j
    apply Subtype.ext
    change (elements 0 : Equiv.Perm (Fin 16)) = (basis j : Equiv.Perm (Fin 16)) ^ 2
    rw [elements_coe, basis_coe]
    exact Equiv.ext (power_pointwise j)
  mixedRow := mixed
  mixed_eq := by
    intro j i
    apply Subtype.ext
    change (elements (mixed j i) : Equiv.Perm (Fin 16)) =
      ⁅(basis j : Equiv.Perm (Fin 16)), g i⁆
    rw [elements_coe, basis_coe]
    exact Equiv.ext (mixed_pointwise j i)

/-- The exact radical uses the original group's conjugation action. -/
theorem card_relative_radical :
    Nat.card (primeRelativeRadical 2 (commutator Original)) = 2 :=
  certificate.card_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1082.certificate.subgroup_eq_commutator

/-- Exact dimension of the original invariant derived-character space. -/
theorem relative_character_rank :
    Module.finrank (ZMod 2) (primeRelativeCharacters 2 (commutator Original)) = 3 := by
  have h := primeRelativeRadical_card_factorization 2 (commutator Original)
  rw [BinaryCarrierDerivedOrder16T1082.card_commutator, card_relative_radical] at h
  have hp : 2 ^ Module.finrank (ZMod 2)
      (primeRelativeCharacters 2 (commutator Original)) = 2 ^ 3 := by omega
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1082

end
end

end

section

@[expose] public section

/-! Selected original relative-derived radical certificate. Its 2
rows are actual words in generator squares and mixed commutators. The
whole original ambient tuple is retained for every normality test. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1083

abbrev Original := BinaryCarrierDerivedOrder16T1083.Original
abbrev D := commutator Original
abbrev g := BinaryActionData16.node1083Generators
abbrev words := BinaryCarrierDerivedOrder16T1083.basisWords
abbrev ambient := closureGenerators g
abbrev basis := derivedWordGenerators g words

def ambientBasis (j : Fin 4) : Equiv.Perm (Fin 16) := (words j).eval g
def seed : Fin 1 → Fin 4 ⊕ (Fin 4 × Fin 7) :=
  ![.inr (1,5)]
def candidate (j : Fin 1) : Original :=
  primeRelativeFiniteGenerators 2 ambient basis (seed j)
def ambientCandidate (j : Fin 1) : Equiv.Perm (Fin 16) :=
  primeRelativeFiniteGenerators 2 g ambientBasis (seed j)
def rowWords : Fin 2 → List (Fin 1) :=
  ![[],[0]]
def elements (i : Fin 2) : Original := ((rowWords i).map candidate).prod
def ambientRows (i : Fin 2) : Equiv.Perm (Fin 16) :=
  ((rowWords i).map ambientCandidate).prod
def next (i : Fin 2) (j : Fin 1) : Fin 2 :=
  ![![1],![0]] i j
def conjugateRow (i : Fin 7) (j : Fin 1) : Fin 2 :=
  ![![1],![1],![1],![1],![1],![1],![1]] i j
def powerRow : Fin 4 → Fin 2 := ![0,0,0,0]
def mixedRow (j : Fin 4) (i : Fin 7) : Fin 2 :=
  ![![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,1,0,0,0,1],![0,0,0,0,0,0,1]] j i

theorem basis_coe (j : Fin 4) :
    (basis j : Equiv.Perm (Fin 16)) = ambientBasis j :=
  closureGenerators_eval_coe g (words j)

private theorem candidate_coe (j : Fin 1) :
    (candidate j : Equiv.Perm (Fin 16)) = ambientCandidate j := by
  cases hs : seed j with
  | inl k =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inl, ambientCandidate]
    change (basis k : Equiv.Perm (Fin 16)) ^ 2 = ambientBasis k ^ 2
    rw [basis_coe]
  | inr ki =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inr, ambientCandidate]
    change ⁅(basis ki.1 : Equiv.Perm (Fin 16)), g ki.2⁆ = ⁅ambientBasis ki.1, g ki.2⁆
    rw [basis_coe]

theorem elements_coe (i : Fin 2) :
    (elements i : Equiv.Perm (Fin 16)) = ambientRows i := by
  change Original.subtype (((rowWords i).map candidate).prod) = _
  have hf : Original.subtype ∘ candidate = ambientCandidate := funext candidate_coe
  rw [map_list_prod, List.map_map, hf]
  rfl

private theorem next_pointwise : ∀ (i : Fin 2) (j : Fin 1) (x : Fin 16),
    ambientRows (next i j) x = (ambientRows i * ambientCandidate j) x := by decide +kernel
private theorem conjugate_pointwise : ∀ (i : Fin 7) (j : Fin 1) (x : Fin 16),
    ambientRows (conjugateRow i j) x = (g i * ambientCandidate j * (g i)⁻¹) x := by decide +kernel
private theorem power_pointwise : ∀ (j : Fin 4) (x : Fin 16),
    ambientRows (powerRow j) x = (ambientBasis j ^ 2) x := by decide +kernel
private theorem mixed_pointwise : ∀ (j : Fin 4) (i : Fin 7) (x : Fin 16),
    ambientRows (mixedRow j i) x = ⁅ambientBasis j, g i⁆ x := by decide +kernel
private theorem rows_injective_pointwise : ∀ (i j : Fin 2),
    (∀ x : Fin 16, ambientRows i x = ambientRows j x) → i = j := by decide +kernel

def cayley : FiniteCayleyCertificate candidate 2 where
  elements := elements
  identity := 0
  identity_eq := rfl
  next := next
  next_eq := by
    intro i j
    apply Subtype.ext
    change (elements (next i j) : Equiv.Perm (Fin 16)) =
      (elements i : Equiv.Perm (Fin 16)) * (candidate j : Equiv.Perm (Fin 16))
    rw [elements_coe, elements_coe, candidate_coe]
    exact Equiv.ext (next_pointwise i j)
  words := rowWords
  words_eq _ := rfl

def certificate : PrimeRelativeRadicalFiniteCertificate 2 D ambient basis candidate 2 where
  cayley := cayley
  rows_injective := by
    intro i j h
    have he := congrArg Subtype.val h
    change (elements i : Equiv.Perm (Fin 16)) = (elements j : Equiv.Perm (Fin 16)) at he
    rw [elements_coe, elements_coe] at he
    exact rows_injective_pointwise i j (fun x => congrArg (fun f => f x) he)
  candidate_mem j := primeRelativeFiniteGenerators_mem 2 D ambient basis
    BinaryCarrierDerivedOrder16T1083.certificate.subgroup_eq_commutator (seed j)
  conjugateRow := conjugateRow
  conjugate_eq := by
    intro i j
    apply Subtype.ext
    change (elements (conjugateRow i j) : Equiv.Perm (Fin 16)) =
      g i * (candidate j : Equiv.Perm (Fin 16)) * (g i)⁻¹
    rw [elements_coe, candidate_coe]
    exact Equiv.ext (conjugate_pointwise i j)
  powerRow := powerRow
  power_eq := by
    intro j
    apply Subtype.ext
    change (elements (powerRow j) : Equiv.Perm (Fin 16)) = (basis j : Equiv.Perm (Fin 16)) ^ 2
    rw [elements_coe, basis_coe]
    exact Equiv.ext (power_pointwise j)
  mixedRow := mixedRow
  mixed_eq := by
    intro j i
    apply Subtype.ext
    change (elements (mixedRow j i) : Equiv.Perm (Fin 16)) =
      ⁅(basis j : Equiv.Perm (Fin 16)), g i⁆
    rw [elements_coe, basis_coe]
    exact Equiv.ext (mixed_pointwise j i)

theorem elements_mem_radical (i : Fin 2) : elements i ∈ primeRelativeRadical 2 D := by
  rw [← certificate.closure_eq_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1083.certificate.subgroup_eq_commutator]
  exact (cayley.mem_closure_iff _).mpr ⟨i, rfl⟩

theorem card_relative_radical : Nat.card (primeRelativeRadical 2 D) = 2 :=
  certificate.card_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1083.certificate.subgroup_eq_commutator

theorem relative_character_rank : Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 3 := by
  have h := primeRelativeRadical_card_factorization 2 D
  rw [BinaryCarrierDerivedOrder16T1083.card_commutator, card_relative_radical] at h
  have hp : 2 ^ Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 2 ^ 3 := by omega
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1083

end
end

end

section

@[expose] public section

/-! Selected original relative-derived radical certificate. Its 2
rows are actual words in generator squares and mixed commutators. The
whole original ambient tuple is retained for every normality test. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1084

abbrev Original := BinaryCarrierDerivedOrder16T1084.Original
abbrev D := commutator Original
abbrev g := BinaryActionData16.node1084Generators
abbrev words := BinaryCarrierDerivedOrder16T1084.basisWords
abbrev ambient := closureGenerators g
abbrev basis := derivedWordGenerators g words

def ambientBasis (j : Fin 4) : Equiv.Perm (Fin 16) := (words j).eval g
def seed : Fin 1 → Fin 4 ⊕ (Fin 4 × Fin 7) :=
  ![.inl 2]
def candidate (j : Fin 1) : Original :=
  primeRelativeFiniteGenerators 2 ambient basis (seed j)
def ambientCandidate (j : Fin 1) : Equiv.Perm (Fin 16) :=
  primeRelativeFiniteGenerators 2 g ambientBasis (seed j)
def rowWords : Fin 2 → List (Fin 1) :=
  ![[],[0]]
def elements (i : Fin 2) : Original := ((rowWords i).map candidate).prod
def ambientRows (i : Fin 2) : Equiv.Perm (Fin 16) :=
  ((rowWords i).map ambientCandidate).prod
def next (i : Fin 2) (j : Fin 1) : Fin 2 :=
  ![![1],![0]] i j
def conjugateRow (i : Fin 7) (j : Fin 1) : Fin 2 :=
  ![![1],![1],![1],![1],![1],![1],![1]] i j
def powerRow : Fin 4 → Fin 2 := ![0,0,1,0]
def mixedRow (j : Fin 4) (i : Fin 7) : Fin 2 :=
  ![![0,0,0,0,0,0,0],![0,0,0,0,0,1,1],![0,0,1,0,1,1,1],![0,0,0,0,0,0,1]] j i

theorem basis_coe (j : Fin 4) :
    (basis j : Equiv.Perm (Fin 16)) = ambientBasis j :=
  closureGenerators_eval_coe g (words j)

private theorem candidate_coe (j : Fin 1) :
    (candidate j : Equiv.Perm (Fin 16)) = ambientCandidate j := by
  cases hs : seed j with
  | inl k =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inl, ambientCandidate]
    change (basis k : Equiv.Perm (Fin 16)) ^ 2 = ambientBasis k ^ 2
    rw [basis_coe]
  | inr ki =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inr, ambientCandidate]
    change ⁅(basis ki.1 : Equiv.Perm (Fin 16)), g ki.2⁆ = ⁅ambientBasis ki.1, g ki.2⁆
    rw [basis_coe]

theorem elements_coe (i : Fin 2) :
    (elements i : Equiv.Perm (Fin 16)) = ambientRows i := by
  change Original.subtype (((rowWords i).map candidate).prod) = _
  have hf : Original.subtype ∘ candidate = ambientCandidate := funext candidate_coe
  rw [map_list_prod, List.map_map, hf]
  rfl

private theorem next_pointwise : ∀ (i : Fin 2) (j : Fin 1) (x : Fin 16),
    ambientRows (next i j) x = (ambientRows i * ambientCandidate j) x := by decide +kernel
private theorem conjugate_pointwise : ∀ (i : Fin 7) (j : Fin 1) (x : Fin 16),
    ambientRows (conjugateRow i j) x = (g i * ambientCandidate j * (g i)⁻¹) x := by decide +kernel
private theorem power_pointwise : ∀ (j : Fin 4) (x : Fin 16),
    ambientRows (powerRow j) x = (ambientBasis j ^ 2) x := by decide +kernel
private theorem mixed_pointwise : ∀ (j : Fin 4) (i : Fin 7) (x : Fin 16),
    ambientRows (mixedRow j i) x = ⁅ambientBasis j, g i⁆ x := by decide +kernel
private theorem rows_injective_pointwise : ∀ (i j : Fin 2),
    (∀ x : Fin 16, ambientRows i x = ambientRows j x) → i = j := by decide +kernel

def cayley : FiniteCayleyCertificate candidate 2 where
  elements := elements
  identity := 0
  identity_eq := rfl
  next := next
  next_eq := by
    intro i j
    apply Subtype.ext
    change (elements (next i j) : Equiv.Perm (Fin 16)) =
      (elements i : Equiv.Perm (Fin 16)) * (candidate j : Equiv.Perm (Fin 16))
    rw [elements_coe, elements_coe, candidate_coe]
    exact Equiv.ext (next_pointwise i j)
  words := rowWords
  words_eq _ := rfl

def certificate : PrimeRelativeRadicalFiniteCertificate 2 D ambient basis candidate 2 where
  cayley := cayley
  rows_injective := by
    intro i j h
    have he := congrArg Subtype.val h
    change (elements i : Equiv.Perm (Fin 16)) = (elements j : Equiv.Perm (Fin 16)) at he
    rw [elements_coe, elements_coe] at he
    exact rows_injective_pointwise i j (fun x => congrArg (fun f => f x) he)
  candidate_mem j := primeRelativeFiniteGenerators_mem 2 D ambient basis
    BinaryCarrierDerivedOrder16T1084.certificate.subgroup_eq_commutator (seed j)
  conjugateRow := conjugateRow
  conjugate_eq := by
    intro i j
    apply Subtype.ext
    change (elements (conjugateRow i j) : Equiv.Perm (Fin 16)) =
      g i * (candidate j : Equiv.Perm (Fin 16)) * (g i)⁻¹
    rw [elements_coe, candidate_coe]
    exact Equiv.ext (conjugate_pointwise i j)
  powerRow := powerRow
  power_eq := by
    intro j
    apply Subtype.ext
    change (elements (powerRow j) : Equiv.Perm (Fin 16)) = (basis j : Equiv.Perm (Fin 16)) ^ 2
    rw [elements_coe, basis_coe]
    exact Equiv.ext (power_pointwise j)
  mixedRow := mixedRow
  mixed_eq := by
    intro j i
    apply Subtype.ext
    change (elements (mixedRow j i) : Equiv.Perm (Fin 16)) =
      ⁅(basis j : Equiv.Perm (Fin 16)), g i⁆
    rw [elements_coe, basis_coe]
    exact Equiv.ext (mixed_pointwise j i)

theorem elements_mem_radical (i : Fin 2) : elements i ∈ primeRelativeRadical 2 D := by
  rw [← certificate.closure_eq_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1084.certificate.subgroup_eq_commutator]
  exact (cayley.mem_closure_iff _).mpr ⟨i, rfl⟩

theorem card_relative_radical : Nat.card (primeRelativeRadical 2 D) = 2 :=
  certificate.card_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1084.certificate.subgroup_eq_commutator

theorem relative_character_rank : Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 3 := by
  have h := primeRelativeRadical_card_factorization 2 D
  rw [BinaryCarrierDerivedOrder16T1084.card_commutator, card_relative_radical] at h
  have hp : 2 ^ Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 2 ^ 3 := by omega
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1084

end
end

end

section

@[expose] public section

/-! Selected original relative-derived radical certificate. Its 4
rows are actual words in generator squares and mixed commutators. The
whole original ambient tuple is retained for every normality test. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1332

abbrev Original := BinaryCarrierDerivedOrder16T1332.Original
abbrev D := commutator Original
abbrev g := BinaryActionData16.node1332Generators
abbrev words := BinaryCarrierDerivedOrder16T1332.basisWords
abbrev ambient := closureGenerators g
abbrev basis := derivedWordGenerators g words

def ambientBasis (j : Fin 6) : Equiv.Perm (Fin 16) := (words j).eval g
def seed : Fin 2 → Fin 6 ⊕ (Fin 6 × Fin 5) :=
  ![.inl 4,.inr (1,3)]
def candidate (j : Fin 2) : Original :=
  primeRelativeFiniteGenerators 2 ambient basis (seed j)
def ambientCandidate (j : Fin 2) : Equiv.Perm (Fin 16) :=
  primeRelativeFiniteGenerators 2 g ambientBasis (seed j)
def rowWords : Fin 4 → List (Fin 2) :=
  ![[],[0],[1],[0,1]]
def elements (i : Fin 4) : Original := ((rowWords i).map candidate).prod
def ambientRows (i : Fin 4) : Equiv.Perm (Fin 16) :=
  ((rowWords i).map ambientCandidate).prod
def next (i : Fin 4) (j : Fin 2) : Fin 4 :=
  ![![1,2],![0,3],![3,0],![2,1]] i j
def conjugateRow (i : Fin 5) (j : Fin 2) : Fin 4 :=
  ![![1,2],![1,2],![1,2],![1,2],![1,3]] i j
def powerRow : Fin 6 → Fin 4 := ![0,0,0,0,1,1]
def mixedRow (j : Fin 6) (i : Fin 5) : Fin 4 :=
  ![![0,0,0,0,1],![0,0,1,2,3],![0,0,0,0,1],![0,0,2,2,2],![0,2,1,3,1],![3,2,3,0,1]] j i

theorem basis_coe (j : Fin 6) :
    (basis j : Equiv.Perm (Fin 16)) = ambientBasis j :=
  closureGenerators_eval_coe g (words j)

private theorem candidate_coe (j : Fin 2) :
    (candidate j : Equiv.Perm (Fin 16)) = ambientCandidate j := by
  cases hs : seed j with
  | inl k =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inl, ambientCandidate]
    change (basis k : Equiv.Perm (Fin 16)) ^ 2 = ambientBasis k ^ 2
    rw [basis_coe]
  | inr ki =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inr, ambientCandidate]
    change ⁅(basis ki.1 : Equiv.Perm (Fin 16)), g ki.2⁆ = ⁅ambientBasis ki.1, g ki.2⁆
    rw [basis_coe]

theorem elements_coe (i : Fin 4) :
    (elements i : Equiv.Perm (Fin 16)) = ambientRows i := by
  change Original.subtype (((rowWords i).map candidate).prod) = _
  have hf : Original.subtype ∘ candidate = ambientCandidate := funext candidate_coe
  rw [map_list_prod, List.map_map, hf]
  rfl

private theorem next_pointwise : ∀ (i : Fin 4) (j : Fin 2) (x : Fin 16),
    ambientRows (next i j) x = (ambientRows i * ambientCandidate j) x := by decide +kernel
private theorem conjugate_pointwise : ∀ (i : Fin 5) (j : Fin 2) (x : Fin 16),
    ambientRows (conjugateRow i j) x = (g i * ambientCandidate j * (g i)⁻¹) x := by decide +kernel
private theorem power_pointwise : ∀ (j : Fin 6) (x : Fin 16),
    ambientRows (powerRow j) x = (ambientBasis j ^ 2) x := by decide +kernel
private theorem mixed_pointwise : ∀ (j : Fin 6) (i : Fin 5) (x : Fin 16),
    ambientRows (mixedRow j i) x = ⁅ambientBasis j, g i⁆ x := by decide +kernel
private theorem rows_injective_pointwise : ∀ (i j : Fin 4),
    (∀ x : Fin 16, ambientRows i x = ambientRows j x) → i = j := by decide +kernel

def cayley : FiniteCayleyCertificate candidate 4 where
  elements := elements
  identity := 0
  identity_eq := rfl
  next := next
  next_eq := by
    intro i j
    apply Subtype.ext
    change (elements (next i j) : Equiv.Perm (Fin 16)) =
      (elements i : Equiv.Perm (Fin 16)) * (candidate j : Equiv.Perm (Fin 16))
    rw [elements_coe, elements_coe, candidate_coe]
    exact Equiv.ext (next_pointwise i j)
  words := rowWords
  words_eq _ := rfl

def certificate : PrimeRelativeRadicalFiniteCertificate 2 D ambient basis candidate 4 where
  cayley := cayley
  rows_injective := by
    intro i j h
    have he := congrArg Subtype.val h
    change (elements i : Equiv.Perm (Fin 16)) = (elements j : Equiv.Perm (Fin 16)) at he
    rw [elements_coe, elements_coe] at he
    exact rows_injective_pointwise i j (fun x => congrArg (fun f => f x) he)
  candidate_mem j := primeRelativeFiniteGenerators_mem 2 D ambient basis
    BinaryCarrierDerivedOrder16T1332.certificate.subgroup_eq_commutator (seed j)
  conjugateRow := conjugateRow
  conjugate_eq := by
    intro i j
    apply Subtype.ext
    change (elements (conjugateRow i j) : Equiv.Perm (Fin 16)) =
      g i * (candidate j : Equiv.Perm (Fin 16)) * (g i)⁻¹
    rw [elements_coe, candidate_coe]
    exact Equiv.ext (conjugate_pointwise i j)
  powerRow := powerRow
  power_eq := by
    intro j
    apply Subtype.ext
    change (elements (powerRow j) : Equiv.Perm (Fin 16)) = (basis j : Equiv.Perm (Fin 16)) ^ 2
    rw [elements_coe, basis_coe]
    exact Equiv.ext (power_pointwise j)
  mixedRow := mixedRow
  mixed_eq := by
    intro j i
    apply Subtype.ext
    change (elements (mixedRow j i) : Equiv.Perm (Fin 16)) =
      ⁅(basis j : Equiv.Perm (Fin 16)), g i⁆
    rw [elements_coe, basis_coe]
    exact Equiv.ext (mixed_pointwise j i)

theorem elements_mem_radical (i : Fin 4) : elements i ∈ primeRelativeRadical 2 D := by
  rw [← certificate.closure_eq_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1332.certificate.subgroup_eq_commutator]
  exact (cayley.mem_closure_iff _).mpr ⟨i, rfl⟩

theorem card_relative_radical : Nat.card (primeRelativeRadical 2 D) = 4 :=
  certificate.card_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1332.certificate.subgroup_eq_commutator

theorem relative_character_rank : Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 4 := by
  have h := primeRelativeRadical_card_factorization 2 D
  rw [BinaryCarrierDerivedOrder16T1332.card_commutator, card_relative_radical] at h
  have hp : 2 ^ Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 2 ^ 4 := by omega
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1332

end
end

end

section

@[expose] public section

/-! Selected original relative-derived radical certificate. Its 8
rows are actual words in generator squares and mixed commutators. The
whole original ambient tuple is retained for every normality test. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1547

abbrev Original := BinaryCarrierDerivedOrder16T1547.Original
abbrev D := commutator Original
abbrev g := BinaryActionData16.node1547Generators
abbrev words := BinaryCarrierDerivedOrder16T1547.basisWords
abbrev ambient := closureGenerators g
abbrev basis := derivedWordGenerators g words

def ambientBasis (j : Fin 5) : Equiv.Perm (Fin 16) := (words j).eval g
def seed : Fin 3 → Fin 5 ⊕ (Fin 5 × Fin 6) :=
  ![.inl 1,.inr (0,0),.inr (0,1)]
def candidate (j : Fin 3) : Original :=
  primeRelativeFiniteGenerators 2 ambient basis (seed j)
def ambientCandidate (j : Fin 3) : Equiv.Perm (Fin 16) :=
  primeRelativeFiniteGenerators 2 g ambientBasis (seed j)
def rowWords : Fin 8 → List (Fin 3) :=
  ![[],[0],[1],[2],[0,1],[0,2],[1,2],[0,1,2]]
def elements (i : Fin 8) : Original := ((rowWords i).map candidate).prod
def ambientRows (i : Fin 8) : Equiv.Perm (Fin 16) :=
  ((rowWords i).map ambientCandidate).prod
def next (i : Fin 8) (j : Fin 3) : Fin 8 :=
  ![![1,2,3],![0,4,5],![4,0,6],![5,6,0],![2,1,7],![3,7,1],![7,3,2],![6,5,4]] i j
def conjugateRow (i : Fin 6) (j : Fin 3) : Fin 8 :=
  ![![1,2,3],![1,2,3],![1,2,3],![1,2,5],![1,4,3],![1,2,3]] i j
def powerRow : Fin 5 → Fin 8 := ![0,1,0,1,0]
def mixedRow (j : Fin 5) (i : Fin 6) : Fin 8 :=
  ![![2,3,0,0,1,4],![5,4,4,0,1,2],![0,0,0,4,3,0],![5,4,4,1,1,2],![2,3,0,0,0,4]] j i

theorem basis_coe (j : Fin 5) :
    (basis j : Equiv.Perm (Fin 16)) = ambientBasis j :=
  closureGenerators_eval_coe g (words j)

private theorem candidate_coe (j : Fin 3) :
    (candidate j : Equiv.Perm (Fin 16)) = ambientCandidate j := by
  cases hs : seed j with
  | inl k =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inl, ambientCandidate]
    change (basis k : Equiv.Perm (Fin 16)) ^ 2 = ambientBasis k ^ 2
    rw [basis_coe]
  | inr ki =>
    change ((primeRelativeFiniteGenerators 2 ambient basis (seed j) : Original) : Equiv.Perm (Fin 16)) = _
    simp only [hs, primeRelativeFiniteGenerators, Sum.elim_inr, ambientCandidate]
    change ⁅(basis ki.1 : Equiv.Perm (Fin 16)), g ki.2⁆ = ⁅ambientBasis ki.1, g ki.2⁆
    rw [basis_coe]

theorem elements_coe (i : Fin 8) :
    (elements i : Equiv.Perm (Fin 16)) = ambientRows i := by
  change Original.subtype (((rowWords i).map candidate).prod) = _
  have hf : Original.subtype ∘ candidate = ambientCandidate := funext candidate_coe
  rw [map_list_prod, List.map_map, hf]
  rfl

private theorem next_pointwise : ∀ (i : Fin 8) (j : Fin 3) (x : Fin 16),
    ambientRows (next i j) x = (ambientRows i * ambientCandidate j) x := by decide +kernel
private theorem conjugate_pointwise : ∀ (i : Fin 6) (j : Fin 3) (x : Fin 16),
    ambientRows (conjugateRow i j) x = (g i * ambientCandidate j * (g i)⁻¹) x := by decide +kernel
private theorem power_pointwise : ∀ (j : Fin 5) (x : Fin 16),
    ambientRows (powerRow j) x = (ambientBasis j ^ 2) x := by decide +kernel
private theorem mixed_pointwise : ∀ (j : Fin 5) (i : Fin 6) (x : Fin 16),
    ambientRows (mixedRow j i) x = ⁅ambientBasis j, g i⁆ x := by decide +kernel
private theorem rows_injective_pointwise : ∀ (i j : Fin 8),
    (∀ x : Fin 16, ambientRows i x = ambientRows j x) → i = j := by decide +kernel

def cayley : FiniteCayleyCertificate candidate 8 where
  elements := elements
  identity := 0
  identity_eq := rfl
  next := next
  next_eq := by
    intro i j
    apply Subtype.ext
    change (elements (next i j) : Equiv.Perm (Fin 16)) =
      (elements i : Equiv.Perm (Fin 16)) * (candidate j : Equiv.Perm (Fin 16))
    rw [elements_coe, elements_coe, candidate_coe]
    exact Equiv.ext (next_pointwise i j)
  words := rowWords
  words_eq _ := rfl

def certificate : PrimeRelativeRadicalFiniteCertificate 2 D ambient basis candidate 8 where
  cayley := cayley
  rows_injective := by
    intro i j h
    have he := congrArg Subtype.val h
    change (elements i : Equiv.Perm (Fin 16)) = (elements j : Equiv.Perm (Fin 16)) at he
    rw [elements_coe, elements_coe] at he
    exact rows_injective_pointwise i j (fun x => congrArg (fun f => f x) he)
  candidate_mem j := primeRelativeFiniteGenerators_mem 2 D ambient basis
    BinaryCarrierDerivedOrder16T1547.certificate.subgroup_eq_commutator (seed j)
  conjugateRow := conjugateRow
  conjugate_eq := by
    intro i j
    apply Subtype.ext
    change (elements (conjugateRow i j) : Equiv.Perm (Fin 16)) =
      g i * (candidate j : Equiv.Perm (Fin 16)) * (g i)⁻¹
    rw [elements_coe, candidate_coe]
    exact Equiv.ext (conjugate_pointwise i j)
  powerRow := powerRow
  power_eq := by
    intro j
    apply Subtype.ext
    change (elements (powerRow j) : Equiv.Perm (Fin 16)) = (basis j : Equiv.Perm (Fin 16)) ^ 2
    rw [elements_coe, basis_coe]
    exact Equiv.ext (power_pointwise j)
  mixedRow := mixedRow
  mixed_eq := by
    intro j i
    apply Subtype.ext
    change (elements (mixedRow j i) : Equiv.Perm (Fin 16)) =
      ⁅(basis j : Equiv.Perm (Fin 16)), g i⁆
    rw [elements_coe, basis_coe]
    exact Equiv.ext (mixed_pointwise j i)

theorem elements_mem_radical (i : Fin 8) : elements i ∈ primeRelativeRadical 2 D := by
  rw [← certificate.closure_eq_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1547.certificate.subgroup_eq_commutator]
  exact (cayley.mem_closure_iff _).mpr ⟨i, rfl⟩

theorem card_relative_radical : Nat.card (primeRelativeRadical 2 D) = 8 :=
  certificate.card_radical (closureGenerators_full g)
    BinaryCarrierDerivedOrder16T1547.certificate.subgroup_eq_commutator

theorem relative_character_rank : Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 3 := by
  have h := primeRelativeRadical_card_factorization 2 D
  rw [BinaryCarrierDerivedOrder16T1547.card_commutator, card_relative_radical] at h
  have hp : 2 ^ Module.finrank (ZMod 2) (primeRelativeCharacters 2 D) = 2 ^ 3 := by omega
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedRadical16T1547

end
end

end
