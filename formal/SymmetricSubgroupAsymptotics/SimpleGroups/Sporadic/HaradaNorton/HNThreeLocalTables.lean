import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.PackedPermutation
import CFSG.Sporadic.Recognition.HNMult3Words

/-! Two actions of the 3-local subgroup `3^(1+4) : (SL2(5) : 2)` of HN, given on the three generators of AxiomMath's
presentation `hn3Rels`: the regular action of the quotient of order 240, and an action on 243 points. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.HNThreeLocalTables
open PackedPermutation CFSG.Sporadic.Recognition.HNMult3

def phi0 : Equiv.Perm (Fin 243) := perm 243
  0x51b5f07dee8e37b8ea0948e7e65e59e3a61168a19e772d999fd9af52b92a93d3904d1a8b883fec5b83b3e1a2c66d0ac3c260b174bed58fd073a8ad5f5aaeb43eb23978a7f1eb408a29a3d6d862674594265c1e95588dd1b68954d77617daa95641c47a1f53234e7585107296e9aba06fef3c6cf2b08261e0d2197e6520cf082cce3d38ca815032c106437b3455dd0e63e2256b300712df4c9b46de2ed43adbed987fc5e8279ccb714a154f92e4356a0542472b1dc94b6e3b66c018cc36a4a5aa8031b75d0f24baacbd33798cc77cdc9d642197bc84cd1c49bb287087161b14042fc89a57220d030b9186bfe5446901020c1300
  0x7faef082ee53ccadea864fe7e60746e362c87b5c5865245495d9a798a8bd56d37a9cbb75721d374c6f3e1126c65091c3c26b3908be2a1f1a2cd6eb309bf1b4c9b2c07ed8b5b82b853394b9afe23435a9c7df84dade234d5a10db5220879fa3d4470ad2bced9d27cfab9ace17098a1eca7d6e325178ef25689028b0dd978bbfba884b18833cc580604405e0a53a772263a67cc1b7e52fa1cbb6e49e0f9366998ed7f26d488cd15b3d4a1be84159a406694292accdb371813b55b170ec364567296c315f1257dc7340d5aa194ea2612d8d0e21768fa03f1c15d0793896164914015de1892e640d020bc4e9745e6a43130c030400
  (by decide +kernel) (by decide +kernel)

def phi1 : Equiv.Perm (Fin 243) := perm 243
  0x5bc0bf5123b7c358c79f8cc5c9874dd41ed309aebc59be622dcccb3907b3cfc24f37a2d1539d3e11da9c264c24d81fd9c8a084cac663b10b8056558ad51d48b0495c83ce431231d7ac990d4ebb5aee2a3c619814bd35205247ab3446a8a386130a1008ad78f125d60230503ab69a54d269018232157dba0c165de677a15f1b2700b85796ea44602ce7eb6817a522dda964c4e472a43b40217b6603b442c12e2ff285b20f7a4a3d7f75f06e654106e5ef6ad0ec70de3f8b8e05916c3304afb590cd5e814bdc18a697aa9bb945e20e8d95dfa71a6b8f1c71ed7992887e296d6fe8e1289e947319db76e97c362b9367e3e0897438
  0x528d4943a41b40696e0a136a78446004261203223e642e0ccac3c5ab8bb6e3e183cf41d4af32d9d8bfe6c2eabee761ecd355f1f0dc9edea67c2871ed863457d550bcb335df8faa992a6396212c665e95d076c1e910cdc92985a9a02b6f230f061939331e3b24e83cb70218e59451c0b08030ba4b177d095a4e1a8e770b4a010e5f1c3f144815381f42826805594762bddba16c753179b1f2a5ddeb70b9b884ce9bef88d2a7e4c72f4db2b49a97276dae56465c3dcc4ca25d87d700d1089d98377fac895354da6b07a3161173c88cc6ee655b9cc4e2b51d74200d2d677a7e9f93adcb914f25a87bbb92e090d6453a36588a8172
  (by decide +kernel) (by decide +kernel)

def phi2 : Equiv.Perm (Fin 243) := perm 243
  0xc1cfb9ba680b497477c463887d1cd790d86a9a93caa5046d8c99e2e48e434a4d48b764f15e038087debc47c0a114e95bb8f2c7219fa4c96eeff0c2d1413d3044100c358a334fac55aa76500fa3ddbda613c66cbe201b891fe0d98586657346df3966e369d681da25af9ce7cb9798223a4e8dcc4b3ee66b5f08701deaa92beb955671792fbbdba07ce18fee4c9196d0e82861297bce5707c32412185d72ab53543840a8ad82d3677fd4ecd2c89426b3d52cb6512d7eb53c278392521a34b036ae3217b46f093f42751160623b458b5a1e84bf9e9b2378e59d370a58310d15c5a2592ab2a70e16b1ed192e7a5c0102dccd050600
  0xc1cfb9ba680b497477c463887d1cd790d86a9a93caa5046d8c99e2e48e434a4d48b764f15e038087debc47c0a114e95bb8f2c7219fa4c96eeff0c2d1413d3044100c358a334fac55aa76500fa3ddbda613c66cbe201b891fe0d98586657346df3966e369d681da25af9ce7cb9798223a4e8dcc4b3ee66b5f08701deaa92beb955671792fbbdba07ce18fee4c9196d0e82861297bce5707c32412185d72ab53543840a8ad82d3677fd4ecd2c89426b3d52cb6512d7eb53c278392521a34b036ae3217b46f093f42751160623b458b5a1e84bf9e9b2378e59d370a58310d15c5a2592ab2a70e16b1ed192e7a5c0102dccd050600
  (by decide +kernel) (by decide +kernel)

def phi : Fin 3 → Equiv.Perm (Fin 243) := ![phi0, phi1, phi2]

def psi0 : Equiv.Perm (Fin 240) := perm 240
  0xeee4e7a1a9dcc7ede8bd90ef8bb7cbe395a8b999c6b5c07aa76fe2739ea67567d7cd66dec4e9c860caa071e1c25deb92ac5e96b8bf887c51d555794cb24ba55749b1d6bbaa47c1cccf9daeeca23fa4db5369d23d9a3cea94e5e6813882d933978e326a84e030d87b862e8a319134df7f2b5062ddba89da7e26d0688d6bbe5f23ad3a6c22d474d3d176ce641f482a43c9c572c34063591aaf4ab44d9c3e17bc784e16b656b3b0585bab45136e1e41123ba39f549b5c442f9877350e93838f8c850f872c0b807d280a70372409276d200865611c07525a18061b4f14054642100439360c032d2925211d1915110d010002
  0xe4efe8a4c199cae7ed9697eee0d5c48b81cc7ceaa0799289cfadb76b699d6876a766cea8e1c760c9e9db5fcb5dc3a9d9bb72e651ac7bddbce24dda564bb3ae4a58a56fbf47abebded7d2b1a13fa3ecc63ed3a6543c9bdc3890bddf9834c083e5328f7431e3857aba2e87308c3393952b80782ab988d8b5503767d16ad45ec527d644226d738d9e75d0cd1f655b7d1ec871bec23b481a5a49b04cb63d9f1bb87e164f55b4b257af63aa13463a6112425ca2539c9a406e0f94260e3682918e848a39860b2d7f620a2923770925706c08216443071d17590619524e0515454104112f35030d2c2824201c1814100c000201
  (by decide +kernel) (by decide +kernel)

def psi1 : Equiv.Perm (Fin 240) := perm 240
  0xbfa7c1d3d2b3989796b1e18b99858381eed190ec7bcc8072cabc6ba392689cce66efbab0e770a9d5ea5f87d4a8e55a657e5451daa44fe28f4ddde674d9e04ad8ab8a9b47e4c56f9144e8ed52bdb7e93e6dacb689deeb39c037369fcfdf46be32c3ad315663c9b976e3db8ecd35d02bb4695bb529dcae28277c9e796c7dc858642522d7c6d6aa2177af1f8c4b3acbc21dc7c41c2c1b2660b25d4e61a234451916bba0b8951559932e138d3878a69aa51411a19d10200f7f2d0e1a3f943c0d8642880b84826e410c7a4009757371086a675062245e5c06575553054c494843183d3b0333302f2a02231e011712000a0704
  0xcedfa5dc9ac7a1a6cbb5c2ab87b9e5b2939bb67b86bcb3b06d6bc8c4ecebde8294d084da62d78a725f6caa5e8f61ed98ef91a3d64fcd894da29d7d80ea58e6cc677a8e9eaf6ac9c3ee4341bbd4543e4e95763dd1ad42e3e9e8e74c3449d3a8ddb8854665e4ae9c2fc531e22de12ce0d939bf7377db287544688825b424d823caa92b9f74d5217fd220cfc0708b1e5559c61c571b7ec14a71198c18be17a4bd1fba56b71564b11413ac9252a712302a2735a010330f639945979683530d908d0c0b48385c810a7c79785a6f1d086e693b6607605d5b36511105504b4047043f3c3a3732292e022622011a16000e090603
  (by decide +kernel) (by decide +kernel)

def psi2 : Equiv.Perm (Fin 240) := perm 240
  0xebe5acd2efb1e1cfe0e4eee6b0c5e9e7a57fd0beb6d375a1918c9fa0daecbbdde8cb7764ce60af869c8ae26eb384715755dc8081d1b74e8dbadb4c8ec37aeae3c94847eda659464573abdf3f936cd8d4d53d50c7986a7c9b8853355ea333d76566b4b8d630c62f9741c82dc22c5abcbdde2a399928b23a5dcd25d924a723c16122c462a2219a2620368f90cc1e6d70ca1c9478293c82aa19c018bf179642169d43b915b51a1437aeada9a8124f528711a4109e5b1d797d0e4967950d922e0c8b893285830a7e5c7b09697674726f6b6807633b5f064b585654514d4a0444403e03383431022b27011f1b00130f0b0805
  0xebe5acd2efb1e1cfe0e4eee6b0c5e9e7a57fd0beb6d375a1918c9fa0daecbbdde8cb7764ce60af869c8ae26eb384715755dc8081d1b74e8dbadb4c8ec37aeae3c94847eda659464573abdf3f936cd8d4d53d50c7986a7c9b8853355ea333d76566b4b8d630c62f9741c82dc22c5abcbdde2a399928b23a5dcd25d924a723c16122c462a2219a2620368f90cc1e6d70ca1c9478293c82aa19c018bf179642169d43b915b51a1437aeada9a8124f528711a4109e5b1d797d0e4967950d922e0c8b893285830a7e5c7b09697674726f6b6807633b5f064b585654514d4a0444403e03383431022b27011f1b00130f0b0805
  (by decide +kernel) (by decide +kernel)

def psi : Fin 3 → Equiv.Perm (Fin 240) := ![psi0, psi1, psi2]

/-- The value of a word at a point. -/
def run {n : ℕ} (g : Fin 3 → Equiv.Perm (Fin n)) : List (Fin 3 × Bool) → Fin n → Fin n
  | [], x => x
  | (i, true) :: w, x => g i (run g w x)
  | (i, false) :: w, x => (g i).symm (run g w x)

theorem lift_apply {n : ℕ} (g : Fin 3 → Equiv.Perm (Fin n)) (w : List (Fin 3 × Bool)) (x : Fin n) :
    FreeGroup.lift g (FreeGroup.mk w) x = run g w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [FreeGroup.lift_mk] at ih ⊢
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
    cases b <;> rfl

theorem lift_eq_one {n : ℕ} {g : Fin 3 → Equiv.Perm (Fin n)} {w : List (Fin 3 × Bool)} (h : ∀ x, run g w x = x) :
    FreeGroup.lift g (FreeGroup.mk w) = 1 :=
  Equiv.ext fun x => (lift_apply g w x).trans (h x)

theorem phi_rels : ∀ r ∈ hn3Rels, FreeGroup.lift phi (FreeGroup.mk r) = 1 := by
  have h : ∀ r ∈ hn3Rels, ∀ x, run phi r x = x := by decide +kernel
  exact fun r hr => lift_eq_one (h r hr)

theorem phi_comm : ∀ i, FreeGroup.lift phi (FreeGroup.mk (hn3Cw i)) = phi i := by
  have h : ∀ i, ∀ x, run phi (hn3Cw i) x = phi i x := by decide +kernel
  exact fun i => Equiv.ext fun x => (lift_apply _ _ x).trans (h i x)

theorem phi_pow : ∀ i, hn3Ord i ≠ 0 → phi i ^ hn3Ord i = 1 := by
  have h : ∀ x, phi 2 (phi 2 x) = x := by decide +kernel
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact Equiv.ext fun x => h x

theorem psi_rels : ∀ r ∈ hn3Rels, FreeGroup.lift psi (FreeGroup.mk r) = 1 := by
  have h : ∀ r ∈ hn3Rels, ∀ x, run psi r x = x := by decide +kernel
  exact fun r hr => lift_eq_one (h r hr)

theorem psi_comm : ∀ i, FreeGroup.lift psi (FreeGroup.mk (hn3Cw i)) = psi i := by
  have h : ∀ i, ∀ x, run psi (hn3Cw i) x = psi i x := by decide +kernel
  exact fun i => Equiv.ext fun x => (lift_apply _ _ x).trans (h i x)

theorem psi_pow : ∀ i, hn3Ord i ≠ 0 → psi i ^ hn3Ord i = 1 := by
  have h : ∀ x, psi 2 (psi 2 x) = x := by decide +kernel
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact Equiv.ext fun x => h x

/-- Words for generators of the kernel of the first action. -/
def kernelCodes : List (List ℕ) := [[0, 2, 4, 0, 2, 4], [1, 4, 3, 1, 4, 3], [3, 1, 4, 3, 1, 4], [0, 2, 2, 2, 0, 3, 3], [0, 3, 3, 0, 2, 2, 2]]

theorem psi_kernel : ∀ c ∈ kernelCodes, FreeGroup.lift psi (FreeGroup.mk (ofCodes3 c)) = 1 := by
  have h : ∀ c ∈ kernelCodes, ∀ x, run psi (ofCodes3 c) x = x := by decide +kernel
  exact fun c hc => lift_eq_one (h c hc)

theorem phi_descent : ∀ i : Fin 243, i ≠ 0 → ∃ c ∈ kernelCodes,
    FreeGroup.lift phi (FreeGroup.mk (ofCodes3 c)) i < i ∨ (FreeGroup.lift phi (FreeGroup.mk (ofCodes3 c)))⁻¹ i < i := by
  have h : ∀ i : Fin 243, i ≠ 0 → ∃ c ∈ kernelCodes, run phi (ofCodes3 c) i < i ∨
      ∃ j < i, run phi (ofCodes3 c) j = i := by decide +kernel
  intro i hi
  obtain ⟨c, hc, h | ⟨j, hj, h⟩⟩ := h i hi
  · exact ⟨c, hc, Or.inl ((lift_apply _ _ i).symm ▸ h)⟩
  · refine ⟨c, hc, Or.inr ?_⟩
    rw [← lift_apply] at h
    rw [Equiv.Perm.inv_eq_iff_eq.mpr h.symm]
    exact hj

theorem psi_descent : ∀ i : Fin 240, i ≠ 0 → ∃ k, psi k i < i ∨ (psi k)⁻¹ i < i := by
  have h : ∀ i : Fin 240, i ≠ 0 → ∃ k, psi k i < i ∨ (psi k).symm i < i := by decide +kernel
  exact h

theorem phi_noncomm (c d : List ℕ) (h : ∃ x, run phi (ofCodes3 c) (run phi (ofCodes3 d) x) ≠
    run phi (ofCodes3 d) (run phi (ofCodes3 c) x)) :
    FreeGroup.lift phi (FreeGroup.mk (ofCodes3 c)) * FreeGroup.lift phi (FreeGroup.mk (ofCodes3 d)) ≠
      FreeGroup.lift phi (FreeGroup.mk (ofCodes3 d)) * FreeGroup.lift phi (FreeGroup.mk (ofCodes3 c)) := by
  intro h'
  obtain ⟨x, hx⟩ := h
  apply hx
  have := congrArg (fun σ : Equiv.Perm (Fin 243) => σ x) h'
  simpa only [Equiv.Perm.mul_apply, lift_apply] using this

theorem phi_one_pow : phi 1 ^ 10 = 1 := by
  have h : ∀ x, run phi (ofCodes3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) x = x := by decide +kernel
  exact Equiv.ext fun x => h x

theorem noncomm_t : FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [0, 2, 4, 0, 2, 4])) *
    FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [2, 2, 2, 2])) ≠
      FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [2, 2, 2, 2])) *
        FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [0, 2, 4, 0, 2, 4])) :=
  phi_noncomm _ _ (by decide +kernel)

theorem noncomm_v : FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [0, 2, 4, 0, 2, 4])) *
    FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [0, 2, 2, 2, 0, 3, 3])) ≠
      FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [0, 2, 2, 2, 0, 3, 3])) *
        FreeGroup.lift phi (FreeGroup.mk (ofCodes3 [0, 2, 4, 0, 2, 4])) :=
  phi_noncomm _ _ (by decide +kernel)

end SymmetricSubgroupAsymptotics.HNThreeLocalTables
