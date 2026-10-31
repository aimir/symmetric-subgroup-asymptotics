# Proof map

This page summarizes the structure of the proof of the main theorem
(see [SPEC.md](../../SPEC.md) for the exact statement) and says where each
step is proved. Numbers like "Theorem 5.6" refer to the
[paper](../../paper/main.tex), and numbers like "Theorem S18.4" to its
[supplement](../../paper/supplement.tex). The [reading guide](MANUSCRIPT_ROUTE.md)
suggests an order in which to read them. The Lean proof has its own
organization, described in
[formal/README.md](../../formal/README.md#proof-organization).

## Notation

* $s_n$ is the number of subgroups of $S_n$, conjugates counted separately.
* $G_k$ is the number of subspaces of $\mathbb F_2^k$, and $c_k$ is defined by
  $\sum_k c_k x^k = \exp(x/2 + x^2/6 + x^4/384)$.
* $L_n = n!\,G_m c_m$ for $n = 2m$, and $L_n = n!\,G_m (c_m + c_{m-1}/6)$ for
  $n = 2m+1$. The main theorem is $s_n = L_n(1 + O(2^{-cn}))$.
* $A_n = s_n/L_n$. $C_n$ is the number of critical subgroups divided by $L_n$
  (critical subgroups are defined below), and $R_n = A_n - C_n$.
* For a transitive $U \le S_k$ and $J \le S_r$, $\mathrm{sd}_J(U)$ is the number of
  subdirect products of $U \times J$.

## The argument in five steps

1. **The critical subgroups give the main term** (Section 4). The four
   transitive actions $C_2$, regular $V_4$, natural $D_8$ and $2^{1+4}_+$ on
   8 points each have a quotient isomorphic to $\mathbb F_2^{k/2}$, where $k$
   is the number of points. A subgroup is critical if it acts on every orbit
   by one of these actions, allowing one fixed point or one $S_3$ orbit when
   $n$ is odd. The critical
   subgroups number $L_n(1 + O(2^{-cn}))$ (Theorem 1.2). This gives the lower
   bound.
2. **One orbit at a time** (Sections 2 and 5). A subgroup with an orbit of
   type $U$ is determined by $U$, its action $J$ on the other $r$ points, and
   a subdirect product of $U \times J$. Distinguishing that orbit bounds the
   normalized count by $\Delta(n,r)\,|N(U)|^{-1}\,L_r^{-1}\sum_J \mathrm{sd}_J(U)$, where
   $\Delta(n,r) \approx 2^{-kr/8 - k^2/16}$. A uniform bound
   $\mathrm{sd}_J(U) \le 2^{(k/8-\delta)r}$ would make this an exponentially small
   multiple of $A_r$. The theorems of Section 5.3 (Theorems 5.6–5.9) prove such
   estimates when the bound holds except for a few groups $J$. The exceptions
   are controlled by moment bounds $\sum_J \mathrm{sd}_J(R)^q \le s_{r+qv}$ and the
   Roney-Dougal–Tracey bound $s_n \le 2^{n^2/16 + O(n^{3/2})}$.
3. **Orbits that are not 2-groups** (Sections 6 and 7). The bound for sections
   of permutation modules (Theorem 6.1) handles actions with blocks of size two.
   A case analysis covers the remaining actions (Theorem 7.2, with the cases
   in Supplement Part I).
4. **Orbits that are 2-groups, and small orbits** (Sections 8 and 9). Long
   2-group orbits are handled by a version of Theorem 6.1 for 2-groups.
   Orbits of length at most 16 are covered by computer-checked certificates.
   A joint count handles the critical actions together with regular $C_4$
   and twelve exceptional actions (Theorem 8.1, Supplement Part II). Orbits
   with action $C_3$, $A_4$ or $S_3$, and extra fixed points, are handled in
   Theorems 9.1–9.3 (Supplement Part III).
5. **Induction** (Section 10). Steps 3 and 4 give
   $R_n \le \eta(n) + \sum_{r<n} K(n,r) A_r$ with $\eta(n) + \sum_r K(n,r)$
   exponentially small (Theorem 10.1). By induction on $n$ (proof of
   Theorems 1.1 and 1.3 in Section 10), $A_n$ is bounded, and then
   $R_n = O(2^{-cn})$. No bound on $A_n$ is assumed beforehand.

Section 11 evaluates $L_n$ by a saddle-point estimate and gives the
elementary asymptotic formula. Section 12 derives the results on random
subgroups.

## Dependencies

```mermaid
flowchart TD
  W[Labelled orbit weights and Goursat's lemma] --> C[Critical subgroups: Theorem 1.2]
  G[Galois numbers and coefficient estimates] --> C
  W --> T[Recurrence bounds: Section 5]
  M[Moment bounds and the Roney-Dougal-Tracey bound] --> T
  S[Sections of permutation modules: Theorem 6.1] --> N[Orbits that are not 2-groups: Theorem 7.2]
  T --> N
  F[Finite certificates: Appendix A] --> N
  F --> B[2-group orbits: Theorem 8.1]
  T --> B
  C --> B
  T --> P[C3, A4, S3 orbits and fixed points: Section 9]
  B --> P
  N --> R[Recurrence: Theorem 10.1]
  B --> R
  P --> R
  C --> R
  R --> MT[Main theorem, by induction: Section 10]
  G --> A[Saddle point and elementary formula: Section 11]
  MT --> A
```

## Components

These identifiers are used in the blueprint documents. The dependency
specification [provenance/claims.json](../../provenance/claims.json) lists the
components at a finer level, under its own identifiers, and records the
declared dependencies between them; each entry names the documents that
explain it.

| Identifier | Statement | Where |
|---|---|---|
| DEF-COUNT | Definitions of $s_n$, $L_n$, $A_n$ and the 2-group counts $F_m$, $E_m$ | Sections 1, 3, 8 |
| CNT-WEIGHT | Number of labelled orbit data with given orbit actions | Section 3.2 |
| ANA-GAUSS | Bounds and asymptotics for Gaussian binomials and $G_m$ | Section 3.3, Lemma 11.1 |
| ANA-COEF | Recurrence and ratio bounds for $c_m$ | Section 3.3 |
| CRT-MODEL | Count of critical subgroups, including non-canonical lifts | Section 4 |
| CNT-LIFT | Lifts of a homomorphism through an extension with elementary abelian kernel | Lemma 5.2 |
| CNT-GRAPH | Moment bounds from encoding several homomorphisms as one subgroup | Lemma 5.3, Propositions 5.4, 5.5 |
| CNT-FUSION | Recurrence bounds for finite lists and for growing degrees | Theorems 5.6–5.9 |
| CAP-SECTION | Bound for sections of permutation modules | Theorem 6.1 |
| NB-EXHAUST | Every action that is not a 2-group or $C_3$, $A_4$, $S_3$ is covered | Theorem 7.2, Supplement Part I |
| BIN-LARGE | 2-group orbits of length at least 32 | Theorems S18.1, S18.4 |
| FIN-MENU | Certificates for all transitive 2-groups of degree at most 16 outside the list $\mathcal A$ of Section 8 | Lemma S18.7, Appendix A |
| BIN-SMALL | 2-groups all of whose orbits have length at most 16 | Proof of Theorem 8.1 (Section S18) |
| BIN-MIX | Joint count of critical, $C_4$ and exceptional orbits | Theorem S20.15 |
| BIN-TRANSPORT | Reconstructing a subgroup from its quotient images | Section S19 |
| BIN-ERROR | Recurrence for the 2-group error $E_m$ | Theorem 8.1 |
| ASM-OLD | Sum of the estimates over all actions that are not 2-groups | Proof of Theorem 7.2, Section S1 |
| ASM-MAIN | Recurrence for $R_n$ | Theorem 10.1 |
| THM-MAIN | $s_n = L_n(1 + O(2^{-cn}))$; all but $O(2^{-cn}s_n)$ subgroups are critical | Theorems 1.1, 1.3 |
| ANA-SADDLE | Saddle-point formula for $L_n$ | Theorem 11.2 |
| ANA-EXPLICIT | Elementary formula for $L_n$ and its first correction | Theorem 11.3 |
| THM-EXPLICIT | Saddle-point and elementary formulas for $s_n$ | Corollary 11.4 |
| THM-RANDOM | Orbit lengths and nilpotency of a random subgroup (not formalized) | Corollaries 1.4 and 1.5, Section 12 |
| THM-ORDER | Structure and order of a random subgroup (not formalized) | Corollaries 1.6 and 1.7, Section 12 |

The component pages give more detail:

1. [Counting framework, critical subgroups and assembly](COUNTING_AND_ASSEMBLY.md)
2. [Sections of permutation modules, non-2-group orbits and 2-group orbits](CAPACITY_AND_BINARY.md)
3. [Small orbits and attachments to critical products](GLOBAL_COMPONENTS.md)
4. [Evaluation of the main term](ANALYTIC_COROLLARIES.md)
5. [Finite certificates and their scope](FINITE_CERTIFICATES.md)
6. [Published results used](../../provenance/LITERATURE.md)
