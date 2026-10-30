# Sections of permutation modules, non-2-group orbits and 2-group orbits

References are to the [paper](../../paper/main.tex) and its
[supplement](../../paper/supplement.tex). Notation is as in the
[proof map](README.md).

## Sections of permutation modules (CAP-SECTION)

Let $T \le S_k$ be transitive and not a 2-group, with $k \ge 24$ even, and
let $A$ be a section of the permutation module $\mathbb F_2^k$ on which $T$
acts through a quotient $B$. Theorem 6.1 gives a subspace $C \le A^B$ with

$$2\dim C + 4\,\mu(A/C) \le \tfrac{47}{48}\,k,$$

where $\mu(A/C)$ is the largest socle multiplicity of a simple $\mathbb F_2B$-module in
$A/C$, divided by its dimension over its endomorphism field. The quotient $A/C$
may have simple submodules that are not submodules of $A$; they are included.

The proof combines three bounds, all based on Tracey's bounds for generators
of submodules of permutation modules: fixed vectors of a section have
dimension at most $5k/16$ (Lemma 6.3); the preimage of the fixed vectors of
$A/A^B$ has dimension at most $3k/8$ (Lemma 6.4); and fixed vectors and a
nontrivial isotypic socle component together satisfy
$2t + 4\mu' \le 47k/48$ (Proposition 6.5). The subspace $C$ is chosen so that
$H^1(B,C)$ meets the kernel of $H^1(B, A^B) \to H^1(B, A)$ trivially; then
$\dim (A/C)^B = \dim A^B - \dim C$.

## Orbits that are not 2-groups (NB-EXHAUST, ASM-OLD)

**Blocks of size two.** If $U \le S_{2\ell}$ has $\ell$ blocks of size two, with
kernel $K \le C_2^\ell$ and action $T$ on the blocks, then for $N \lhd U$ the
quotient $U/N$ is an extension of the section $KN/N$ of $\mathbb F_2^\ell$ by
$B = U/KN$. If $T$ is not a 2-group and $\ell \ge 24$ is even, Theorem 6.1
and the moment bound of Proposition 5.4 verify the hypotheses of Theorem 5.6
with $g \ge \ell/48$ (Corollary 7.1).

**The case analysis** (Theorem 7.2). Every transitive action that is not a
2-group and not natural $C_3$, $A_4$ or $S_3$ is covered:

* primitive with nonabelian socle (Theorem S5.3), affine of degree at least
  1024 (Theorem S6.2), and the remaining affine primitive groups
  (Theorems S6.3, S6.6 and Proposition S6.4);
* imprimitive with a primitive block action $L$ of degree $u$: nonabelian
  socle (Theorem S5.3); affine with $u \notin \{2,3,4,5,8,9,16\}$
  (Theorem S7.2); affine with $u \in \{5,8,9,16\}$ (Theorem S8.3 and
  Sections S10, S12); $u = 3$ (Theorems S8.1, S9.9, Proposition S9.3);
  $u = 4$ (Theorems S8.2, S8.4, S10.5, S12.14, S13.4); and $u = 2$
  (Theorem S8.1, Sections S11 and S12, and Corollary 7.1 for the twelve
  remaining block counts between 24 and 3072).

Each case verifies the hypotheses of one of Theorems 5.6–5.9 for every normal
subgroup. For bounded degree there are finitely many actions. For unbounded
degree, Section S1 bounds the total weight of the certificates of each
degree, as required by Theorem 5.9. Each subgroup is counted once, through an
orbit whose action is outside the list (Section S1.1); an orbit with the
natural action of $C_3$ or $A_4$ is never the chosen one.

## Orbits that are 2-groups (BIN-LARGE, FIN-MENU, BIN-SMALL, BIN-MIX, BIN-TRANSPORT, BIN-ERROR)

Theorem 8.1 bounds the normalized number $E_m$ of 2-subgroups of $S_{2m}$
without fixed points that have a noncritical orbit:

$$E_m \le \eta_B(m) + \sum_{r<2m} K_B(m,r) A_r,
\qquad \eta_B(m) + \sum_r K_B(m,r) = O(2^{-am}).$$

The proof (Section S18) splits by orbit length.

* **Length at least 64.** The 2-group version of Theorem 6.1 gives
  $2\dim C + 4\dim(A/C)^B \le 15s/16$ for $s \ge 32$ blocks
  (Theorems S17.4, S17.5 and Lemma S18.3). The number of transitive 2-groups
  of degree $k$ and of their normal subgroups is $2^{O(k^2/\sqrt{\log k})}$
  (Lemma S18.2), which is small enough to sum over (Theorem S18.4).
* **Length 32.** Theorem S18.1 chooses the subspace $C$ together with a
  permutation representation of $B$ of degree 8 or 16, so that $g \ge 2$.
* **Length at most 16.** Let $\mathcal A$ be the list of the critical
  actions, regular $C_4$, and twelve exceptional actions of degrees 8 and
  16. For every transitive 2-group of degree at most 16 outside $\mathcal A$
  and every normal subgroup, a computer check finds one of four
  certificates (Lemma S18.7). The completeness of the check is
  Lemma S18.5: every transitive 2-group is reached from a Sylow subgroup by
  transitive subgroups of index two, and every normal subgroup from the
  trivial one by central extensions of order two. Three of the certificates
  give recurrence bounds by the first-moment argument of Proposition 5.7.
  The fourth replaces the orbit by a subdirect product of actions in
  $\mathcal A$.
* **The joint count.** The subgroups all of whose orbit actions lie in
  $\mathcal A$, with a noncritical orbit, have normalized number
  $2^{-\Omega(m)}$ (Theorem S20.15). Proposition S19.1 reconstructs a
  subgroup from its replaced version, and the extra data needed for this cost
  at most $(2m+2)^{20C}$, where $C$ is the noncritical half-support
  (Proposition S19.2). The profile bounds of Theorem S20.15 absorb this
  factor.
