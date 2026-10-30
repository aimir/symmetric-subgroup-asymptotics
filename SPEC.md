# Statements

This document states the main theorem, its corollaries, and the main
intermediate results, with the exact normalizations. The
[proof map](docs/blueprint/README.md) explains how they are proved. The
[Lean statement module](formal/SymmetricSubgroupAsymptotics/Statements.lean)
formalizes the definitions and the three targets T1–T3.

## 1. Objects

$s_n$ is the number of subgroups of the symmetric group on a fixed set of $n$
labelled points. Subgroups are counted individually, not up to conjugacy or
isomorphism.

For $k \ge 0$ let

$$G_k = \sum_{j=0}^{k} \prod_{i=0}^{j-1} \frac{2^k - 2^i}{2^j - 2^i},$$

evaluated in the rationals, with the empty product equal to $1$. A separate
counting argument identifies $G_k$ with the number of subspaces of
$\mathbb F_2^k$; this identity is a proof obligation, not the definition.

Define rational numbers $c_k$, with $c_k = 0$ for $k < 0$, by

$$c_k = \sum_{a + 2b + 4d = k} \frac{1}{2^a a!\; 6^b b!\; 384^d d!},$$

so that $\sum_k c_k x^k = \exp(x/2 + x^2/6 + x^4/384)$. Equivalently, $c_0 = 1$
and $k\,c_k = c_{k-1}/2 + c_{k-2}/3 + c_{k-4}/96$ for $k \ge 1$. With
$m = \lfloor n/2 \rfloor$, the main term is

$$L_n = \begin{cases} n!\, G_m\, c_m, & n = 2m,\\ n!\, G_m\,(c_m + c_{m-1}/6), & n = 2m+1. \end{cases}$$

In particular $L_0 = L_1 = 1$ and $L_n > 0$ for all $n$. These definitions do
not need an analytic exponential function.

## 2. Main theorem (T1)

There are real constants $c > 0$ and $K > 0$ and an integer $N_0$ such that,
for every $n \ge N_0$,

$$\left| \frac{s_n}{L_n} - 1 \right| \le K\, 2^{-cn}.$$

The same constants work for both parities. The statement makes no assumption
on the subgroups (for instance that they are 2-groups, soluble or
transitive), and it does not assume that $s_n/L_n$ is bounded. No explicit
value of $c$ or $N_0$ is claimed.

## 3. Corollaries (T2, T3)

**Saddle point (T2).** For $m \ge 1$ let $\rho_m$ be the unique positive
solution of $m = \rho/2 + \rho^2/3 + \rho^4/96$, and put
$\sigma^2 = \rho/2 + 2\rho^2/3 + \rho^4/24$ at $\rho = \rho_m$. Let

$$Q_n = n!\, G_m\, \frac{\exp(\rho/2 + \rho^2/6 + \rho^4/384)}{\rho^m \sqrt{2\pi\sigma^2}} \times
\begin{cases} 1, & n = 2m,\\ 1 + \rho/6, & n = 2m+1, \end{cases}$$

for $n \ge 2$. Then $|s_n/Q_n - 1| \le K/n$ for $n \ge N_0$. The estimate
for $L_n/Q_n$ is proved independently of T1, and T1 transfers it to $s_n$.

**Elementary formula (T3).** Let $\varphi = \prod_{k \ge 1}(1 - 2^{-k})$,

$$\kappa_0 = \varphi^{-1} \sum_{j \in \mathbb Z} 2^{-j^2}, \qquad
\kappa_1 = \varphi^{-1} \sum_{j \in \mathbb Z} 2^{-j(j-1)},$$

$$C_0 = \frac{\kappa_0}{e^{4/3}\sqrt2},\quad
C_1 = \frac{48^{3/8}\kappa_0}{6e^{4/3}2^{7/16}},\quad
C_2 = \frac{\kappa_1}{e^{4/3}2^{3/4}},\quad
C_3 = \frac{48^{3/8}\kappa_1}{6e^{4/3}2^{11/16}},$$

and, for $n \ge 1$ with $j = n \bmod 4$,

$$M_n = \begin{cases}
C_j\, 2^{n^2/16} \left(\dfrac{n^7}{48 e^7}\right)^{n/8} e^{2\sqrt{n/3} + (48n)^{1/4}/2}, & n \text{ even},\\[8pt]
C_j\, n^{3/8}\, 2^{n^2/16} \left(\dfrac{n^7}{96 e^7}\right)^{n/8} e^{2\sqrt{n/3} + (48n)^{1/4}/2}, & n \text{ odd}.
\end{cases}$$

Then, for $n \ge N_0$,

$$\left| \frac{s_n}{M_n} - 1 - \delta_n \right| \le \frac{K}{\sqrt n},
\qquad \delta_n = \begin{cases} -4/(48n)^{1/4}, & n \text{ even},\\ 2/(48n)^{1/4}, & n \text{ odd}. \end{cases}$$

So $M_n$ alone has relative error $O(n^{-1/4})$, and adding the correction
$\delta_n$ improves this to $O(n^{-1/2})$. Decimal values of the $C_j$ are
illustrations, not part of the statement.

## 4. Intermediate results

The proof of T1 goes through the following results; the paper proves each
of them.

**Critical subgroups.** The subgroups of $S_n$ whose orbit actions are $C_2$,
regular $V_4$, natural $D_8$ or $2^{1+4}_+$ (degree 8), with one extra fixed
point or $S_3$ orbit when $n$ is odd, number $L_n(1 + O(2^{-cn}))$.

**Sections of permutation modules (T4).** Let $T \le S_k$ be transitive and not a 2-group, with
$k \ge 24$ even. Let $A$ be a section of the permutation module
$\mathbb F_2^k$ on which $T$ acts through a quotient $B$. Then there is a
subspace $C \le A^B$ with

$$2 \dim C + 4\, \mu(A/C) \le \tfrac{47}{48} k,
\qquad \mu(M) = \max_X \frac{m_X(\operatorname{Soc} M)}{\dim_{\operatorname{End}_B X} X},$$

the maximum over simple $\mathbb F_2 B$-modules $X$, with $\mu(0) = 0$.

**2-group error (T5).** Let $E_m$ be the number of 2-subgroups of $S_{2m}$
without fixed points and with an orbit whose action is not one of the four
critical actions, divided by $L_{2m}$. Then
$E_m \le \eta(m) + \sum_{r < 2m} K(m,r)\, s_r/L_r$, with
$\eta(m) + \sum_r K(m,r) = O(2^{-am})$. Together with T1 this gives
$E_m = O(2^{-am})$.

**Closing the recurrence (T6).** Suppose $A_n = C_n + R_n$ with $C_n$ bounded,
$R_n \ge 0$, and for large $n$

$$R_n \le \eta(n) + \sum_{r < n} K(n,r) A_r, \qquad K \ge 0, \quad
\eta(n) + \sum_r K(n,r) \le C\, 2^{-an}.$$

Then $A_n$ is bounded and $R_n = O(2^{-an})$. In the proof, the bound on
$A_n$ is a consequence of the recurrence and is not assumed while
establishing it.

## 5. Formal statement conventions

The Lean module defines T1, T2 and T3 and the definition obligations listed
in [formal/README.md](formal/README.md). Their joint form is: there are real
$c, K_1, K_2, K_3 > 0$ and a natural $N_0 \ge 2$ such that, for every
$n \ge N_0$, all three inequalities above hold. The correspondence with the
Lean names is as follows.

| Mathematics | Lean |
|---|---|
| $s_n$ | `subgroupCount n`, the cardinality of the subgroups of the permutation group on `Fin n` |
| $G_k$ | `binaryGaussianSum k`, the rational sum above |
| number of subspaces of $\mathbb F_2^k$ | `binarySubspaceCount k`; the obligation `DefinitionChecks.subspace_formula` states that it equals `binaryGaussianSum k` |
| $m$, $n \bmod 2$ | `halfDegree n`, `parity n` |
| $c_k$ | `criticalCoefficient k` |
| $c_m$ or $c_m + c_{m-1}/6$ | `parityCoefficient n` |
| $L_n$ | `exactBenchmark n` |
| $\rho_m$, $Q_n$ | `saddleRadius m`, `saddleBenchmark n` |
| $\varphi$, $\kappa_0$, $\kappa_1$, $C_j$ | `eulerProduct`, `kappaEven`, `kappaOdd`, `residueConstant j` |
| $M_n$, $\delta_n$ | `elementaryBenchmark n`, `firstCorrection n` |

Conventions:

* Indices are natural numbers. Shifted coefficients with negative index are
  zero, so an implementation must guard $c_{m-1}$ at $m = 0$; truncated
  natural subtraction is not a substitute.
* $s_n$, the factorials, $G_k$ and the $c_k$ are cast to real numbers
  before analytic arithmetic. Fractional and negative exponents are real
  exponents.
* $\rho_m$ is defined for $m \ge 1$; existence and uniqueness are proof
  obligations. For total definitions, $Q_0 = Q_1 = 1$ and $M_0 = 1$; these
  values lie outside the asserted range.
* Convergence and positivity of $\varphi$ and of both theta sums, and
  positivity of $L_n$, $Q_n$ and $M_n$, are proof obligations.
* T2 and T3 are first proved with $L_n$ in place of $s_n$, without using T1,
  and then transferred to $s_n$ by T1.

No optimized exponent, effective onset or stronger remainder is part of
these targets.

The theorems `T1_of_seven_published_inputs` and
`allTargets_of_seven_published_inputs` in
[MarkedC4PublishedSevenTargets.lean](formal/SymmetricSubgroupAsymptotics/MarkedC4PublishedSevenTargets.lean)
prove T1, and T1–T3 together with the definition obligations, from seven
published results passed as hypotheses. They are listed in
[formal/README.md](formal/README.md#hypotheses-of-the-final-theorem), and
[ASSUMPTIONS.md](ASSUMPTIONS.md) describes the trust boundary.
