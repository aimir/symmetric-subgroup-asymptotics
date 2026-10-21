# Counting framework, critical subgroups and assembly

References are to the [paper](../../paper/main.tex) and its
[supplement](../../paper/supplement.tex). Notation is as in the
[proof map](README.md).

## Normalized counts (DEF-COUNT)

$A_n = s_n/L_n$ is the normalized number of subgroups. For $k \ge 0$,
$F_k$ is the number of 2-subgroups of $S_{2k}$ without fixed points, divided
by $L_{2k}$, and $E_k$ counts those among them with a noncritical orbit, so
that $F_k = C_{2k} + E_k$. These sequences count different families. The
recurrence for $E_k$ (Theorem 8.1) has the numbers $A_b$ on its right-hand
side, so no estimate for $F_k$ is needed first.

## Labelled orbit data (CNT-WEIGHT)

Every subgroup of $S_n$ is a subdirect product of its actions on its orbits.
If the orbit actions are conjugates of transitive groups $U$ of degrees
$w_U$, with $m_U$ orbits of type $U$, the number of ways to choose the
orbits and the actions on them is

$$\frac{n!}{\prod_U |N(U)|^{m_U}\, m_U!},$$

where $N(U)$ is the normalizer of $U$ in $S_{w_U}$ (Section 3.2). A subgroup
determines its orbits and its orbit actions, so these data are not
overcounted.

**Distinguishing an orbit.** For one orbit of type $U \le S_w$ and
$b = n - w$, the orbit and the action on it can be chosen in
$n!/(b!\,|N(U)|)$ ways. If $z_U(J)$ bounds the number of subgroups with a
given orbit, action $U$ on it, and action $J \le S_b$ on the other points
(by Goursat's lemma one may take $z_U(J) = Z_J(U)$), then the normalized
number of subgroups with an orbit of type $U$ is at most

$$\frac{\Delta(n,b)}{|N(U)|}\cdot\frac{1}{L_b}\sum_{J \le S_b} z_U(J),
\qquad \Delta(n,b) = \frac{n!\,L_b}{b!\,L_n}.$$

Lemma 3.1 gives
$\log\Delta(n,b) \le -\lfloor w/2\rfloor b/4 - w^2/16 + O(w\log n)$.

## Critical subgroups (CRT-MODEL)

| Action | Degree | Quotient | $\lvert N(U)\rvert$ |
|---|---:|---|---:|
| $C_2$ | 2 | $\mathbb F_2$ | 2 |
| regular $V_4$ | 4 | $\mathbb F_2^2$ | 24 |
| natural $D_8$ | 4 | $D_8/Z(D_8) \cong \mathbb F_2^2$ | 8 |
| $2^{1+4}_+$ | 8 | $2^{1+4}_+/Z \cong \mathbb F_2^4$ | 384 |

Fix a product $D$ of critical actions of total degree $2m$, let $K$ be the
product of the kernels, and $V = D/K \cong \mathbb F_2^m$ (Section 4).

* The subdirect products of $D$ containing $K$ are the preimages of the
  subspaces of $V$ that project onto every factor. There are
  $G_m(1 + O(m 2^{-m/2}))$ of them (Lemma 4.1).
* Over a subspace $U$ of dimension $k$, the subgroups with image $U$ are
  counted by $\sum_{B \le \mathcal A(U)} 2^{k \dim B}$, where $\mathcal A(U)$
  is the annihilator of the span of the squares $q(U) \subseteq K$
  (Lemma 4.2). The other subdirect products number $O(G_m 2^{-\delta})$
  with $\delta = m/2 - \dim K$ (Proposition 4.4). Summed over all products
  $D$, they are an exponentially small fraction of $L_n$.
* For odd $n$, a critical subgroup has one fixed point or one $S_3$ orbit. In
  the latter case it contains $A_3$ on that orbit, and the count reduces to
  the even case with an extra factor $C_2$.

This gives Theorem 1.2: the critical subgroups number
$L_n(1 + O(2^{-an}))$.

## Transfer estimates (CNT-LIFT, CNT-GRAPH, CNT-FUSION)

A family of subgroups satisfies a *transfer estimate* if its normalized size
is at most $\eta(n) + \sum_{b<n} K(n,b) A_b$, with $\eta(n) = O(2^{-an^2})$
and $\sum_b K(n,b) = O(2^{-a'n})$. The tools are the following.

* **Lifts** (Lemma 5.2). For an extension $1 \to A \to Q \to B \to 1$ with
  $A$ elementary abelian, the lifts of an epimorphism $J \to B$ to $J \to Q$
  number at most $|A|\,|H^1(B,A)|\,p^{r(A)b/p}$. Here $r(A)$ is the largest
  socle multiplicity of a simple module in $A$, divided by its dimension over
  its endomorphism field.
* **Moments** (Lemma 5.3, Propositions 5.4 and 5.5). Homomorphisms from the
  same $J$ to groups with faithful actions of degree $v$ can be encoded, $q$
  at a time, as one subgroup of $S_{b+qv}$. Hence
  $\sum_J Z_J(R)^q \le s_{b+qv}$.
* **Transfer theorems** (Theorems 5.6–5.9). Suppose
  $|\Epi(J, U/N)| \le D\,2^{\lambda b}\Phi(J)$ with
  $\sum_J \Phi(J)^q \le s_{b+qv}$ and $g = w - v - 8\lambda > 0$. Then the
  groups $J$ with $\Phi(J)$ below a threshold contribute an exponentially
  small multiple of $A_b$. The others contribute $2^{-\Omega(n^2)}$, by the
  moment bound and the Roney-Dougal–Tracey bound
  $s_n \le 2^{n^2/16 + O(n^{3/2})}$. Theorem 5.9 handles actions of
  unbounded degree. Its hypothesis on the total weight of the certificates of
  each degree is verified in Section S1.

## Assembly (ASM-MAIN, THM-MAIN)

Theorem 10.1 partitions the noncritical subgroups into four classes:

1. some orbit action is neither a 2-group nor $C_3$, $A_4$, $S_3$
   (Theorem 7.2);
2. otherwise, some orbit has action $C_3$ or $A_4$ (Theorem 9.1);
3. otherwise, there are more $S_3$ orbits and fixed points than a critical
   subgroup allows (Theorem 9.2);
4. the rest. Its normalized size is $E_k$ for $n = 2k$, and at most
   $u_k E_k + v_k E_{k-1}$ for $n = 2k+1$ (Proposition 9.3). Theorem 8.1
   bounds $E_k$ in terms of the $A_b$.

Adding the four transfer estimates gives
$R_n \le \eta(n) + \sum_{b<n} K(n,b)A_b$ with exponentially small total mass.
Lemma 2.1 shows that this recurrence forces $A_n$ to be bounded, and then
$R_n = O(2^{-cn})$. Together with Theorem 1.2 this proves Theorem 1.1. No
bound on $A_n$ is used to prove the recurrence.

## Subgroups with one $C_3$ orbit (APP-C1)

The subgroups with exactly one orbit with action $C_3$ and no orbit with
action $A_4$ are bounded directly in Theorem S14.5. Its proof counts, for
each subgroup $K$ of the complement, the homomorphisms $K \to C_3$ that admit
a section. Complements of small 3-rank are bounded directly (Proposition
S14.1); every other complement has an orbit with one of finitely many actions
of degree 6, 9, 12 or 27, which is distinguished (Lemma S14.2).
In the proof of Theorem 7.2, these subgroups are removed before the estimates
for growing degree are summed. So are the subgroups whose remaining violating
orbits all have length three. A violating orbit is one whose action is not a
2-group, not natural $S_3$, and has none of the block systems of size two
covered by Corollary 7.1 (Section S14). These orbits of length three necessarily have action $C_3$
(Theorem S14.6). The sum therefore starts at degree four, where the only
remaining actions are the natural $A_4$ and $S_4$.
