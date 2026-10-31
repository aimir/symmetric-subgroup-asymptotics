# Counting framework, critical subgroups and assembly

References are to the [paper](../../paper/main.tex) and its
[supplement](../../paper/supplement.tex). Notation is as in the
[proof map](README.md).

## Normalized counts (DEF-COUNT)

$A_n = s_n/L_n$ is the normalized number of subgroups. For $m \ge 0$,
$F_m$ is the number of 2-subgroups of $S_{2m}$ without fixed points, divided
by $L_{2m}$, and $E_m$ counts those among them with a noncritical orbit, so
that $F_m = C_{2m} + E_m$. These sequences count different families. The
recurrence for $E_m$ (Theorem 8.1) has the numbers $A_r$ on its right-hand
side, so no estimate for $F_m$ is needed first.

## Labelled orbit data (CNT-WEIGHT)

Every subgroup of $S_n$ is a subdirect product of its actions on its orbits.
If the orbit actions are conjugates of transitive groups $U$ of degrees
$k_U$, with $m_U$ orbits of type $U$, the number of ways to choose the
orbits and the actions on them is

$$\frac{n!}{\prod_U |N(U)|^{m_U}\, m_U!},$$

where $N(U)$ is the normalizer of $U$ in $S_{k_U}$ (Section 3.2). A subgroup
determines its orbits and its orbit actions, so these data are not
overcounted.

**Distinguishing an orbit.** For one orbit of type $U \le S_k$ and
$r = n - k$, the orbit and the action on it can be chosen in
$n!/(r!\,|N(U)|)$ ways. If $w_U(J)$ bounds the number of subgroups with a
given orbit, action $U$ on it, and action $J \le S_r$ on the other points
(by Goursat's lemma one may take $w_U(J) = \mathrm{sd}_J(U)$, the number of subdirect products of $U\times J$), then the normalized
number of subgroups with an orbit of type $U$ is at most

$$\frac{\Delta(n,r)}{|N(U)|}\cdot\frac{1}{L_r}\sum_{J \le S_r} w_U(J),
\qquad \Delta(n,r) = \frac{n!\,L_r}{r!\,L_n}.$$

Lemma 3.1 gives
$\log\Delta(n,r) \le -\lfloor k/2\rfloor r/4 - k^2/16 + O(k\log n)$.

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
$L_n(1 + O(2^{-cn}))$.

## Recurrence bounds (CNT-LIFT, CNT-GRAPH, CNT-FUSION)

A family of subgroups satisfies a *recurrence bound* if its normalized size
is at most $\eta(n) + \sum_{r<n} K(n,r) A_r$, with $\eta(n) = O(2^{-an^2})$
and $\sum_r K(n,r) = O(2^{-a'n})$. The tools are the following.

* **Lifts** (Lemma 5.2). For an extension $1 \to A \to Q \to B \to 1$ with
  $A$ elementary abelian, the lifts of an epimorphism $J \to B$ to $J \to Q$
  number at most $|A|\,|H^1(B,A)|\,p^{\mu(A)r/p}$. Here $\mu(A)$ is the largest
  socle multiplicity of a simple module in $A$, divided by its dimension over
  its endomorphism field.
* **Moments** (Lemma 5.3, Propositions 5.4 and 5.5). Homomorphisms from the
  same $J$ to groups with faithful actions of degree $v$ can be encoded, $q$
  at a time, as one subgroup of $S_{r+qv}$. Hence
  $\sum_J \mathrm{sd}_J(R)^q \le s_{r+qv}$.
* **Recurrence bounds from one orbit** (Theorems 5.6–5.9). Suppose that $U$ has even
  degree $k$, that $|\Epi(J, U/N)| \le D\,2^{\lambda r}\Phi(J)$ with
  $\sum_J \Phi(J)^q \le s_{r+qv}$, and that $g = k - v - 8\lambda > 0$
  (Theorem 5.6). Then the groups $J$ with $\Phi(J)$ below a threshold
  contribute an exponentially small multiple of $A_r$. The others contribute
  $2^{-\Omega(n^2)}$, by the moment bound and the Roney-Dougal–Tracey bound
  $s_n \le 2^{n^2/16 + O(n^{3/2})}$. The first-moment version,
  Proposition 5.7, also needs even $k$. Theorems 5.8 and 5.9 state their
  conditions with $\bar k = 2\lfloor k/2\rfloor$ in place of $k$, so they
  apply in odd degree as well. Theorem 5.9 handles actions of unbounded
  degree; its hypothesis on the total weight of the certificates of each
  degree is verified in Section S1.

## Assembly (ASM-MAIN, THM-MAIN)

Theorem 10.1 partitions the noncritical subgroups into four classes:

1. some orbit action is neither a 2-group nor $C_3$, $A_4$, $S_3$
   (Theorem 7.2);
2. otherwise, some orbit has action $C_3$ or $A_4$ (Theorem 9.1);
3. otherwise, there are more $S_3$ orbits and fixed points than a critical
   subgroup allows (Theorem 9.2);
4. the rest. Its normalized size is $E_m$ for $n = 2m$, and at most
   $u_m E_m + v_m E_{m-1}$ for $n = 2m+1$ (Proposition 9.3). Theorem 8.1
   bounds $E_m$ in terms of the $A_r$.

Adding the four recurrence bounds gives
$R_n \le \eta(n) + \sum_{r<n} K(n,r)A_r$ with exponentially small total mass.
An induction on $n$ (Section 10) shows that this recurrence forces $A_n$ to
be bounded, and then $R_n = O(2^{-cn})$. Together with Theorem 1.2 this
proves Theorems 1.1 and 1.3. No
bound on $A_n$ is used to prove the recurrence.

