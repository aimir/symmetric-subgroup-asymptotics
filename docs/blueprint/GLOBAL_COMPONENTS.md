# Small orbits, attachments and summation

References are to the [paper](../../paper/main.tex) and its
[supplement](../../paper/supplement.tex). Notation is as in the
[proof map](README.md). The [dependency specification](../../provenance/claims.json)
records the declared inputs of each component.

## Orbits with action $C_3$ or $A_4$ (Theorem 9.1)

Let $t$ be the number of orbits with action $A_4$ and $c$ the number with
action $C_3$.

* **Many $A_4$ orbits** (Theorem S25.1). The number of subgroups of
  $S_b \times C_3^c \times A_4^t$ that project onto every factor $C_3$ and $A_4$,
  and whose image in $S_b$ has no $C_3$ or $A_4$ orbit, is at most
  $2^{n^2/16 - 43t^2/450 + O(b^{3/2} + t + \log(c+2))}$, with $n = b + 3c + 4t$.
  For $t \ge n/1000$ this is $2^{-\Omega(n^2)}$ times $L_n$.
* **Few $A_4$ orbits** (Theorem S26.1). The orbits with action $C_3$ are
  removed first, using the number of characters $J \to C_3$, which is
  controlled by the relative $3$-ranks of the orbit actions. Then one $A_4$
  orbit is removed, using the lifts of $J \to C_3$ to $J \to A_4$. Groups $J$
  with many such lifts are rare by a moment bound. The theorem requires
  every other orbit action $U$ to satisfy $h_{3,U}(N) \le 3\deg(U)/20$ for
  all $N \lhd U$. This holds with $h_{3,U}(N) = 0$ for 2-groups and for
  $S_3$.

## Orbits with action $S_3$, and fixed points (Theorem 9.2, Proposition 9.3)

A subgroup whose orbits are 2-group orbits, $g$ orbits with action $S_3$ and
$f$ fixed points has a 2-group image $B$ after the $C_3$ parts are removed,
and each $S_3$ orbit gives a nonzero character of $B$.

* **Collapse** (Proposition S24.1). Replace the $S_3$ orbits with equal
  characters by one orbit of length two, and delete the fixed points. This
  gives a 2-group on fewer points. The subgroups with a given image are
  counted exactly: for $a$ orbits with the same character, they correspond to
  the subspaces of $\mathbb F_3^a$ projecting onto every coordinate, each with
  a cocycle fibre.
* **Coefficients** (Theorem S24.2). When $g + f$ exceeds the one odd orbit
  allowed in a critical subgroup, the resulting coefficients sum to at most
  $2^{-\lfloor n/2 \rfloor/10}$.
* **Odd degree** (Proposition 9.3). With exactly one fixed point or $S_3$
  orbit, the count reduces to $E_k$ and to the number of orbits of length two
  in the groups counted by $E_k$. The latter is bounded in
  Proposition S23.1. Four orbits of length two with independent characters
  can be merged into one orbit with action $2^{1+4}_+$, and two orbits with
  equal characters into one.

## Attachments to critical products (Sections S16 and S17)

For a product $D$ of critical actions and a group $T$, let $N_D(T)$ be the
number of subgroups of $D \times T$ projecting onto $T$ and onto every factor
of $D$.

* $N_D(T) = N_D(T/O^2(T))$ (Lemma S16.1). Proposition S16.3 gives an exact
  formula in terms of subspaces and central extensions.
* If $\tau = 0$, where $\tau$ is the dimension of the kernel of
  $H^2(T/T'T^2, \mathbb F_2) \to H^2(T, \mathbb F_2)$, then
  $N_D(T) \le C (r+2)^k X_r(d_2(T))$ with
  $X_r(d) = \sum_j \binom{r}{j}_2 2^{dj}$ (Proposition S16.4).
* Subgroups whose noncritical orbits cover at most $(2-\varepsilon)\sqrt{m}$
  of their points, where $m$ is the number of points on critical orbits,
  are an exponentially small fraction of $L_n$ (Theorem S17.2).

These estimates are used in the joint count of Theorem S21.15.

## Summing over actions of growing degree (Section S1)

Theorem 5.9 needs, for each degree $w$, a bound
$\sum_\sigma D_\sigma(n-w)/|N(U_\sigma)| \le 2^{\gamma w n}$ for every
$\gamma > 0$, where the sum runs over the certificates $\sigma$ of degree $w$.
Lemmas S1.1 and S1.2 reduce this to a bound for the number of certificates
and for each constant $D_\sigma$. Proposition S1.4 shows how certificates from
an earlier case and certificates from the section bound are combined.
The subgroups are assigned to the first applicable case of a fixed ordered
list, so the families are disjoint. Before the sum, Theorems S14.5 and S14.6
remove the subgroups with exactly one $C_3$ orbit and those whose remaining
violating orbits all have length three, so the sum starts at degree four.
