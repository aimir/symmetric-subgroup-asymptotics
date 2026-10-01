# The number of subgroups of the symmetric group

This repository contains a proof, checked in Lean, of an asymptotic formula
for $s_n$, the number of subgroups of the symmetric group $S_n$. The formula
is accurate up to a relative error that decays exponentially in $n$.
Conjugate subgroups count separately, so $s_n$ is [OEIS A005432](https://oeis.org/A005432):
$1, 2, 6, 30, 156, 1455, \dots$

## Main result

Let $m=\lfloor n/2\rfloor$. Let

$$G_m=\sum_{k=0}^{m}\binom{m}{k}_{2}$$

be the number of subspaces of $\mathbb F_2^m$, where $\binom{m}{k}_2$ is a
Gaussian binomial coefficient (the Galois numbers,
[OEIS A006116](https://oeis.org/A006116)). Define rational numbers $c_j$ by

$$\sum_{j\ge 0}c_j x^j=\exp\Bigl(\frac{x}{2}+\frac{x^2}{6}+\frac{x^4}{384}\Bigr),
\qquad c_{-1}=0.$$

**Theorem.** There is a constant $c>0$ such that

$$s_n=n!\,G_m\Bigl(c_m+\frac{n-2m}{6}\,c_{m-1}\Bigr)\bigl(1+O(2^{-cn})\bigr).$$

The main term counts a specific family of subgroups. Each of its orbits is
one of four transitive actions of a 2-group:

| Action | Degree | Number of copies on a fixed set of that size |
|---|---|---|
| $C_2$ | 2 | 1 |
| $V_4$, regular | 4 | 1 |
| $D_8$, natural | 4 | 3 |
| extraspecial $2^{1+4}_+$ | 8 | 105 |

When $n$ is odd there is also one fixed point or one orbit on which the group
acts as $S_3$.

Dividing each copy count by the factorial of its degree gives the
coefficients $\tfrac12$, $\tfrac{4}{24}=\tfrac16$ and $\tfrac{105}{8!}=\tfrac1{384}$.
These are the coefficients in the exponent, so $n!\,c_m$ counts the ways to
cover $n$ points by orbits of these types.

Each such action has an elementary abelian quotient. Together the orbits
contribute a quotient of rank $m$, and the subgroups that project onto every
orbit correspond, up to an exponentially small error, to the subspaces of
$\mathbb F_2^m$. This gives the factor $G_m$. Every other subgroup of $S_n$
contributes a proportion $O(2^{-cn})$ of the total.

**Elementary form.** Let $\varepsilon=n-2m$ and $\varphi=\prod_{k\ge1}(1-2^{-k})$. Set

$$\kappa_0=\varphi^{-1}\sum_{j\in\mathbb Z}2^{-j^2},\qquad
\kappa_1=\varphi^{-1}\sum_{j\in\mathbb Z}2^{-j(j-1)}.$$

Then

$$s_n=C_{n\bmod 4}\;n^{3\varepsilon/8}\;2^{n^2/16}
\Bigl(\frac{n^7}{48\cdot2^{\varepsilon}e^7}\Bigr)^{n/8}
\exp\Bigl(2\sqrt{n/3}+\tfrac12(48n)^{1/4}\Bigr)\bigl(1+O(n^{-1/4})\bigr),$$

where the four constants are

$$C_0=\frac{\kappa_0}{e^{4/3}\sqrt2},\qquad
C_2=\frac{\kappa_1}{e^{4/3}2^{3/4}},\qquad
C_1=\frac{48^{3/8}\kappa_0}{6e^{4/3}2^{7/16}},\qquad
C_3=\frac{48^{3/8}\kappa_1}{6e^{4/3}2^{11/16}}.$$

The manuscript also gives the first correction term and a saddle-point
formula with relative error $O(1/n)$. [SPEC.md](SPEC.md) states all three
results precisely.

**Background.** Pyber (1993) conjectured that $\log_2 s_n=n^2/16+o(n^2)$.
Roney-Dougal and Tracey (2025) proved that
$2^{n^2/16+\alpha n\log n}\le s_n\le 2^{n^2/16+\beta n^{3/2}}$. The theorem
above determines $s_n$ itself, not only its logarithm.

The convergence is slow at small $n$: $s_n$ is about twice the main term at
$n=14$, the largest value in OEIS A005432.

## Status

The proof is written up in [paper/](paper/README.md) as a paper and a
supplement.

The Lean 4 project in [formal/](formal/README.md) proves the theorem, the
elementary formula and the saddle-point formula (the three statements in
[SPEC.md](SPEC.md)). It assumes 50 published results, which the final Lean
theorem takes as explicit hypotheses instead of proving them. They include
the bounds of Roney-Dougal and Tracey, Tracey's bounds for generators of
permutation modules, and the classifications of primitive and transitive
groups of small degree;
[formal/README.md](formal/README.md#explicit-input-boundary) lists each with
its source. Apart from these hypotheses the final theorem uses only Lean's
standard axioms (`propext`, `Classical.choice` and `Quot.sound`). All 5,872
modules it imports were checked against their sources on 20 October 2026.

[ASSUMPTIONS.md](ASSUMPTIONS.md) records what is proved, computed or
assumed, and [provenance/LITERATURE.md](provenance/LITERATURE.md) gives the
exact statements and page references of the published results.

## Repository layout

| Path | Contents |
|---|---|
| [paper/](paper/README.md) | LaTeX manuscript, bibliography and build instructions. |
| [docs/blueprint/](docs/blueprint/README.md) | Outline of the proof and its dependencies. |
| [certificates/](certificates/README.md) | Data for the finite computations, with a description of what each dataset covers. |
| [computations/](computations/README.md) | GAP and Python programs that generate and check the certificates. |
| [formal/](formal/README.md) | Lean 4 proof, and the list of published results it assumes. |
| [provenance/](provenance/LITERATURE.md) | Published results used in the proof, with exact statements and page references. |
| [scripts/](scripts/) | Build and reproduction commands. |
