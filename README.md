# Precise asymptotics for subgroups of the symmetric group

Mathematical statements, proof exposition, finite certificates and reproducible
computations for the number of subgroups of the symmetric group.

Read the [statement and normalization](SPEC.md),
[manuscript and local build instructions](paper/README.md),
[mathematical blueprint](docs/blueprint/README.md),
[external mathematical inputs](provenance/LITERATURE.md) and
[mathematical inputs and computational evidence](ASSUMPTIONS.md).

The [Lean proof](formal/README.md) proves every main result of the paper without
hypotheses. It proves Erdős problem 1162, in the statement of
formal-conjectures: the number of subgroups of the symmetric group of degree `n`
is asymptotic to `Erdos1162.erdos_1162.answer`. It also proves the targets T1,
T2 and T3 of the [statement](SPEC.md), that almost all subgroups are critical,
and that log_2(s_n) = n^2/16 + (7/8) n log_2(n) + O(n).

Almost all subgroups have all orbits of length at most 8, and some orbit of
length 8. For even `n` almost all are 2-groups, and for odd `n` almost all are
2-groups or have a nilpotent normal subgroup of index 2. Almost all subgroups
are 2-groups or semidirect products A_3 ⋊ P, where P is a 2-group and some
element of P inverts A_3, and these semidirect products are not nilpotent. For
odd `n` a subgroup is nilpotent with probability 6 (48n)^(-1/4) (1 + O(n^(-1/4))).
For even `n` almost all subgroups H are 2-groups of exponent 4 and nilpotency
class 2 whose derived subgroup, Frattini subgroup and center are equal. The
mean of d_2(H), the rank of the largest elementary abelian 2-group that is a
quotient of H, is n/4 + O(2^(-cn)), and the mean of log_2|Z(H)| is
n/8 + sqrt(n/12) - (48n)^(1/4)/8 - 2/3 + O(n^(-1/4)).

For a uniform random subgroup H of S_n, the mean of log_2|H| is
3n/8 + sqrt(n/12) - (48n)^(1/4)/8 + O(1), its variance is
sqrt(n/12) + O(n^(1/4)), and (log_2|H| - E[log_2|H|]) / (n/12)^(1/4) converges
in distribution to a standard normal variable. Explicit formulas give the mean
and the variance of |H| itself up to a factor 1 + O(n^(-1/4)), and
ln(Var(|H|)/E[|H|]^2) = (21/2 - 7 sqrt(2)) sqrt(n/12) + O(n^(1/4)).

An explicit formula gives the number of conjugacy classes of subgroups of S_n
up to a factor 1 + O(2^(-cn)). In particular, there are
2^(n^2/16 - (1/8) n log_2(n) + O(n)) of them. A subgroup in a uniform random
conjugacy class satisfies the analogues of the results above on a random
subgroup, with other constants.

The Lean proof is written in Lean 4.35.0, uses AxiomMath's formal proof of the
classification of finite simple groups as a pinned dependency, and depends on
the axioms `propext`, `Classical.choice`, and `Quot.sound` only.

## Contents

| Path | Content |
|---|---|
| paper/ | Manuscript sources, appendices, bibliography and figures. |
| formal/ | Lean 4.35.0 project with the [formal proof](formal/README.md). |
| certificates/ | Literal finite witnesses and data contracts. |
| computations/ | GAP/Python witness producers, independent checks and exact arithmetic. |
| scripts/ | Local build and reproduction commands. |
| docs/blueprint/ | Mathematical interfaces and their dependency structure. |
| provenance/ | Mathematical sources and certificate provenance. |

The [manuscript reading guide](docs/blueprint/MANUSCRIPT_ROUTE.md) follows the
complete argument through its local estimates, exhaustive partition and final
ordinary-target boundedness induction. The blueprint describes exact counting, the critical model, capacity and fusion,
the c=1 application, binary control, global assembly and analytic corollaries.
It supplies mathematical interfaces rather than a self-contained proof of the
main theorem.

The [finite package](certificates/README.md) contains the small-width binary
menu, carrier profiles, nonbinary degree-16 witnesses, primitive/rank inputs,
count-twelve and count-sixteen pair-top certificates, constructive four- and
six-block classifications, two-affine-nine-block witnesses, and zero-ternary
induced-frame certificates. It retains
literal actions, normal kernels, original weights and actual quotient maps.
Other computations check
shared-C3 moments, inverse-complement incidence, proper-subdirect transport
and exact critical coefficients. Run the [documented local commands](computations/README.md)
from this tree with the stated dependencies; no research-workspace files are
runtime inputs.

The binary menu couples literal witness checks to two mathematical closure
arguments establishing coverage at degrees 2, 4, 8 and 16. The local chart
fixtures have a narrower scope. These computations do not establish the
general asymptotic theorem or formal verification. A benchmark value produced
by the coefficient program is not an actual subgroup count.
