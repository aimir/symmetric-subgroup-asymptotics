# The exceptional actions: masters, maps and inequalities

These files contain the finite data for the joint count of Sections S20 and
S21. They are separate from the list of transitive 2-groups of degree at most 16
([binary_menu.md](binary_menu.md)), which stops at the twelve exceptional
actions.

## The exceptional actions and the maps from masters

The twelve exceptional actions are

    8T18, 8T26, 8T27, 8T28, 8T29, 8T31, 8T35,
    16T1082, 16T1083, 16T1084, 16T1332, 16T1547.

Their generators and the orders of their normalizers in the symmetric group are
in [`base_alphabet.json`](../data/base_alphabet.json). The TransGrp labels only
name the actions: the checker builds the groups from the permutations and makes
no library query. A different alphabet given on the command line must have the
same action names, roles and normalizer orders, and each of its actions must be
conjugate to the committed one. Every permutation is checked against its degree
before GAP reads it.

The masters are `8T26`, `8T27`, `8T35` and the five actions of degree 16.
[`carrier_master_maps.json`](../data/carrier_master_maps.json) gives seven
epimorphisms, one onto each exceptional action of degree eight:

    8T26 -> 8T26,
    8T27 -> 8T27, 8T28,
    8T35 -> 8T18, 8T29, 8T31, 8T35.

Each record gives the source and target, the images of the source generators
in the order of the alphabet file, generators of the kernel and its order.
Source and target both have degree eight. The factors of degree sixteen and the
critical factors are left unchanged. Taking the full preimage under the product
of these maps keeps all correlations between the factors. The weight of each
exceptional action is the order of its own normalizer, not that of its master.

The GAP checker verifies that each map is a homomorphism with the stated image
and kernel. It also tests proper subgroups of the product with an extra factor
$C_2$, checking that each is recovered from its image and that both projections
are onto. These tests illustrate the lemma on full preimages but do not replace
its proof for any number of factors. The checker verifies the exact pairs of
source and target: the identity map on another action cannot replace the map
from the specified master.

## All normal subgroups of the masters

[`carrier_normals.jsonl.gz`](../data/carrier_normals.jsonl.gz) has eight JSON
records, one for each master:

| Master | Number of normal subgroups |
|---|---:|
| 8T26 | 27 |
| 8T27 | 13 |
| 8T35 | 28 |
| 16T1082 | 2,911 |
| 16T1083 | 2,911 |
| 16T1084 | 2,911 |
| 16T1332 | 2,292 |
| 16T1547 | 2,915 |
| Total | 14,008 |

Each record has `schema_version`, `action_id` and `normals`. Each entry of
`normals` contains

* `normal_generators`: permutations of the degree of the master;
* `order`: the order of the subgroup $N$ they generate;
* `row`: the six integers `(k,n,m,a2,c,g)` defined below;
* `children`: the sorted indices, without repetition and starting at **one**,
  of entries of the same list.

Let $U$ be the master. Put

    R_N = N^2[N,U],
    k   = log_2 |N/R_N| = d_U(N),       n = log_2 |N|,
    m   = max { d_U(M) : M normal in U, M <= N ∩ U' },
    a2  = d_U(R_N),                     Q = U/N.

If $Q$ is abelian, `(c,g)=(log_2|Q|,0)`; otherwise
`(c,g)=(log_2|Z(Q)|,log_2|Q'|)`. Abelian quotients that are not elementary,
such as the quotients $C_4$ and $C_4\times C_2$ of `8T27`, use the first rule.
This is the row of $N$ in the sense of Section S20.

The checker recomputes every entry. For the five masters of degree sixteen it
also checks $\Phi(U)=U'$ and `a2<=m`, so the numerical reduction may replace
`a2` by `m` for them. It does not do so for `8T27`, which has normal subgroups
with `a2>m`.

### Completeness of the lists

The `children` of $N$ are exactly the preimages of the subgroups of order two
of $Z(U/N)$. The checker lists the elements of this centre, forms every
extension of order two and finds it in the list. It checks that each edge
doubles the order, that the trivial subgroup occurs once, that no subgroup
occurs twice, and that every entry can be reached from the trivial subgroup.

This proves the lists complete. If $M/N$ is a nontrivial normal subgroup of the
2-group $U/N$, it meets the centre and so contains a central element of order
two; by induction every normal subgroup of $U$ is reached. The check uses
neither `NormalSubgroups` nor a group library; the producer may use
`NormalSubgroups` to find the list.

## The numerical reduction

[`carrier_transitions.json`](../data/carrier_transitions.json) contains the
multiplicities of the rows, the grouping of the 52 rows of degree sixteen into
12 classes, the 29 rows of degree eight, the reduction from 41 rows to the six
colours of Section S20, and the positive semidefinite parts of the two final
certificates. A rational number is written `[numerator,positive_denominator]`.

For a row $r$, put

    h_r(x,y) = max { x δ + y ε : 0 <= δ <= k, 0 <= ε <= m, δ + ε <= n }.

The maximum is attained at a vertex of this polygon, which has integer
vertices. The coefficient of a pair of rows is the larger of the two values
obtained by taking them in either order, divided by the scales, which are one for
degree eight and two for degree sixteen; the coefficients of a single row are
$k_r/s_r$ and $q_r/s_r$. The checker verifies every column of the reduction
from 52 rows to 12, for both kinds of coefficient. It then checks that each of the 41 rows is dominated, in the pair
coefficients, in $k$ and in `q=max(m,a2)`, before merging the identical rows
of the whole groups `X` and `P`. The six-by-six matrix $B$ of Section S20 is
the matrix of pair coefficients of the six colour representatives divided by
16, and the vectors $\alpha$ and $\beta$ are their single-row coefficients
divided by 4. These factors match the masses $p_i$ of Section S20, which are four
times the weights, so that $\sum_ip_i=4T$.

For nonnegative masses $p_i$ of the colours, a critical rank $R$, and integers
$0\le j\le R$, $0\le\ell\le R/2$, the quadratic expression is

    E = ell(R/2-ell) + (j-ell)(R-j) + (1/2) p^T B p
        + sum_i p_i [ell(alpha_i+beta_i) + alpha_i max(j-2ell,0)].

The checker writes the difference between the bound below and $E$ as a
quadratic form on each of the two regions $j\ge2\ell$ and $j\le2\ell$, and
checks that 5248 times it is a positive semidefinite rational matrix plus a
matrix with nonnegative entries. Positive semidefiniteness is proved by exact
symmetric elimination, not by computing eigenvalues. Hence, with
$\sum p_i=4T$,

    E <= (R+4T)^2/4 - (25/82)RT - (29/164)T^2.

The checker also verifies the sums of the weights of the exceptional actions,
$3/64$ and $65/688128$. Factorials for repeated factors are handled by the
exponential formula in the paper, not by changing the weights.

## Scope

The bound for the rank of a transition, the reconstruction of Section S19, the
formula for attaching critical orbits, the bound for epimorphisms and the
iteration of the recurrence are lemmas of the paper. These data supply and check
their finite inputs and the two inequalities above. They do not prove those
lemmas by testing finitely many groups, and they do not prove the joint count
without its analytic argument.

See the [instructions](../../computations/gap/CARRIER_CHECKS.md).
