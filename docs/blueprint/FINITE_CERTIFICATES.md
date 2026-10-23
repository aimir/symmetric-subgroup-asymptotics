# Finite certificates and their scope

This page explains what the finite computations for 2-groups of degree at most
16 establish, and what they leave to the paper. The datasets themselves are
described in [certificates/README.md](../../certificates/README.md).

## What Lemma S18.7 claims

Lemma S18.7 is a statement about every transitive 2-group $U\le S_w$ with
$w\in\{2,4,8,16\}$ outside the list $\mathcal A$ of Section 8, and every normal
subgroup $N$ of $U$. For each such pair one of the following holds, with
$Q=U/N$:

1. there are a system of blocks of size two, with kernel $K$, and a subspace
   $C\le(KN/N)^B$, where $B=U/(KN)$, such that
   $v_B+2\dim C+4\dim((KN/N)/C)^B<w$, with $v_B$ the degree of a permutation
   group mapping onto $B$;
2. $Q$ has a faithful permutation representation of degree $v<w$;
3. $z=\dim\Omega_1Z(Q)$ satisfies $38^{8z}<2^w25^{8z}$;
4. there are a subdirect product $P$ of actions in $\mathcal A$, of total degree
   $w$, and an epimorphism $P\to Q$, such that at least a quarter of the points
   of $P$ lie in noncritical orbits.

Each alternative is a certificate in the sense of the supplement: it verifies
the hypotheses of one of the transfer theorems. The lemma is used in the proof
of Theorem 8.1 for the 2-group orbits of length at most 16.

The claim has several parts, which are established differently.

| Part | Established by |
|---|---|
| Each recorded certificate satisfies its alternative | The checker, for each record |
| Every transitive 2-group of these degrees occurs in the list, and so does every normal subgroup of each one outside $\mathcal A$ | Lemma S18.5, together with the checker's verification of two closure properties |
| Each alternative gives a transfer estimate | The transfer theorems of Section 5 and the arguments of Sections S15–S20 |
| The four maps of alternative 4 recover subgroups with their correlations | Section S19 |

An action is specified by its permutations, not by its degree or its
isomorphism type: two actions of the same abstract group are different actions
if they are not conjugate in $S_w$. The four critical actions and the regular
action of $C_4$ belong to $\mathcal A$, so they need no certificate; the 2-groups
of degree 2 and 4 are $C_2$, $C_4$, $V_4$ and $D_8$.

## Completeness

Lemma S18.5 proves that it suffices to check two closure properties. A Sylow
2-subgroup of $S_w$ is an iterated wreath product, and every transitive
2-group of degree $w$ is conjugate to a subgroup of it. A 2-group has a chain of
subgroups of index two down to any subgroup, and the overgroups of a transitive
subgroup are transitive. So a list that contains the Sylow subgroup and is
closed under transitive subgroups of index two, up to conjugacy, contains every
transitive 2-group. Similarly, if $N<L$ are normal in $U$, then $L/N$ meets the
centre of $U/N$ in a subgroup of order two, whose preimage is a normal subgroup
between $N$ and $L$ of index two over $N$. So a list of normal subgroups that
contains the trivial subgroup and is closed under these extensions contains all
of them.

The checker ([`finite_menu.py`](../../computations/gap/finite_menu.py)) verifies
both properties for the data, recomputes the normalizer of every action in the
symmetric group, and checks that the 17 actions of $\mathcal A$ are those in
[`base_alphabet.json`](../../certificates/data/base_alphabet.json). It uses
neither the TransGrp library nor GAP's `NormalSubgroups`. See the
[schema](../../certificates/schema/binary_menu.md).

    python3 computations/gap/finite_menu.py verify

## The four pairs that need alternative 4

Alternative 4 is needed for four pairs: $U=$ `8T16`, `8T20`, `8T21` with
$|N|=2$ and $P=$ `8T27`, and $U=$ `16T1086` with $|N|=4$ and $P$ a proper
subgroup of $C_4\times D_8^3$ of order 256. The data record the maps
$\alpha\colon U\to Q$ and $\beta\colon P\to Q$, their kernels, and the degrees.
The GAP checker
([`run_local_checks.py`](../../computations/gap/run_local_checks.py)) verifies
that each map is a homomorphism onto $Q$ with the recorded kernel, computes the
orders, transitivity and orbits, and uses GAP's `NormalSubgroups` to check that
the relevant normal subgroup of order 2 or 4 is unique. That last check is
about these four groups only. The map for degree 16 also has an independent
checker in standard-library Python.

For degree 16, $P$ is the subgroup of order 256 itself, not the whole product
of order 2048, whose relations between the factors are different. The checker
tests one subgroup of $P\times C_2$ and recovers it from its image. For degree
8 the quotients are written in their regular representation of degree 16 so
that the maps can be given by permutations; these sixteen points are not points
of $P$, which has degree eight. The controls check all 32 automorphisms of each
quotient, giving 96 subgroups with an additional factor. These finite checks
illustrate Section S19; they do not prove its weighted estimate.

A separate GAP test,
[`verify_shared_source_moment.g`](../../computations/gap/verify_shared_source_moment.g),
counts the subgroups for the map $A_4\to C_3$ over the groups $C_3$ and $C_3^2$,
enumerating subgroups before choosing graphs. It gives the records
`[[2,4,0,4],[8,64,48,80]]`, whose columns are explained in the
[GAP instructions](../../computations/gap/README.md). It is a regression test
of small cases, not a proof of any statement of the paper.

## The exceptional actions

The twelve exceptional actions belong to $\mathcal A$, so Lemma S18.7 says
nothing about them; they are handled by the joint count of Section S20. Its
data list all 14,008 normal subgroups of the eight masters, with their rows,
complete by closure under central extensions of order two, and seven
epimorphisms from masters onto the exceptional actions of degree eight, which
keep the normalizer of each exceptional action. A rational checker verifies the
reduction of Section S21 and the two certificates for the quadratic inequality.
The general lemmas of Section S20 (the bound for the rank of a transition, the
reconstruction of Section S19 and the attachment to critical orbits) are proved
in the paper. See the
[schema](../../certificates/schema/carrier_transitions.md).

## The Lean proof

The Lean proof has its own versions of these checks. `BinaryCoverage` proves
that the two closure properties imply completeness, and the classification of
the transitive 2-groups of degree eight and the four maps of alternative 4
(`BinaryExceptionalCarriers`) are proved in Lean. The Lean proof does not read
the files in `certificates/`, and the result of a GAP run is not a hypothesis of
any Lean theorem. See [formal/README.md](../../formal/README.md#finite-certificates).

## What the finite evidence does not show

* A set of elements normalizing a group shows that they lie in its normalizer,
  not what the normalizer's order is. The weights $1/|N(U)|$ need the exact
  order, which is recomputed for every action.
* A numerical bound for the subspace in alternative 1 does not by itself bound
  the number of lifts of homomorphisms. That bound is proved in the paper and
  depends also on the quotient and on the annihilator of the extension class.
* The finite checks of the reconstruction do not bound the number of
  subgroups with a given image; that is part of the weighted estimate of
  Section S20, which is applied after the subgroups with few noncritical points
  have been treated (Section S16).

None of these checks proves the weighted bound for 2-group orbits of length at
most 16, the bound for longer orbits, or the main theorem by itself.
