# Invariants of the exceptional actions, and the critical quadratic forms

## Invariants of the exceptional actions

[`carrier_socket.json`](../data/carrier_socket.json) records invariants of the
twelve exceptional actions, which are needed when a group is attached to
critical orbits and orbits with action $C_4$ (Sections S15 and S20). Each
action is identified with the corresponding action of
[`base_alphabet.json`](../data/base_alphabet.json). For a finite 2-group $G$
put

    Phi = G^2[G,G],   Psi = Phi^2[Phi,G],
    d   = log_2 |G/Phi|,   tau = log_2 |Phi/Psi|,
    ell = the number of invariant factors of G/G' divisible by four.

So $\ell$ is the dimension of the space of homomorphisms $G\to C_2$ that lift
to $C_4$, which is the kernel of the Bockstein map
$H^1(G,\mathbb F_2)\to H^2(G,\mathbb F_2)$. The data give $d$, $\ell$, $\tau$,
the abelianization, the weight (degree divided by 8) and the order of the
normalizer in the symmetric group. The checker recomputes every field from the
permutations, without a library query, and verifies

    d + ell <= 3 wt,   tau <= 2 wt,   4d + 5 ell >= 10 wt.

It also computes $\ell$ by counting homomorphisms to $C_4$. For example `8T27`
and `8T28` have $\ell=1$; replacing this by zero fails the check. Pairs of
actions that are isomorphic as groups but not conjugate are kept apart, with
their own normalizers.

For homomorphisms from a group $A$ to $C_2$, given as rows, the checker forms
the pullback $H$ of $A$ and $C_4^e$ over $C_2^e$. Writing $q$ for the rank of
the rows, $h$ for the dimension of their intersection with the space of
homomorphisms that lift to $C_4$, and $q'=q-h$, it checks

    d(H) = d(A) + e - q',   tau(H) <= tau(A) + q',

and the corresponding sequence of the subgroups $\Phi$ and $\Psi$. There are 52
such pullbacks, covering all twelve exceptional actions, dependent rows and rows
from products of factors. Twenty further checks with pairs of orbits with
action $C_4$ separate a first graph of order four from later dependent pairs of
order eight. These checks do not replace the general cohomological proof or the
real inequality that the paper derives.

## The critical quadratic forms

[`verify_critical_quadratic.py`](../../computations/python/verify_critical_quadratic.py)
enumerates the invertible matrices over $\mathbb F_2$ of sizes 2 and 4 and keeps
those preserving $q(x)=x_1x_2$, respectively $q(x)=x_1x_2+x_3x_4$. The groups
of isometries have orders 2 and 72, and the second form has ten zeros. This is
the constant 72 of Lemma 4.3. The critical actions and their normalizers are
checked with the list $\mathcal A$; this computation is a calculation with
quadratic forms, not a classification of permutation actions.

## Commands

```sh
python3 computations/gap/run_carrier_socket.py
python3 computations/python/verify_critical_quadratic.py
```

Both use only files in the repository. The GAP command accepts `--gap-command`
and `--timeout`, and rejects GAP errors and missing verdicts.
