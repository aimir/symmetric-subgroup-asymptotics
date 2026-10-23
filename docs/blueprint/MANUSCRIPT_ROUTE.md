# Reading guide

The manuscript has two parts: the [paper](../../paper/main.tex), about 30
pages, and a [supplement](../../paper/supplement.tex) with the case analyses.
The [proof map](README.md) summarizes how they fit together.

## A first reading

1. **Sections 1–2.** The result, the critical subgroups, and the strategy:
   distinguish one orbit, bound the ways to attach it, and close the
   resulting recurrence by induction (Lemma 2.1).
2. **Section 3.** Notation, the count of labelled orbit data, and the
   estimate for $\Delta(n,b)$ that makes long orbits expensive.
3. **Section 4.** The count of critical subgroups. It is self-contained and
   gives the lower bound.
4. **Section 5.** The transfer theorems. Theorem 5.6 is the model argument:
   split the groups $J$ on the remaining points into typical ones, which
   contribute an exponentially small multiple of $A_b$, and exceptional ones,
   which are rare by a moment bound.
5. **Section 10.** How the estimates combine into the recurrence for the
   noncritical subgroups.

## The three classes of orbits

Each class has a section in the paper, which states the result and explains
the method, and a part of the supplement with the details.

| Orbits | Paper | Supplement |
|---|---|---|
| Not a 2-group, and not $C_3$, $A_4$ or $S_3$ | Sections 6–7 | Part I: tools (S2–S4), primitive actions (S5, S6), affine blocks (S7, S8, S10), blocks of size three (S9), small numbers of blocks (S11–S13), subgroups with one $C_3$ orbit, or whose remaining violating orbits are all $C_3$ orbits (S14), the $C_4$ moment (S15) |
| 2-groups | Section 8 | Part II: attachments to critical products (S16, S17), section bounds for 2-groups (S18), proof of the recurrence (S19), reconstruction from quotients (S20), the joint count with the exceptional actions (S21, S22) |
| $C_3$, $A_4$, $S_3$ and fixed points | Section 9 | Part III: $S_3$ orbits (S23, S24), $A_4$ orbits (S25, S26) |

Propositions S12.11 and S12.13 bound all actions with six or eight blocks
of size two at once, so these cases need no search over the 182 and 527
actions. They still use finite data: the primitive groups of degree six,
and the 24 transitive groups of degree eight with the module data of Lemma
S11.6(iii). Section S12.5
states, without proof, further uniform bounds that only the Lean proof
uses.

Section S1 explains how the estimates for actions of growing degree are
summed. Appendix A of the paper describes the finite computations; the
[certificate inventory](../../certificates/README.md) lists the data and the
commands that check them.

## External inputs

The proof uses published results listed in
[provenance/LITERATURE.md](../../provenance/LITERATURE.md), most importantly
the bound $s_n \le 2^{n^2/16 + O(n^{3/2})}$ of Roney-Dougal and Tracey, the
Kovács–Praeger bound for abelian quotients of permutation groups, Tracey's
bounds for generators of submodules of permutation modules, and the
classifications of primitive groups of small degree (Roney-Dougal;
Roney-Dougal and Unger for affine groups of degree below 1000).
The Lean proof takes only seven published results as hypotheses;
[formal/README.md](../../formal/README.md#hypotheses-of-the-final-theorem) lists each
with its source. It proves the bound of Roney-Dougal and Tracey from one of
them, and does not use the classifications of small primitive groups. [ASSUMPTIONS.md](../../ASSUMPTIONS.md) states which parts
are proved, computed or assumed.
