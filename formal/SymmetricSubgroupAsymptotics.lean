import SymmetricSubgroupAsymptotics.Erdos1162

/-!
# The number of subgroups of the symmetric group

`SymmetricSubgroupAsymptotics.Erdos1162` proves the main theorems from the classification of finite
simple groups, stated as `TauCeti.ClassificationStatement`: the asymptotic formula T1 for the
number of subgroups of `S_n`, and its consequences, among them Erdős problem 1162
(`SymmetricSubgroupAsymptotics.AxiomCFSGConditional.erdos_1162_of_cfsg_alone`).

The theorems without hypotheses, among them `SymmetricSubgroupAsymptotics.erdos_1162`, are in
`SymmetricSubgroupAsymptotics.Erdos1162Unconditional`. It is not imported here, because it imports
AxiomMath's proof of the classification, `Comparator.Solution`, and with it all of AxiomMath.
-/
