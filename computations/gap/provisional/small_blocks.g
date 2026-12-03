# PROVISIONAL. Finite check F2 of the supplement.  For the transitive actions
# U that are not 2-groups, with local action L on ell blocks where (L, ell) is
# (C2,4), (S3,2), (S3,3), (S3,6), (A4,2), (S4,2), (S4,3), (S4,4), (S4,6) or
# (AGL(2,3),2), every quotient U/N has a chain of cost below kbar (tops may be
# faithful permutation representations), or satisfies part (i) or (ii) of the
# lemma "two bounds for epimorphisms" with cost below kbar.
# Run from the repository root:
#   gap -q computations/gap/provisional/small_blocks.g
Read("computations/gap/provisional/typical.g");
# local actions by [degree, TransitiveIdentification]
targets := [ [[2,1],4], [[3,2],2], [[3,2],3], [[3,2],6], [[4,4],2],
             [[4,5],2], [[4,5],3], [[4,5],4], [[4,5],6], [[9,26],2] ];
ok := true; count := 0; viaLemma := 0;
for k in Set(List(targets, t -> t[1][1] * t[2])) do
  for idx in [1..NrTransitiveGroups(k)] do
    U := TransitiveGroup(k, idx);
    if IsPrimePowerInt(Size(U)) and Size(U) mod 2 = 0 then continue; fi;
    d := ProvLocalData(U, k);
    if d = fail then continue; fi;
    key := [[d.u, TransitiveIdentification(d.L)], d.ell];
    if not key in targets then continue; fi;
    count := count + 1;
    kbar := k - (k mod 2);
    for x in ProvChainCosts(U, k, rec(faithful := true)) do
      if x[3] <= 1.0e-9 then
        Q := Image(IsomorphismPermGroup(U / x[4]));
        cost := ProvCyclicDualCost(Q);
        if cost = fail or cost >= Float(kbar) then
          ok := false;
          Print("FAIL ", k, "T", idx, " |N| = ", x[1], "\n");
        else
          viaLemma := viaLemma + 1;
          Print(k, "T", idx, " |N| = ", x[1], ": lemma, cost ", cost, ", ",
                StructureDescription(Q), "\n");
        fi;
      fi;
    od;
  od;
od;
Print("actions checked: ", count, ", quotients by the lemma: ", viaLemma, "\n");
if ok then Print("F2 PASS\n"); else Print("F2 FAIL\n"); fi;
QUIT;
