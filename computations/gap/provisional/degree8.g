# PROVISIONAL. Finite check F1 of the supplement: every quotient of every
# transitive 2-group of degree 8 other than the critical action 8T22 has a
# chain of cost at most 6.  Run from the repository root:
#   gap -q computations/gap/provisional/degree8.g
Read("computations/gap/provisional/typical.g");
ok := true; count := 0; worst := infinity;
for idx in [1..NrTransitiveGroups(8)] do
  U := TransitiveGroup(8, idx);
  if not (IsPrimePowerInt(Size(U)) and Size(U) mod 2 = 0) or idx = 22 then continue; fi;
  count := count + 1;
  m := Minimum(List(ProvChainCosts(U, 8, rec()), x -> x[3]));
  Print("8T", idx, " min margin ", m, "\n");
  if m < 2 - 1.0e-9 then ok := false; fi;
od;
Print("groups checked: ", count, "\n");
if ok and count = 25 then Print("F1 PASS\n"); else Print("F1 FAIL\n"); fi;
QUIT;
