# PROVISIONAL. Producer for chief_factors.txt: for every primitive affine
# group L of degree 2, 3, 4, 5, 8, 9 or 16, its degree, TransitiveIdentification,
# order, the abelian chief factors [p, a] (order p^a) and the number of
# nonabelian chief factors.  Run from the repository root:
#   gap -q computations/gap/provisional/chief_factors.g > chief_factors.txt
for u in [2,3,4,5,8,9,16] do
  for i in [1..NrPrimitiveGroups(u)] do
    L := PrimitiveGroup(u, i);
    if ONanScottType(L) <> "1" then continue; fi;
    cs := ChiefSeries(L);
    fac := [];
    nonab := 0;
    for j in [1..Length(cs)-1] do
      o := Size(cs[j]) / Size(cs[j+1]);
      if IsAbelian(cs[j] / cs[j+1]) then
        Add(fac, [FactorsInt(o)[1], Length(FactorsInt(o))]);
      else
        nonab := nonab + 1;
      fi;
    od;
    Print(u, " ", TransitiveIdentification(L), " ", Size(L), " ", fac, " ", nonab, "\n");
  od;
od;
QUIT;
