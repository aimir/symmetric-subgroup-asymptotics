# PROVISIONAL. Cross-check of the proposition "class 2 splits" of the
# supplement: in several products of orbit actions S3, D8, C4, C2 (left) and
# C3, A4 (right), every subgroup projecting onto every factor is the direct
# product of its two projections.  The controls C2 | S3 and D8 | C4 must find
# nonsplit subgroups.  Run from the repository root:
#   gap -q computations/gap/provisional/class_two_split.g

# For P = (2-group / S3 orbit actions) x (C3 / A4 orbit actions), check that every
# subgroup H projecting onto each orbit factor equals proj_left(H) x proj_right(H).
SplitTest := function(left, right)
  local all, P, emb, nl, orbits, cnt, bad, H, pl, pr, L, Rr, ok, i, offs, gens;
  all := Concatenation(left, right);
  P := DirectProduct(all);
  nl := Length(left);
  L := Group(Concatenation(List([1..nl], i -> List(GeneratorsOfGroup(all[i]), g -> Image(Embedding(P, i), g)))));
  Rr := Group(Concatenation(List([nl+1..Length(all)], i -> List(GeneratorsOfGroup(all[i]), g -> Image(Embedding(P, i), g)))));
  cnt := 0; bad := 0;
  for H in List(ConjugacyClassesSubgroups(P), Representative) do
    if ForAll([1..Length(all)], i -> Size(Image(Projection(P, i), H)) = Size(all[i])) then
      cnt := cnt + 1;
      pl := Size(Intersection(H, L)) * Size(Intersection(H, Rr));
      if pl <> Size(H) then bad := bad + 1; fi;
    fi;
  od;
  return [cnt, bad];
end;
S3 := SymmetricGroup(3); A4 := AlternatingGroup(4); C3 := CyclicGroup(IsPermGroup, 3);
D8 := TransitiveGroup(4, 3); C4 := TransitiveGroup(4, 1); C2 := CyclicGroup(IsPermGroup, 2);
for t in [ [[S3], [A4]], [[S3, S3], [A4]], [[S3, S3], [C3, A4]], [[D8, S3], [A4]],
           [[C4, S3], [C3, C3]], [[S3, S3, C2], [A4, C3]], [[D8], [A4, A4]], [[S3, S3], [A4, A4]] ] do
  Print(List(t, x -> List(x, StructureDescription)), " subdirect classes, non-products: ", SplitTest(t[1], t[2]), "\n");
od;
Print("control C2 | S3: ", SplitTest([C2], [S3]), "\n");
Print("control D8 | C4: ", SplitTest([D8], [C4]), "\n");
QUIT;
