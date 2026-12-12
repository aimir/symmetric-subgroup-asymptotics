# Witness producer only. GAP/MeatAxe output is independently checked by
# verify_module.py; no MeatAxe verdict is an accepted certificate premise.
# Root owns all GAP execution. This file does not run a job when read.

FCModuleIntMatrix := function(mat)
  return List(mat, row -> List(row, IntFFE));
end;

# A basis of actual generator words for the image algebra. Node zero is I;
# each [parent,generator] uses zero-based indices and right multiplication.
FCModuleAlgebraWords := function(p, mats, expected)
  local F, d, elements, words, span, cursor, i, candidate;
  F := GF(p); d := Length(mats[1]);
  elements := [IdentityMat(d,F)]; words := [];
  span := MutableBasis(F, [Concatenation(elements[1])]);
  cursor := 1;
  while cursor <= Length(elements) and Length(elements) < expected do
    for i in [1..Length(mats)] do
      candidate := elements[cursor] * mats[i];
      if CloseMutableBasis(span, Concatenation(candidate)) then
        Add(elements, candidate);
        Add(words, [cursor-1,i-1]);
        if Length(elements) = expected then break; fi;
      fi;
    od;
    cursor := cursor + 1;
  od;
  if Length(elements) <> expected then
    Error("Module certificate: image algebra did not reach expected dimension");
  fi;
  return words;
end;

FCModuleSimpleWitness := function(p, mats)
  local F, d, M, ends, e, witness, z, poly, found, candidate,
        attempt, coeff, rem, j, maxattempts;
  F := GF(p); d := Length(mats[1]);
  M := GModuleByMats(mats, d, F);
  ends := MTX.BasisModuleHomomorphisms(M,M);
  e := Length(ends);
  if e = 0 or d mod e <> 0 then
    Error("Module certificate: proposed simple factor has invalid end field");
  fi;
  witness := rec(field_degree := e);
  if e > 1 then
    found := false;
    # First try each endomorphism-basis element; usually the first
    # non-scalar element generates the commuting field.
    for candidate in ends do
      poly := MinimalPolynomial(F,candidate);
      if DegreeOfLaurentPolynomial(poly) = e and IsIrreducibleRingElement(poly) then
        z := candidate; found := true; break;
      fi;
    od;
    # A bounded deterministic fallback. Failure aborts; it is never
    # interpreted as evidence of irreducibility or a field assertion.
    maxattempts := Minimum(p^e-1,4096);
    attempt := 1;
    while not found and attempt <= maxattempts do
      rem := attempt; candidate := NullMat(d,d,F);
      for j in [1..e] do
        coeff := rem mod p; rem := QuoInt(rem,p);
        candidate := candidate + (coeff*One(F))*ends[j];
      od;
      poly := MinimalPolynomial(F,candidate);
      if DegreeOfLaurentPolynomial(poly) = e and IsIrreducibleRingElement(poly) then
        z := candidate; found := true;
      fi;
      attempt := attempt+1;
    od;
    if not found then
      Error("Module certificate: no commuting-field generator found within cap");
    fi;
    witness.field_generator := FCModuleIntMatrix(z);
    witness.field_polynomial := List(CoefficientsOfUnivariatePolynomial(poly),IntFFE);
  fi;
  witness.algebra_words := FCModuleAlgebraWords(p,mats,d*d/e);
  return witness;
end;

# Public API. Input matrices use the row-action convention and the EXACT
# ordered ambient group generators used by the group-layer certificate.
# Return value contains only JSON-friendly lists, strings, integers, records.
ModuleCertificate := function(p, inputmats)
  local F, mats, n, M, series, basis, cuts, span, vectors, v,
        transformed, binv, factors, start, stop, actions, cert;
  if not p in [2,3] then Error("ModuleCertificate supports only p=2 or3"); fi;
  if Length(inputmats) = 0 then Error("ModuleCertificate needs ordered generators"); fi;
  F := GF(p); mats := List(inputmats, a -> a*One(F));
  n := Length(mats[1]);
  if n < 1 or n > 24 then Error("ModuleCertificate selected dimension limit is24"); fi;
  M := GModuleByMats(mats,n,F);
  series := MTX.BasesCompositionSeries(M);
  basis := []; cuts := [];
  span := MutableBasis(F,[],List([1..n],i->Zero(F)));
  for vectors in series do
    if Length(vectors) > 0 then
      for v in vectors do
        if CloseMutableBasis(span,v) then Add(basis,ShallowCopy(v)); fi;
      od;
      if Length(basis) <> Length(vectors) then
        Error("ModuleCertificate: proposed composition series is not nested");
      fi;
      Add(cuts,Length(basis));
    fi;
  od;
  if Length(basis) <> n then Error("ModuleCertificate: incomplete composition series"); fi;
  binv := basis^-1;
  transformed := List(mats,a->basis*a*binv);
  factors := []; start := 1;
  for stop in cuts do
    actions := List(transformed, a -> a{[start..stop]}{[start..stop]});
    Add(factors,FCModuleSimpleWitness(p,actions));
    start := stop+1;
  od;
  cert := rec(format := "degree24-module-v1", p := p,
              matrices := List(mats,FCModuleIntMatrix),
              basis := FCModuleIntMatrix(basis), cuts := cuts, factors := factors);
  return cert;
end;
