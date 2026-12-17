# PROVISIONAL. Chain costs for the typical-complement criterion.
#
# For a transitive U of degree k and N normal in U, the cost of N is the least
# value of
#     v(M) + sum over the layers of w(p) * mu(layer)
# over chains N = M_0 < M_1 < ... < M_s = M of normal subgroups of U in which
# every factor M_i/M_{i-1} is elementary abelian of exponent p.  Here mu is the
# largest value of dim Hom_U(X, layer) / dim X over the simple modules X, and
# v(M) is the least number of blocks of a block system of U whose kernel lies
# in M (v(U) = 0).  With faithful := true, v(M) may also be the least degree of
# a faithful permutation representation of U/M; it is computed only for the
# quotients that fail without it.  Optionally (nonabelian := true) a factor
# that is a nonabelian minimal normal subgroup of U/M_{i-1} costs nothing.
#
# Weights, in units of r/8:  w(2) = 2, w(3) = 3 (typical complements, the
# proposition on lifting epimorphisms in "Counting epimorphisms", paper/rewrite) and
# w(p) = 8 log2(p)/p for p >= 5 (worst case).  The criterion holds if the cost is below
# kbar = k - (k mod 2).
#
# Floating-point weights, GAP's NormalSubgroups and the MeatAxe are trusted;
# no certificates are written.  See README.md in this directory.

ProvWeight := function(p, w3)
  if p = 2 then return 2.0;
  elif p = 3 then return w3;
  else return 8.0 * Log(Float(p)) / Log(2.0) / Float(p);
  fi;
end;

# p if M2/M1 is elementary abelian of exponent p, "nonab" if M2/M1 is
# nonabelian, fail otherwise.
ProvLayerType := function(M2, M1)
  local idx, p, gens, ab;
  idx := Size(M2) / Size(M1);
  if idx = 1 then return fail; fi;
  gens := SmallGeneratingSet(M2);
  ab := ForAll(gens, x -> ForAll(gens, y -> Comm(x, y) in M1));
  if not ab then return "nonab"; fi;
  if not IsPrimePowerInt(idx) then return fail; fi;
  p := FactorsInt(idx)[1];
  if ForAll(gens, x -> x^p in M1) then return p; fi;
  return fail;
end;

# mu of the U-module M2/M1 (elementary abelian of exponent p).
ProvLayerMu := function(ugens, M2, M1, p)
  local hom, A, pcgs, basis, mats, M, mu, cf, h;
  hom := NaturalHomomorphismByNormalSubgroupNC(M2, M1);
  A := Image(hom);
  pcgs := Pcgs(A);
  basis := List(pcgs, a -> PreImagesRepresentative(hom, a));
  mats := List(ugens, g -> List(basis,
            b -> ExponentsOfPcElement(pcgs, Image(hom, b^g)) * One(GF(p))));
  M := GModuleByMats(mats, Length(basis), GF(p));
  mu := 0;
  for cf in MTX.CollectedFactors(M) do
    h := Length(MTX.BasisModuleHomomorphisms(cf[1], M));
    mu := Maximum(mu, h / MTX.Dimension(cf[1]));
  od;
  return mu;
end;

# Block systems of a transitive U on [1..k]: [block size, number of blocks, kernel].
ProvBlockSystems := function(U, k)
  local res, b, bl;
  res := [[1, k, TrivialSubgroup(U)]];
  for b in AllBlocks(U) do
    bl := Orbit(U, Set(b), OnSets);
    Add(res, [Length(b), Length(bl), Kernel(ActionHomomorphism(U, bl, OnSets))]);
  od;
  return res;
end;

# Minimal block size, number of minimal blocks and local action, or fail if
# U is primitive.
ProvLocalData := function(U, k)
  local bs, u, b;
  bs := List(AllBlocks(U), Set);
  if bs = [] then return fail; fi;
  u := Minimum(List(bs, Length));
  b := First(bs, x -> Length(x) = u);
  return rec(u := u, ell := k / u, L := Action(Stabilizer(U, b, OnSets), b));
end;

# For every normal subgroup N of U: [ |N|, best cost, kbar - best cost, N ].
ProvChainCosts := function(U, k, opts)
  local kbar, w3, ugens, L, n, sys, sub, v, c, i, j, a, f, best, t, res,
        faithdone, minimal, BIG, Best;
  kbar := k - (k mod 2);
  w3 := 3.0;
  if IsBound(opts.w3) then w3 := opts.w3; fi;
  BIG := 1.0e18;
  ugens := SmallGeneratingSet(U);
  L := ShallowCopy(NormalSubgroups(U));
  SortBy(L, Size);
  n := Length(L);
  sys := ProvBlockSystems(U, k);
  sub := List([1..n], i -> List([1..n], j -> Size(L[j]) mod Size(L[i]) = 0
                                   and IsSubset(L[j], L[i])));
  v := List([1..n], j -> Minimum(List(Filtered(sys, s -> IsSubset(L[j], s[3])), s -> s[2])));
  v[n] := 0;
  faithdone := List([1..n], j -> false);
  c := List([1..n], i -> []);
  for j in [1..n] do
    for i in [1..j-1] do
      if sub[i][j] and Size(L[j]) > Size(L[i]) then
        t := ProvLayerType(L[j], L[i]);
        if t = "nonab" then
          if IsBound(opts.nonabelian) and opts.nonabelian then
            minimal := ForAll([i+1..j-1], m -> not (sub[i][m] and sub[m][j]
                         and Size(L[m]) > Size(L[i]) and Size(L[m]) < Size(L[j])));
            if minimal then c[i][j] := 0.0; fi;
          fi;
        elif t <> fail then
          c[i][j] := ProvWeight(t, w3) * Float(ProvLayerMu(ugens, L[j], L[i], t));
        fi;
      fi;
    od;
  od;
  Best := function(a)
    local f, j, i;
    f := List([1..n], j -> BIG);
    f[a] := 0.0;
    for j in [a+1..n] do
      if sub[a][j] then
        for i in [a..j-1] do
          if f[i] < BIG and IsBound(c[i][j]) and f[i] + c[i][j] < f[j] then
            f[j] := f[i] + c[i][j];
          fi;
        od;
      fi;
    od;
    return Minimum(List(Filtered([a..n], j -> f[j] < BIG), j -> f[j] + v[j]));
  end;
  res := [];
  for a in [1..n] do
    best := Best(a);
    if best >= kbar - 1.0e-9 and IsBound(opts.faithful) and opts.faithful then
      for j in Filtered([a..n], j -> sub[a][j] and not faithdone[j]) do
        v[j] := Minimum(v[j], MinimalFaithfulPermutationDegree(U / L[j]));
        faithdone[j] := true;
      od;
      best := Best(a);
    fi;
    Add(res, [Size(L[a]), best, kbar - best, L[a]]);
  od;
  return res;
end;

# Lemma "two bounds for epimorphisms" (cyclic-dual-onto) of the supplement:
# (i) a normal elementary abelian Sylow 3-subgroup V acted on faithfully by a
# 2-group complement with cyclic dual module; cost 8 log2(3)/3;
# (ii) a normal Sylow 3-subgroup P with cyclic centre and C(P) = Z(P);
# cost 8 log2(3)/2.  Returns the smallest applicable cost, or fail.
ProvCyclicDualCost := function(X)
  local P, R, pcgs, mats, M, dual;
  P := SylowSubgroup(X, 3);
  if Size(P) = 1 or not IsNormal(X, P) then return fail; fi;
  if IsElementaryAbelian(P) then
    R := SylowSubgroup(X, 2);
    if Size(P) * Size(R) = Size(X) and Size(Centralizer(X, P)) = Size(P) then
      pcgs := Pcgs(P);
      mats := List(GeneratorsOfGroup(R), g ->
                List(pcgs, b -> ExponentsOfPcElement(pcgs, b^g) * One(GF(3))));
      M := GModuleByMats(mats, Length(pcgs), GF(3));
      dual := MTX.DualModule(M);
      if ForAny(Elements(GF(3)^Length(pcgs)), x -> not IsZero(x) and
               Length(MTX.SubGModule(dual, [x])) = Length(pcgs)) then
        return 8.0 * Log(3.0) / Log(2.0) / 3.0;
      fi;
    fi;
  fi;
  if IsCyclic(Centre(P)) and Size(Centralizer(X, P)) = Size(Centre(P)) then
    return 8.0 * Log(3.0) / Log(2.0) / 2.0;
  fi;
  return fail;
end;
