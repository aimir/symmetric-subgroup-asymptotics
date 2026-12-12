# Independent consumer: does not call CompositionSeries or the producer.
# Load this file, then call VerifyAffineSmall(certificate_path).
# Trust boundary: PrimGrp completeness and GAP's exact permutation-group,
# quotient and simplicity algorithms. This is not a Lean certificate.
VerifyAffineSmall := function(path)
    local cert, expected, k, i, U, row, groups, G, H, Q, f, j,
          charge, mu, p, m, pair, count, degrees32;
    Read(path);
    cert := ValueGlobal("AFFINE_SMALL_CERT");
    if cert.schema <> 1 or cert.gap_version <> GAPInfo.Version or
       cert.primgrp_version <> PackageInfo("primgrp")[1].Version then
        Error("certificate environment mismatch");
    fi;
    expected := [];
    for k in [8,16,32] do
        for i in [1..NrPrimitiveGroups(k)] do
            if ONanScottType(PrimitiveGroup(k,i))="1" then Add(expected,[k,i]); fi;
        od;
    od;
    if List(cert.entries,r->[r.degree,r.index]) <> expected or Length(expected)<>26 then
        Error("incomplete or duplicate scope");
    fi;
    degrees32 := [];
    for row in cert.entries do
        k := row.degree;
        U := Group(List(row.generators,PermList),());
        if U <> PrimitiveGroup(k,row.index) then Error("wrong library group"); fi;
        if not IsPrimitive(U,[1..k]) or not IsElementaryAbelian(Socle(U)) or
           Size(Socle(U))<>k then Error("not an affine primitive action"); fi;
        groups := List(row.series,r->Group(List(r.generators,PermList),()));
        if groups[1] <> Stabilizer(U,1) or Size(Last(groups))<>1 or
           Length(row.factors)<>Length(groups)-1 then Error("series endpoints"); fi;
        for j in [1..Length(groups)] do
            if Size(groups[j])<>row.series[j].order then Error("series order"); fi;
        od;
        charge := 0; count := 0;
        for j in [1..Length(groups)-1] do
            G := groups[j]; H := groups[j+1]; f := row.factors[j];
            if not IsSubgroup(G,H) or G=H or not IsNormal(G,H) then
                Error("series is not strictly descending and normal");
            fi;
            p := Index(G,H);
            if p<>f.order then Error("factor order"); fi;
            if IsPrimeInt(p) then
                if f.prime<>true then Error("prime marker"); fi;
                count := count+1;
                if p=2 then charge := charge+1/4;
                elif p=3 then charge := charge+3/8;
                else
                    m := f.log_upper;
                    if not IsInt(m) or m<1 or m>10000 or
                       not (2^(m-1)<p^1000 and p^1000<=2^m) then Error("log witness"); fi;
                    charge := charge+m/(1000*p);
                fi;
            else
                Q := FactorGroup(G,H);
                if f.prime<>false or IsAbelian(Q) or not IsSimpleGroup(Q) then
                    Error("unverified nonabelian simple factor");
                fi;
            fi;
        od;
        mu := 1;
        if k=8 and row.index=2 then
            pair := List(row.noncommuting_pair,PermList);
            if Size(groups[1])<>21 or Length(pair)<>2 or not ForAll(pair,g->g in groups[1]) or
               pair[1]*pair[2]=pair[2]*pair[1] then Error("noncommuting witness"); fi;
            mu := 1/2;
        fi;
        charge := charge+mu/4;
        if row.mu_upper<>mu or row.charge<>charge or row.margin<>k/8-charge or
           row.margin<=0 then Error("charge or margin"); fi;
        if k=32 then
            if count>2 then Error("degree32 composition count"); fi;
            Add(degrees32,count);
        fi;
    od;
    if degrees32<>[1,2,0] then Error("degree32 factor counts"); fi;
    Print("VERIFIED F5(ii): 26 group witnesses; degree32 abelian counts=",degrees32,
          "; least rational margin=",Minimum(List(cert.entries,r->r.margin)),"\n");
end;
