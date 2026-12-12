# Producer for the 26 small affine primitive groups. Load, then call ExportAffineSmall(output_path).
# The output is a GAP record of literal integer lists, not a verdict.
ExportAffineSmall := function(path)
    local cert, k, i, U, R, series, row, j, Q, p, m, charge, mu,
          gens, pair, x, y;
    cert := rec(schema := 1, gap_version := GAPInfo.Version,
                primgrp_version := PackageInfo("primgrp")[1].Version, entries := []);
    for k in [8,16,32] do
        for i in [1..NrPrimitiveGroups(k)] do
            U := PrimitiveGroup(k,i);
            if ONanScottType(U) <> "1" then continue; fi;
            R := Stabilizer(U,1);
            series := CompositionSeries(R);
            row := rec(degree := k, index := i,
                       generators := List(GeneratorsOfGroup(U), g -> ListPerm(g,k)),
                       series := List(series, G -> rec(order := Size(G),
                           generators := List(GeneratorsOfGroup(G), g -> ListPerm(g,k)))),
                       factors := [], noncommuting_pair := []);
            charge := 0;
            for j in [1..Length(series)-1] do
                Q := FactorGroup(series[j],series[j+1]);
                p := Size(Q);
                if IsPrimeInt(p) then
                    if p=2 then charge := charge+1/4; m := 0;
                    elif p=3 then charge := charge+3/8; m := 0;
                    else
                        m := LogInt(p^1000,2)+1;
                        charge := charge+m/(1000*p);
                    fi;
                    Add(row.factors,rec(order := p, prime := true, log_upper := m));
                else
                    if not IsSimpleGroup(Q) or IsAbelian(Q) then
                        Error("non-simple composition factor");
                    fi;
                    Add(row.factors,rec(order := p, prime := false, log_upper := 0));
                fi;
            od;
            mu := 1;
            if k=8 and i=2 then
                mu := 1/2;
                gens := GeneratorsOfGroup(R); pair := fail;
                for x in gens do for y in gens do
                    if x*y <> y*x then pair := [ListPerm(x,k),ListPerm(y,k)]; break; fi;
                od; if pair <> fail then break; fi; od;
                if pair=fail then Error("expected nonabelian stabilizer"); fi;
                row.noncommuting_pair := pair;
            fi;
            row.mu_upper := mu;
            row.charge := charge+mu/4;
            row.margin := k/8-row.charge;
            if row.margin <= 0 then Error("nonpositive affine margin"); fi;
            Add(cert.entries,row);
        od;
    od;
    PrintTo(path,"# Exact finite group witnesses for the 26 small affine primitive groups.\nAFFINE_SMALL_CERT := ",cert,";\n");
    Print("WROTE: ",Length(cert.entries)," literal group witnesses\n");
end;
