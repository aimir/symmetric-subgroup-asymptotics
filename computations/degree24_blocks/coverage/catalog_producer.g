# Isolated catalog/selection producer. No module or normal-subgroup search.
# The primary agent must call CoverageExport with an explicit selected range.
# Example: Read(".../coverage/catalog_producer.g");;
#          CoverageExport(6,1,NrTransitiveGroups(6),"/tmp/cov6.jsonl");;
# Zero-based image lists are used in the external format.
if LoadPackage("transgrp") = fail then Error("transgrp unavailable"); fi;

CoverageTargets := [ [[2,1],4], [[3,2],2], [[3,2],3], [[3,2],6],
  [[4,4],2], [[4,5],2], [[4,5],3], [[4,5],4], [[4,5],6], [[9,26],2] ];
CoverageCandidatePairs := Set(List(CoverageTargets,t->[t[1][1],t[2]]));

CoverageLocalKey := function(U,k,b)
  local u,ell,L;
  u:=Length(b); ell:=k/u;
  if not [u,ell] in CoverageCandidatePairs then return [[u,0],ell]; fi;
  L:=Action(Stabilizer(U,b,OnSets),b);
  return [[u,TransitiveIdentification(L)],ell];
end;

CoverageExport := function(k,first,last,path)
  local total,out,idx,U,gens,order,two,bs,minsize,minblocks,b,oldb,key,
        oldkey,selected,oldselected,reason,btext,oldtext,version,nsel,
        nold,nchange,primitive;
  if not k in [6,8,9,12,16,18,24] then Error("degree outside 6, 8, 9, 12, 16, 18, 24"); fi;
  if not TransitiveGroupsAvailable(k) then Error("degree data unavailable"); fi;
  total:=NrTransitiveGroups(k);
  if first<1 or last>total or first>last then Error("invalid explicit range"); fi;
  version:=PackageInfo("transgrp")[1].Version;
  out:=OutputTextFile(path,false); SetPrintFormattingStatus(out,false);
  PrintTo(out,"{\"kind\":\"header\",\"schema\":\"degree24-catalog-v1\",",
    "\"degree\":",k,",\"catalog_size\":",total,",\"first\":",first,
    ",\"last\":",last,",\"gap_version\":\"",GAPInfo.Version,
    "\",\"transgrp_version\":\"",version,
    "\",\"selection\":\"least-size-lexicographic-block-containing-0\"}\n");
  nsel:=0; nold:=0; nchange:=0;
  for idx in [first..last] do
    U:=TransitiveGroup(k,idx);
    gens:=List(GeneratorsOfGroup(U),g->List([1..k],x->x^g-1));
    order:=Size(U);
    two:=IsPrimePowerInt(order) and order mod 2=0;
    b:=fail; oldb:=fail; key:=fail; oldkey:=fail;
    selected:=false; oldselected:=false; primitive:=false;
    if two then
      reason:="two_group";
    else
      bs:=List(AllBlocks(U),Set);
      if bs=[] then
        reason:="primitive"; primitive:=true;
      else
        # Every proper block has a translate containing point one.
        bs:=Filtered(bs,x->1 in x and Length(x)>1 and Length(x)<k);
        if bs=[] then Error("AllBlocks returned no anchored proper blocks"); fi;
        minsize:=Minimum(List(bs,Length));
        oldb:=First(bs,x->Length(x)=minsize);
        minblocks:=Set(Filtered(bs,x->Length(x)=minsize));
        b:=minblocks[1];
        key:=CoverageLocalKey(U,k,b); selected:=key in CoverageTargets;
        oldkey:=CoverageLocalKey(U,k,oldb); oldselected:=oldkey in CoverageTargets;
        if selected then reason:="selected"; else reason:="local_outside_menu"; fi;
      fi;
    fi;
    if selected then nsel:=nsel+1; fi;
    if oldselected then nold:=nold+1; fi;
    if selected<>oldselected then nchange:=nchange+1; fi;
    if b=fail then btext:="null"; else btext:=String(List(b,x->x-1)); fi;
    if oldb=fail then oldtext:="null"; else oldtext:=String(List(oldb,x->x-1)); fi;
    PrintTo(out,"{\"kind\":\"group\",\"degree\":",k,",\"index\":",idx,
      ",\"generators\":",String(gens),",\"reported_order\":",order,
      ",\"reported_two_group\":",String(two),",\"reported_primitive\":",
      String(primitive),",\"canonical_block\":",btext,
      ",\"legacy_block\":",oldtext,",\"reported_selected\":",String(selected),
      ",\"legacy_selected\":",String(oldselected),",\"reason\":\"",reason,"\"");
    if key<>fail then
      PrintTo(out,",\"reported_key\":",String(key),
                  ",\"legacy_key\":",String(oldkey));
    fi;
    PrintTo(out,"}\n");
  od;
  PrintTo(out,"{\"kind\":\"trailer\",\"rows\":",last-first+1,
    ",\"selected\":",nsel,",\"legacy_selected\":",nold,
    ",\"selection_changes\":",nchange,"}\n");
  CloseStream(out);
  Print("COVERAGE EXPORTED ",k,"T",first,"..",last," selected=",nsel,
        " legacy=",nold," changed=",nchange," path=",path,"\n");
end;
