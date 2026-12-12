# Exact rational UNIVERSAL prefix search over a chief series.
# Producer only. A separate consumer must validate all chosen witnesses.
UPPerms:=function(gs,k) return List(gs,g->List([1..k],i->i^g));end;
UPRational:=x->[NumeratorRat(x),DenominatorRat(x)];
UPLayer:=function(U,B,A)
 local hom,Q,pc,basis,p,mats,M,d,cap,cf,ed;
 if not IsElementaryAbelian(B/A) then return fail;fi;
 p:=FactorsInt(Size(B)/Size(A))[1];
 if not p in [2,3] then Error("unexpected elementary layer prime");fi;
 hom:=NaturalHomomorphismByNormalSubgroupNC(B,A);Q:=Image(hom);
 pc:=Pcgs(Q);basis:=List(pc,x->PreImagesRepresentative(hom,x));d:=Length(basis);
 mats:=List(GeneratorsOfGroup(U),g->List(basis,b->
    ExponentsOfPcElement(pc,Image(hom,b^g))*One(GF(p))));
 M:=GModuleByMats(mats,d,GF(p));cap:=0;
 for cf in MTX.CollectedFactors(M) do
  ed:=Length(MTX.BasisModuleHomomorphisms(cf[1],cf[1]));
  cap:=Maximum(cap,cf[2]*ed/MTX.Dimension(cf[1]));
 od;
 return rec(p:=p,dimension:=d,cap:=cap,cost:=p*cap,
   basis:=basis,matrices:=mats);
end;

UPTerminal:=function(U,M,k,blocks,allowfaithful)
 local v,b,h,ker,result,Q,iso,sm,R,degree;
 result:=rec(degree:=k,kind:="original",images:=GeneratorsOfGroup(U),kernel:=TrivialSubgroup(U));
 if M=U then return rec(degree:=0,kind:="trivial",images:=List(GeneratorsOfGroup(U),g->()),kernel:=U);fi;
 for b in blocks do
  h:=ActionHomomorphism(U,b,OnSets);ker:=Kernel(h);
  if IsSubgroup(M,ker) and Length(b)<result.degree then
   result:=rec(degree:=Length(b),kind:="blocks",blocks:=b,
     images:=List(GeneratorsOfGroup(U),g->Image(h,g)),kernel:=ker);
  fi;
 od;
 if allowfaithful and Index(U,M)<=2000 then
  h:=NaturalHomomorphismByNormalSubgroupNC(U,M);Q:=Image(h);
  iso:=IsomorphismPermGroup(Q);R:=Image(iso);
  sm:=SmallerDegreePermutationRepresentation(R);degree:=NrMovedPoints(Image(sm));
  if degree<result.degree then
   result:=rec(degree:=degree,kind:="faithful",kernel:=M,
    images:=List(GeneratorsOfGroup(U),g->Image(sm,Image(iso,Image(h,g)))));
  fi;
 fi;
 return result;
end;

UPSearch:=function(U,k,opts)
 local series,blocks,n,edges,term,dist,prev,i,j,layer,best,at,path,
       allowfaithful,vertices,remaining;
 allowfaithful:=true;
 if IsBound(opts.faithful) then allowfaithful:=opts.faithful;fi;
 series:=Reversed(ChiefSeries(U));n:=Length(series);
 blocks:=List(AllBlocks(U),b->Orbit(U,Set(b),OnSets));
 term:=List(series,M->UPTerminal(U,M,k,blocks,allowfaithful));
 edges:=List([1..n],i->[]);
 dist:=List([1..n],i->infinity);prev:=List([1..n],i->0);dist[1]:=0;
 for j in [2..n] do
  for i in [1..j-1] do
   if dist[i]<>infinity then
    layer:=UPLayer(U,series[j],series[i]);
    if layer<>fail then
     edges[i][j]:=layer;
     if dist[i]+layer.cost<dist[j] then
      dist[j]:=dist[i]+layer.cost;prev[j]:=i;
     fi;
    fi;
   fi;
  od;
 od;
 best:=Minimum(List([1..n],i->dist[i]+term[i].degree));
 at:=First([1..n],i->dist[i]+term[i].degree=best);
 path:=[];vertices:=[at];
 while prev[at]<>0 do
  i:=prev[at];Add(path,rec(lower:=series[i],upper:=series[at],layer:=edges[i][at]));
  at:=i;Add(vertices,at);
 od;
 path:=Reversed(path);vertices:=Reversed(vertices);
 return rec(cost:=best,pass:=best<k-(k mod 2),path:=path,
   terminal:=term[vertices[Length(vertices)]],
   terminal_kernel:=series[vertices[Length(vertices)]],
   series:=series,vertices:=vertices);
end;

UPSummary:=function(k,idx)
 local U,res;
 U:=TransitiveGroup(k,idx);res:=UPSearch(U,k,rec());
 Print("UP ",k," ",idx," ",Size(U)," ",res.cost," ",res.pass,
   " layers ",List(res.path,x->[Size(x.lower),Size(x.upper),x.layer.cost]),
   " terminal ",res.terminal.kind," ",res.terminal.degree,"\n");
 return res;
end;
