Read("chains/encode.g");
APActualLayer:=function(U,B,A)
 local layer,M,mu,cf,h;
 layer:=UPLayer(U,B,A);
 if layer=fail then return fail;fi;
 M:=GModuleByMats(layer.matrices,layer.dimension,GF(layer.p));mu:=0;
 for cf in MTX.CollectedFactors(M) do
  h:=Length(MTX.BasisModuleHomomorphisms(cf[1],M));
  mu:=Maximum(mu,h/MTX.Dimension(cf[1]));
 od;
 layer.mu:=mu;layer.cost:=layer.p*mu;return layer;
end;
APTerminal:=function(U,M,k,blocks)
 local result,h,Q,iso,degree;
 result:=UPTerminal(U,M,k,blocks,true);
 if M<>U and Index(U,M)<=2000 then
  h:=NaturalHomomorphismByNormalSubgroupNC(U,M);Q:=Image(h);
  iso:=MinimalFaithfulPermutationRepresentation(Q);degree:=NrMovedPoints(Image(iso));
  if degree<result.degree then
   result:=rec(degree:=degree,kind:="faithful",kernel:=M,
     images:=List(GeneratorsOfGroup(U),g->Image(iso,Image(h,g))));
  fi;
 fi;
 return result;
end;
APCyclic:=function(U,N,k,idx)
 local h,Q,iso,X,P,R,kind,out;
 h:=NaturalHomomorphismByNormalSubgroupNC(U,N);Q:=Image(h);
 iso:=IsomorphismPermGroup(Q);X:=Image(iso);P:=SylowSubgroup(X,3);
 if Size(P)=1 or not IsNormal(X,P) then Error("uncertified residual quotient");fi;
 kind:=0;
 if IsElementaryAbelian(P) then
  R:=SylowSubgroup(X,2);
  if Size(P)*Size(R)=Size(X) and Size(Centralizer(X,P))=Size(P) then kind:=1;fi;
 fi;
 if kind=0 and IsCyclic(Centre(P)) and Size(Centralizer(X,P))=Size(Centre(P)) then kind:=2;fi;
 if kind=0 then Error("residual quotient has no candidate cyclic-dual witness");fi;
 out:=rec(format:="degree24-cyclic-dual-v1",degree:=k,index:=idx,
  ambient_generators:=List(UPPerms(GeneratorsOfGroup(U),k),g->g-1),
  kernel_generators:=List(UPPerms(GeneratorsOfGroup(N),k),g->g-1),kind:=kind,degree_budget:=k);
 if kind=1 then
  out.complement_generators:=List(GeneratorsOfGroup(R),g->List([1..k],i->
    i^PreImagesRepresentative(h,PreImagesRepresentative(iso,g))-1));
 fi;
 return out;
end;
APExportAction:=function(k,idx,path)
 local U,normals,blocks,n,edges,term,i,j,a,layer,dist,prev,at,best,
   start,pathdata,result,cert,rows,cyclics,stream,endpoint;
 U:=TransitiveGroup(k,idx);
 if Size(U)>2000 then Error("normal residual action exceeds selected ordercap2000");fi;
 normals:=ShallowCopy(NormalSubgroups(U));SortBy(normals,Size);n:=Length(normals);
 if n>250 then Error("normal residual count cap250");fi;
 blocks:=List(AllBlocks(U),b->Orbit(U,Set(b),OnSets));
 term:=List(normals,M->APTerminal(U,M,k,blocks));
 edges:=List([1..n],i->[]);
 for j in [2..n] do for i in [1..j-1] do
  if IsSubgroup(normals[j],normals[i]) then
   layer:=APActualLayer(U,normals[j],normals[i]);
   if layer<>fail then edges[i][j]:=layer;fi;
  fi;
 od;od;
 rows:=[];cyclics:=0;
 for start in [1..n] do
  dist:=List([1..n],i->infinity);prev:=List([1..n],i->0);dist[start]:=0;
  for j in [start+1..n] do for i in [start..j-1] do
   if dist[i]<>infinity and IsBound(edges[i][j]) and dist[i]+edges[i][j].cost<dist[j] then
    dist[j]:=dist[i]+edges[i][j].cost;prev[j]:=i;
   fi;
  od;od;
  best:=Minimum(List([1..n],i->dist[i]+term[i].degree));
  at:=First([1..n],i->dist[i]+term[i].degree=best);endpoint:=at;
  if best>=k-(k mod 2) then
   cert:=APCyclic(U,normals[start],k,idx);cyclics:=cyclics+1;
  else
   pathdata:=[];
   while prev[at]<>0 do
    i:=prev[at];Add(pathdata,rec(lower:=normals[i],upper:=normals[at],layer:=edges[i][at]));at:=i;
   od;
   result:=rec(path:=Reversed(pathdata),terminal:=term[endpoint],cost:=best);
   cert:=UPEncode(U,k,idx,result);cert.format:="degree24-normal-prefix-v1";
   cert.start_kernel_generators:=UPPerms(GeneratorsOfGroup(normals[start]),k);
  fi;
  Add(rows,cert);
 od;
 stream:=OutputTextFile(path,false);SetPrintFormattingStatus(stream,false);
 AppendTo(stream,FCJSON(rec(format:="degree24-residual-action-v1",degree:=k,index:=idx,
   generators:=UPPerms(GeneratorsOfGroup(U),k),order:=Size(U),rows:=rows)),"\n");
 CloseStream(stream);
 Print("NORMAL EXPORT ",k,"T",idx," rows=",Length(rows)," cyclic=",cyclics,"\n");
end;
