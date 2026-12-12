# Selected residual search only; does not modify the frozen first-pass engine.
Read("chains/encode.g");
UPBaseTerminal:=UPTerminal;
UPTerminal:=function(U,M,k,blocks,allowfaithful)
 local result,h,Q,iso,sm,R,d;
 result:=UPBaseTerminal(U,M,k,blocks,allowfaithful);
 if M=U or not allowfaithful then return result;fi;
 if Size(M)=1 then
  sm:=SmallerDegreePermutationRepresentation(U);d:=NrMovedPoints(Image(sm));
  if d<result.degree then result:=rec(degree:=d,kind:="faithful",kernel:=M,
     images:=List(GeneratorsOfGroup(U),g->Image(sm,g)));fi;
 elif Index(U,M)<=20000 then
  h:=NaturalHomomorphismByNormalSubgroupNC(U,M);Q:=Image(h);
  iso:=IsomorphismPermGroup(Q);R:=Image(iso);
  sm:=SmallerDegreePermutationRepresentation(R);d:=NrMovedPoints(Image(sm));
  if d<result.degree then result:=rec(degree:=d,kind:="faithful",kernel:=M,
     images:=List(GeneratorsOfGroup(U),g->Image(sm,Image(iso,Image(h,g)))));fi;
 fi;
 return result;
end;
