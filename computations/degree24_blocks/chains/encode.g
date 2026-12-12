Read("chains/json.g");
Read("chains/universal_prefix.g");
Read("module/module_certificate.g");

UPEncode:=function(U,k,idx,res)
 local layers,x,cert,terminal;
 layers:=[];
 for x in res.path do
  cert:=ModuleCertificate(x.layer.p,x.layer.matrices);
  cert.claimed_mu_all:=UPRational(x.layer.cap);
  Add(layers,rec(lower_generators:=UPPerms(GeneratorsOfGroup(x.lower),k),
    upper_generators:=UPPerms(GeneratorsOfGroup(x.upper),k),
    lower_order:=Size(x.lower),upper_order:=Size(x.upper),
    basis_representatives:=UPPerms(x.layer.basis,k),module:=cert));
 od;
 terminal:=rec(degree:=res.terminal.degree,kind:=res.terminal.kind,
  images:=UPPerms(res.terminal.images,res.terminal.degree),
  kernel_generators:=UPPerms(GeneratorsOfGroup(res.terminal.kernel),k));
 return rec(format:="degree24-universal-prefix-v1",degree:=k,index:=idx,
  generators:=UPPerms(GeneratorsOfGroup(U),k),order:=Size(U),
  layers:=layers,terminal:=terminal,cost:=UPRational(res.cost));
end;

UPExportSelected:=function(pairs,path)
 local stream,pair,U,result,cert,passes;
 stream:=OutputTextFile(path,false);SetPrintFormattingStatus(stream,false);
 passes:=0;
 for pair in pairs do
  U:=TransitiveGroup(pair[1],pair[2]);result:=UPSearch(U,pair[1],rec());
  if result.pass then
   cert:=UPEncode(U,pair[1],pair[2],result);
   AppendTo(stream,FCJSON(cert),"\n");passes:=passes+1;
  else
   AppendTo(stream,FCJSON(rec(format:="degree24-universal-residual-v1",
       degree:=pair[1],index:=pair[2],cost:=UPRational(result.cost))),"\n");
  fi;
  Print("EXPORTED ",pair," pass=",result.pass," cost=",result.cost,"\n");
 od;
 CloseStream(stream);
 Print("PREFIX EXPORT COMPLETE rows=",Length(pairs)," passes=",passes,"\n");
end;
