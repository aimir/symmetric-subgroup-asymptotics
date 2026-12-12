FCJSONString:=function(s)
 return Concatenation("\"",ReplacedString(ReplacedString(ReplacedString(s,"\\","\\\\"),"\"","\\\""),"\n","\\n"),"\"");
end;
FCJSON:=function(x)
 local keys;
 if x=fail then return "null";
 elif x=true then return "true";
 elif x=false then return "false";
 elif IsInt(x) then return String(x);
 elif IsStringRep(x) then return FCJSONString(x);
 elif IsList(x) then return Concatenation("[",JoinStringsWithSeparator(List(x,FCJSON),","),"]");
 elif IsRecord(x) then
  keys:=SortedList(RecNames(x));
  return Concatenation("{",JoinStringsWithSeparator(List(keys,k->Concatenation(FCJSONString(k),":",FCJSON(x.(k)))),","),"}");
 else Error("unsupported JSON value");fi;
end;
