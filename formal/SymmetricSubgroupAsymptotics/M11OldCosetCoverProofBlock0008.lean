import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0007

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link002048 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002047
theorem link002049 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002050 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link002049 [(1, false)]
theorem link002051 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002050
theorem link002052 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002053 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link002052 [(1, true)]
theorem link002054 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002053
theorem link002055 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002056 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link002055 [(1, true)]
theorem link002057 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002056
theorem link002058 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link002059 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002058
theorem link002060 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002059
theorem link002061 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link002060 [(1, false),(1, false),(1, false),(1, false)]
theorem link002062 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002061
theorem link002063 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002062 [(1, true),(1, true)]
theorem link002064 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link002063
theorem link002065 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002064
theorem link002066 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002065 [(1, true)]
theorem link002067 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002066
theorem link002068 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002069 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link002068 [(1, false)]
theorem link002070 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002069
theorem link002071 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002072 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link002071 [(1, true)]
theorem link002073 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002072
theorem link002074 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002075 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link002074 [(1, false)]
theorem link002076 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002075
theorem link002077 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002078 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link002077 [(1, true)]
theorem link002079 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002078
theorem link002080 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link002081 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002080
theorem link002082 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002081
theorem link002083 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link002082 [(1, false),(1, false),(1, false),(1, false)]
theorem link002084 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002083
theorem link002085 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002084 [(1, true),(1, true)]
theorem link002086 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002085
theorem link002087 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002086
theorem link002088 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002087 [(1, true)]
theorem link002089 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002088
theorem link002090 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002091 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, false)] := by
  exact right link002090 [(1, false)]
theorem link002092 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link002091
theorem link002093 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] relation1
theorem link002094 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, true),(1, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false),(1, false)] := by
  exact right link002093 [(1, false),(1, false)]
theorem link002095 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002094
theorem link002096 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002095
theorem link002097 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] := by
  exact right link002096 [(1, false)]
theorem link002098 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link002097
theorem link002099 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002100 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link002099 [(1, false)]
theorem link002101 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002100
theorem link002102 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002103 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link002102 [(1, true)]
theorem link002104 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002103
theorem link002105 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002106 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link002105 [(1, true)]
theorem link002107 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002106
theorem link002108 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link002109 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002108
theorem link002110 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002109
theorem link002111 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link002110 [(1, false),(1, false),(1, false),(1, false)]
theorem link002112 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002111
theorem link002113 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002112 [(1, true),(1, true)]
theorem link002114 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002113
theorem link002115 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002114
theorem link002116 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002115 [(1, true)]
theorem link002117 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002116
theorem link002118 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002119 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link002118 [(1, false)]
theorem link002120 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002119
theorem link002121 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002122 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link002121 [(1, true)]
theorem link002123 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002122
theorem link002124 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002125 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link002124 [(0, false)]
theorem link002126 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link002125
theorem link002127 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link002128 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link002127
theorem link002129 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link002128 [(0, false)]
theorem link002130 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002129
theorem link002131 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002132 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link002131 [(1, true)]
theorem link002133 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002132
theorem link002134 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link002135 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002134
theorem link002136 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002135
theorem link002137 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link002136 [(1, false),(1, false),(1, false),(1, false)]
theorem link002138 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002137
theorem link002139 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002138 [(1, true),(1, true)]
theorem link002140 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002139
theorem link002141 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002140
theorem link002142 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002141 [(1, true)]
theorem link002143 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002142
theorem link002144 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002145 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link002144 [(1, false)]
theorem link002146 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002145
theorem link002147 : Link H generators [(0, false),(1, false)] [(0, true),(1, false)] := by
  exact right link000010 [(1, false)]
theorem link002148 : Link H generators [(0, false),(1, false)] [(1, true),(1, true)] := by
  exact trans link002147 link000023
theorem link002149 : Link H generators [(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, false)] := by
  exact right link002148 [(0, false)]
theorem link002150 : Link H generators [(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true)] := by
  exact trans link002149 link000037
theorem link002151 : Link H generators [(0, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact right link002150 [(1, false)]
theorem link002152 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, false)] := by
  exact right link002151 [(0, false)]
theorem link002153 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link002152 link000110
theorem link002154 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact right link002153 [(1, false)]
theorem link002155 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] := by
  exact right link002154 [(0, false)]
theorem link002156 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link002155 link000454
theorem link002157 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact right link002156 [(1, false)]
theorem link002158 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] := by
  exact right link002157 [(0, false)]
theorem link002159 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link002158 link001203
theorem link002160 : Link H generators [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact right link002159 [(1, false)]
theorem link002161 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] relation2
theorem link002162 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link002161
theorem link002163 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact right link002162 [(0, true)]
theorem link002164 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)] := by
  exact right link002163 [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)]
theorem link002165 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false),(0, false),(1, false)] := by
  exact reduce_endpoints link002164
theorem link002166 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact trans link002165 link002160
theorem link002167 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact symm link002166
theorem link002168 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link002167 [(0, false)]
theorem link002169 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link002168
theorem link002170 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact right link002167 [(0, true)]
theorem link002171 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link002172 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact trans link002170 link002171
theorem link002173 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact symm link002172
theorem link002174 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link002173 [(0, false)]
theorem link002175 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002174
theorem link002176 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002177 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link002176 [(0, false)]
theorem link002178 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002177
theorem link002179 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation0
theorem link002180 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link002179
theorem link002181 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002180 [(0, false)]
theorem link002182 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002181
theorem link002183 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002184 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link002183 [(0, false)]
theorem link002185 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002184
theorem link002186 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link002187 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link002186
theorem link002188 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002187 [(0, false)]
theorem link002189 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002188
theorem link002190 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002191 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link002190 [(0, false)]
theorem link002192 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002191
theorem link002193 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link002194 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link002193
theorem link002195 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002194 [(0, false)]
theorem link002196 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002195
theorem link002197 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002198 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link002197 [(1, false)]
theorem link002199 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002198
theorem link002200 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link000056 [(0, false)]
theorem link002201 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link002200 link000096
theorem link002202 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact right link002201 [(1, false)]
theorem link002203 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact right link002202 [(1, false)]
theorem link002204 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link002203 [(0, false)]
theorem link002205 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact trans link002204 link000300
theorem link002206 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link002205 [(1, false)]
theorem link002207 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact trans link002206 link000228
theorem link002208 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] := by
  exact right link002207 [(0, false)]
theorem link002209 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link002208 link000468
theorem link002210 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact right link002209 [(1, true)]
theorem link002211 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] := by
  exact right link002210 [(0, false)]
theorem link002212 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact trans link002211 link001287
theorem link002213 : Link H generators [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link002212 [(1, false)]
theorem link002214 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] relation4
theorem link002215 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002214
theorem link002216 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact right link002215 [(0, true)]
theorem link002217 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] := by
  exact right link002216 [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)]
theorem link002218 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] := by
  exact reduce_endpoints link002217
theorem link002219 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link002218 link002213
theorem link002220 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact symm link002219
theorem link002221 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link002220 [(0, false)]
theorem link002222 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002221
theorem link002223 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link002193 [(1, true)]
theorem link002224 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002223
theorem link002225 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact right link002224 [(0, true)]
theorem link002226 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link002225 link000835
theorem link002227 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link002226 [(1, true)]
theorem link002228 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002227
theorem link002229 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact right link002228 [(0, true)]
theorem link002230 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact trans link002229 link000307
theorem link002231 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link002230 [(1, false)]
theorem link002232 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002231
theorem link002233 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact right link002232 [(0, true)]
theorem link002234 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true)] := by
  exact trans link002233 link000079
theorem link002235 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] := by
  exact right link002234 [(1, true)]
theorem link002236 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link002235 link000056
theorem link002237 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact right link002236 [(0, true)]
theorem link002238 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact right link002237 [(1, true)]
theorem link002239 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact right link002238 [(1, true)]
theorem link002240 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact trans link002239 link000177
theorem link002241 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact right link002240 [(0, true)]
theorem link002242 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact trans link002241 link000265
theorem link002243 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link002242 [(1, false)]
theorem link002244 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact trans link002243 link000228
theorem link002245 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact right link002244 [(0, true)]
theorem link002246 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact right link002245 [(1, true)]
theorem link002247 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact right link002246 [(0, true)]
theorem link002248 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link002247 [(1, false)]
theorem link002249 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] relation4
theorem link002250 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact symm link002249
theorem link002251 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact right link002250 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)]
theorem link002252 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002251
theorem link002253 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link002252 [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
theorem link002254 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002253
theorem link002255 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link002254 link002248
theorem link002256 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact symm link002255
theorem link002257 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(0, true)] := by
  exact right link002256 [(0, true)]
theorem link002258 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002257
theorem link002259 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002260 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link002259 [(0, false)]
theorem link002261 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002260
theorem link002262 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link002263 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link002262
theorem link002264 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link002263 [(0, false)]
theorem link002265 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002264
theorem link002266 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002267 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link002266 [(0, false)]
theorem link002268 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002267
theorem link002269 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link002270 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link002269
theorem link002271 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002270 [(0, false)]
theorem link002272 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002271
theorem link002273 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002274 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link002273 [(0, false)]
theorem link002275 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002274
theorem link002276 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link002277 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link002276
theorem link002278 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002277 [(0, false)]
theorem link002279 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002278
theorem link002280 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002281 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link002280 [(0, false)]
theorem link002282 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002281
theorem link002283 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link002284 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link002283
theorem link002285 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002284 [(0, false)]
theorem link002286 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link002285
theorem link002287 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link002288 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link002287
theorem link002289 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link002288 [(0, false)]
theorem link002290 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002289
theorem link002291 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002292 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link002291 [(0, false)]
theorem link002293 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002292
theorem link002294 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link002295 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link002294
theorem link002296 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002295 [(0, false)]
theorem link002297 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002296
theorem link002298 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002299 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link002298 [(0, false)]
theorem link002300 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002299
theorem link002301 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link002302 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link002301
theorem link002303 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link002302 [(0, false)]

end SymmetricSubgroupAsymptotics.M11OldCosetCover
