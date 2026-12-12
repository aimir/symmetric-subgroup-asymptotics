import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0011

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link003072 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003071
theorem link003073 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link003074 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link003073
theorem link003075 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003074 [(0, false)]
theorem link003076 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003075
theorem link003077 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link003078 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link003077
theorem link003079 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003078 [(0, false)]
theorem link003080 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003079
theorem link003081 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003082 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link003081 [(0, false)]
theorem link003083 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003082
theorem link003084 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link003085 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link003084
theorem link003086 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link003085 [(0, false)]
theorem link003087 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003086
theorem link003088 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003089 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link003088 [(0, false)]
theorem link003090 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003089
theorem link003091 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link003092 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link003091
theorem link003093 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003092 [(0, false)]
theorem link003094 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003093
theorem link003095 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link003096 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link003095
theorem link003097 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link003096 [(0, false)]
theorem link003098 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003097
theorem link003099 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link003100 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link003099
theorem link003101 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003100 [(0, false)]
theorem link003102 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003101
theorem link003103 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003104 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false)] := by
  exact right link003103 [(0, false)]
theorem link003105 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link003104
theorem link003106 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] relation0
theorem link003107 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, true)] := by
  exact symm link003106
theorem link003108 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link003107 [(0, false)]
theorem link003109 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003108
theorem link003110 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003111 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link003110 [(0, false)]
theorem link003112 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003111
theorem link003113 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link003114 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link003113
theorem link003115 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link003114 [(0, false)]
theorem link003116 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003115
theorem link003117 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003118 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link003117 [(0, false)]
theorem link003119 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003118
theorem link003120 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link003121 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link003120
theorem link003122 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003121 [(0, false)]
theorem link003123 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003122
theorem link003124 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003125 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link003124 [(0, false)]
theorem link003126 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003125
theorem link003127 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link003128 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link003127
theorem link003129 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003128 [(0, false)]
theorem link003130 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003129
theorem link003131 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003132 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link003131 [(0, false)]
theorem link003133 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003132
theorem link003134 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link003135 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link003134
theorem link003136 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link003135 [(0, false)]
theorem link003137 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003136
theorem link003138 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003139 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link003138 [(0, false)]
theorem link003140 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003139
theorem link003141 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link003142 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link003141
theorem link003143 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link003142 [(0, false)]
theorem link003144 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003143
theorem link003145 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003146 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link003145 [(1, true)]
theorem link003147 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003146
theorem link003148 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003149 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003148 [(1, true)]
theorem link003150 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link003149
theorem link003151 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link003152 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link003151
theorem link003153 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link003152
theorem link003154 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link003153 [(1, false),(1, false),(1, false),(1, false)]
theorem link003155 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link003154
theorem link003156 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link003155 [(1, true),(1, true)]
theorem link003157 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link003156
theorem link003158 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link003157
theorem link003159 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link003158 [(1, true)]
theorem link003160 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003159
theorem link003161 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link002140 [(1, false)]
theorem link003162 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003161
theorem link003163 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link003162 [(0, false)]
theorem link003164 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003163
theorem link003165 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link003164 [(1, false)]
theorem link003166 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact trans link003165 link000821
theorem link003167 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link003166 [(1, false)]
theorem link003168 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003167
theorem link003169 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link003168 [(0, false)]
theorem link003170 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003169
theorem link003171 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact right link003170 [(1, false)]
theorem link003172 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link003171 [(1, false)]
theorem link003173 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact trans link003172 link000228
theorem link003174 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] := by
  exact right link003173 [(0, false)]
theorem link003175 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link003174 link000468
theorem link003176 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link003175 [(1, false)]
theorem link003177 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact right link003176 [(1, false)]
theorem link003178 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link003177 [(0, false)]
theorem link003179 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link003178 link001298
theorem link003180 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact right link003179 [(1, false)]
theorem link003181 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact right link003180 [(1, false)]
theorem link003182 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link003181 [(0, false)]
theorem link003183 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link003182 link003102
theorem link003184 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] relation3
theorem link003185 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003184
theorem link003186 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact right link003185 [(0, true)]
theorem link003187 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact right link003186 [(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)]
theorem link003188 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact reduce_endpoints link003187
theorem link003189 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link003188 link003183
theorem link003190 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact symm link003189
theorem link003191 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, false)] := by
  exact right link003190 [(1, false)]
theorem link003192 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003191
theorem link003193 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003194 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link003193 [(1, false)]
theorem link003195 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003194
theorem link003196 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003197 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link003196 [(1, true)]
theorem link003198 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003197
theorem link003199 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003200 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003199 [(1, true)]
theorem link003201 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003200
theorem link003202 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link003203 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003202
theorem link003204 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link003203
theorem link003205 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link003204 [(1, false),(1, false),(1, false),(1, false)]
theorem link003206 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003205
theorem link003207 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link003206 [(1, true),(1, true)]
theorem link003208 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003207
theorem link003209 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link003208
theorem link003210 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link003209 [(1, true)]
theorem link003211 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003210
theorem link003212 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003213 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link003212 [(1, false)]
theorem link003214 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003213
theorem link003215 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003216 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link003215 [(1, true)]
theorem link003217 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003216
theorem link003218 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003219 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003218 [(1, true)]
theorem link003220 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003219
theorem link003221 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link003222 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003221
theorem link003223 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link003222
theorem link003224 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link003223 [(1, false),(1, false),(1, false),(1, false)]
theorem link003225 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003224
theorem link003226 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link003225 [(1, true),(1, true)]
theorem link003227 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003226
theorem link003228 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link003227
theorem link003229 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link003228 [(1, true)]
theorem link003230 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003229
theorem link003231 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003232 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link003231 [(1, true)]
theorem link003233 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003232
theorem link003234 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003235 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003234 [(1, true)]
theorem link003236 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003235
theorem link003237 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link003238 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003237
theorem link003239 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link003238
theorem link003240 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link003239 [(1, false),(1, false),(1, false),(1, false)]
theorem link003241 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003240
theorem link003242 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link003241 [(1, true),(1, true)]
theorem link003243 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003242
theorem link003244 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link003243
theorem link003245 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link003244 [(1, true)]
theorem link003246 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003245
theorem link003247 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003248 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link003247 [(1, false)]
theorem link003249 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003248
theorem link003250 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003251 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link003250 [(1, true)]
theorem link003252 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003251
theorem link003253 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003254 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003253 [(1, true)]
theorem link003255 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link003254
theorem link003256 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link003257 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link003256
theorem link003258 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link003257
theorem link003259 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link003258 [(1, false),(1, false),(1, false),(1, false)]
theorem link003260 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link003259
theorem link003261 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link003260 [(1, true),(1, true)]
theorem link003262 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link003261
theorem link003263 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link003262
theorem link003264 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link003263 [(1, true)]
theorem link003265 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003264
theorem link003266 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003267 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link003266 [(1, true)]
theorem link003268 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link003267
theorem link003269 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003270 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003269 [(1, true)]
theorem link003271 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003270
theorem link003272 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link003273 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003272
theorem link003274 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link003273
theorem link003275 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link003274 [(1, false),(1, false),(1, false),(1, false)]
theorem link003276 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link003275
theorem link003277 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link003276 [(1, true),(1, true)]
theorem link003278 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003277
theorem link003279 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link003278
theorem link003280 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link003279 [(1, true)]
theorem link003281 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link003280
theorem link003282 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003283 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link003282 [(1, false)]
theorem link003284 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003283
theorem link003285 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003286 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link003285 [(0, false)]
theorem link003287 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003286
theorem link003288 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link003289 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link003288
theorem link003290 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link003289 [(0, false)]
theorem link003291 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003290
theorem link003292 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000491 [(1, false)]
theorem link003293 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003292
theorem link003294 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link003293 [(0, false)]
theorem link003295 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link003294
theorem link003296 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link003295 [(1, false)]
theorem link003297 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003296
theorem link003298 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link003297 [(0, false)]
theorem link003299 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link003298
theorem link003300 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(0, true),(1, true),(1, true)] := by
  exact right link003299 [(1, true)]
theorem link003301 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link003300 link000056
theorem link003302 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link003301 [(0, false)]
theorem link003303 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link003302 link000096
theorem link003304 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact right link003303 [(1, false)]
theorem link003305 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] := by
  exact right link003304 [(0, false)]
theorem link003306 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link003305 link000426
theorem link003307 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact right link003306 [(1, false)]
theorem link003308 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] := by
  exact right link003307 [(0, false)]
theorem link003309 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link003308 link001082
theorem link003310 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link003309 [(1, true)]
theorem link003311 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact right link003310 [(0, false)]
theorem link003312 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link003311 link002713
theorem link003313 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] relation4
theorem link003314 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact reduce_endpoints link003313
theorem link003315 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link003314 [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
theorem link003316 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link003315
theorem link003317 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] := by
  exact right link003316 [(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)]
theorem link003318 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] := by
  exact reduce_endpoints link003317
theorem link003319 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link003318 link003312
theorem link003320 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact symm link003319
theorem link003321 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link003320 [(1, true)]
theorem link003322 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link003321
theorem link003323 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003324 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link003323 [(1, true)]
theorem link003325 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link003324
theorem link003326 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link003327 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link003326 [(1, true)]

end SymmetricSubgroupAsymptotics.M11OldCosetCover
