import SymmetricSubgroupAsymptotics.M11OldCosetCoverDefinitions

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link000000 : Link H generators [(0, true)] [(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000001 : Link H generators [(0, true),(0, false)] [(0, true),(0, false)] := by
  exact right link000000 [(0, false)]
theorem link000002 : Link H generators [] [] := by
  exact reduce_endpoints link000001
theorem link000003 : Link H generators [(0, true),(1, true)] [] := by
  apply subgroup
  change generators 0 * generators 1 ∈ H
  exact Subgroup.mem_zpowers _
theorem link000004 : Link H generators [] [(0, true),(1, true)] := by
  exact symm link000003
theorem link000005 : Link H generators [(1, false)] [(0, true),(1, true),(1, false)] := by
  exact right link000004 [(1, false)]
theorem link000006 : Link H generators [(1, false)] [(0, true)] := by
  exact reduce_endpoints link000005
theorem link000007 : Link H generators [(0, true),(0, true)] [] := by
  exact relator H generators [(0, true),(0, true)] [] relation0
theorem link000008 : Link H generators [] [(0, true),(0, true)] := by
  exact symm link000007
theorem link000009 : Link H generators [(0, false)] [(0, true),(0, true),(0, false)] := by
  exact right link000008 [(0, false)]
theorem link000010 : Link H generators [(0, false)] [(0, true)] := by
  exact reduce_endpoints link000009
theorem link000011 : Link H generators [(1, true)] [(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000012 : Link H generators [(1, true),(1, false)] [(1, true),(1, false)] := by
  exact right link000011 [(1, false)]
theorem link000013 : Link H generators [] [] := by
  exact reduce_endpoints link000012
theorem link000014 : Link H generators [(1, true),(1, true)] [(1, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000015 : Link H generators [(1, true),(1, true),(1, false)] [(1, true),(1, true),(1, false)] := by
  exact right link000014 [(1, false)]
theorem link000016 : Link H generators [(1, true)] [(1, true)] := by
  exact reduce_endpoints link000015
theorem link000017 : Link H generators [(1, true),(1, true),(1, true),(1, true),(1, true)] [(1, true)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true)] relation1
theorem link000018 : Link H generators [(1, true),(1, true),(1, true),(1, true),(1, true),(1, false),(1, false)] [(1, true),(1, false),(1, false)] := by
  exact right link000017 [(1, false),(1, false)]
theorem link000019 : Link H generators [(1, true),(1, true),(1, true)] [(1, false)] := by
  exact reduce_endpoints link000018
theorem link000020 : Link H generators [(1, true),(1, true),(1, true)] [(0, true)] := by
  exact trans link000019 link000006
theorem link000021 : Link H generators [(0, true)] [(1, true),(1, true),(1, true)] := by
  exact symm link000020
theorem link000022 : Link H generators [(0, true),(1, false)] [(1, true),(1, true),(1, true),(1, false)] := by
  exact right link000021 [(1, false)]
theorem link000023 : Link H generators [(0, true),(1, false)] [(1, true),(1, true)] := by
  exact reduce_endpoints link000022
theorem link000024 : Link H generators [(1, true),(0, true)] [(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000025 : Link H generators [(1, true),(0, true),(0, false)] [(1, true),(0, true),(0, false)] := by
  exact right link000024 [(0, false)]
theorem link000026 : Link H generators [(1, true)] [(1, true)] := by
  exact reduce_endpoints link000025
theorem link000027 : Link H generators [(1, true),(0, true),(0, true)] [(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true)] relation0
theorem link000028 : Link H generators [(1, true)] [(1, true),(0, true),(0, true)] := by
  exact symm link000027
theorem link000029 : Link H generators [(1, true),(0, false)] [(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000028 [(0, false)]
theorem link000030 : Link H generators [(1, true),(0, false)] [(1, true),(0, true)] := by
  exact reduce_endpoints link000029
theorem link000031 : Link H generators [(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000032 : Link H generators [(1, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(0, false)] := by
  exact right link000031 [(0, false)]
theorem link000033 : Link H generators [(1, true),(1, true)] [(1, true),(1, true)] := by
  exact reduce_endpoints link000032
theorem link000034 : Link H generators [(1, true),(1, true),(0, true),(0, true)] [(1, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true)] relation0
theorem link000035 : Link H generators [(1, true),(1, true)] [(1, true),(1, true),(0, true),(0, true)] := by
  exact symm link000034
theorem link000036 : Link H generators [(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000035 [(0, false)]
theorem link000037 : Link H generators [(1, true),(1, true),(0, false)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000036
theorem link000038 : Link H generators [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000039 : Link H generators [(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000038 [(1, false)]
theorem link000040 : Link H generators [(1, true),(0, true)] [(1, true),(0, true)] := by
  exact reduce_endpoints link000039
theorem link000041 : Link H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000042 : Link H generators [(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000041 [(1, true)]
theorem link000043 : Link H generators [(1, true),(0, true)] [(1, true),(0, true)] := by
  exact reduce_endpoints link000042
theorem link000044 : Link H generators [(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000045 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000044 [(1, true)]
theorem link000046 : Link H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000045
theorem link000047 : Link H generators [(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false)] relation1
theorem link000048 : Link H generators [(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000047
theorem link000049 : Link H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000048
theorem link000050 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000049 [(1, false),(1, false),(1, false),(1, false)]
theorem link000051 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000050
theorem link000052 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000051 [(1, true),(1, true)]
theorem link000053 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000052
theorem link000054 : Link H generators [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000053
theorem link000055 : Link H generators [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000054 [(1, true)]
theorem link000056 : Link H generators [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000055
theorem link000057 : Link H generators [(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000058 : Link H generators [(1, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000057 [(1, false)]
theorem link000059 : Link H generators [(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000058
theorem link000060 : Link H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000061 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000060 [(1, true)]
theorem link000062 : Link H generators [(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000061
theorem link000063 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000064 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000063 [(1, true)]
theorem link000065 : Link H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000064
theorem link000066 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false)] relation1
theorem link000067 : Link H generators [(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000066
theorem link000068 : Link H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000067
theorem link000069 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000068 [(1, false),(1, false),(1, false),(1, false)]
theorem link000070 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000069
theorem link000071 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000070 [(1, true),(1, true)]
theorem link000072 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000071
theorem link000073 : Link H generators [(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000072
theorem link000074 : Link H generators [(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000073 [(1, true)]
theorem link000075 : Link H generators [(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000074
theorem link000076 : Link H generators [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000077 : Link H generators [(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000076 [(0, false)]
theorem link000078 : Link H generators [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000077
theorem link000079 : Link H generators [(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true)] relation0
theorem link000080 : Link H generators [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000079
theorem link000081 : Link H generators [(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000080 [(0, false)]
theorem link000082 : Link H generators [(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000081
theorem link000083 : Link H generators [(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000084 : Link H generators [(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000083 [(0, false)]
theorem link000085 : Link H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000084
theorem link000086 : Link H generators [(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false)] relation0
theorem link000087 : Link H generators [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000086
theorem link000088 : Link H generators [(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000087 [(0, false)]
theorem link000089 : Link H generators [(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000088
theorem link000090 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000091 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link000090 [(0, false)]
theorem link000092 : Link H generators [(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000091
theorem link000093 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false)] relation0
theorem link000094 : Link H generators [(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link000093
theorem link000095 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000094 [(0, false)]
theorem link000096 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000095
theorem link000097 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000098 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000097 [(0, false)]
theorem link000099 : Link H generators [(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000098
theorem link000100 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true)] relation0
theorem link000101 : Link H generators [(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000100
theorem link000102 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000101 [(0, false)]
theorem link000103 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000102
theorem link000104 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000105 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000104 [(0, false)]
theorem link000106 : Link H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000105
theorem link000107 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false)] relation0
theorem link000108 : Link H generators [(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000107
theorem link000109 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000108 [(0, false)]
theorem link000110 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000109
theorem link000111 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000112 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link000111 [(0, false)]
theorem link000113 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000112
theorem link000114 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link000115 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link000114
theorem link000116 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000115 [(0, false)]
theorem link000117 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000116
theorem link000118 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000119 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000118 [(1, false)]
theorem link000120 : Link H generators [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000119
theorem link000121 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000122 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000121 [(1, true)]
theorem link000123 : Link H generators [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000122
theorem link000124 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000125 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000124 [(1, true)]
theorem link000126 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000125
theorem link000127 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000128 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000127
theorem link000129 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000128
theorem link000130 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000129 [(1, false),(1, false),(1, false),(1, false)]
theorem link000131 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000130
theorem link000132 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000131 [(1, true),(1, true)]
theorem link000133 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000132
theorem link000134 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000133
theorem link000135 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000134 [(1, true)]
theorem link000136 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000135
theorem link000137 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000138 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000137 [(1, false)]
theorem link000139 : Link H generators [(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000138
theorem link000140 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000141 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000140 [(1, true)]
theorem link000142 : Link H generators [(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000141
theorem link000143 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000144 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000143 [(1, true)]
theorem link000145 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000144
theorem link000146 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000147 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000146
theorem link000148 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000147
theorem link000149 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000148 [(1, false),(1, false),(1, false),(1, false)]
theorem link000150 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000149
theorem link000151 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000150 [(1, true),(1, true)]
theorem link000152 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000151
theorem link000153 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000152
theorem link000154 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000153 [(1, true)]
theorem link000155 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000154
theorem link000156 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000157 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000156 [(1, false)]
theorem link000158 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000157
theorem link000159 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000160 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000159 [(1, true)]
theorem link000161 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000160
theorem link000162 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000163 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000162 [(1, false)]
theorem link000164 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000163
theorem link000165 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000166 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000165 [(1, true)]
theorem link000167 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000166
theorem link000168 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link000169 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000168
theorem link000170 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000169
theorem link000171 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000170 [(1, false),(1, false),(1, false),(1, false)]
theorem link000172 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000171
theorem link000173 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000172 [(1, true),(1, true)]
theorem link000174 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000173
theorem link000175 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000174
theorem link000176 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000175 [(1, true)]
theorem link000177 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000176
theorem link000178 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000179 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000178 [(1, true)]
theorem link000180 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000179
theorem link000181 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000182 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000181 [(1, true)]
theorem link000183 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000182
theorem link000184 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000185 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000184
theorem link000186 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000185
theorem link000187 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000186 [(1, false),(1, false),(1, false),(1, false)]
theorem link000188 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000187
theorem link000189 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000188 [(1, true),(1, true)]
theorem link000190 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000189
theorem link000191 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000190
theorem link000192 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000191 [(1, true)]
theorem link000193 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000192
theorem link000194 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000195 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000194 [(1, false)]
theorem link000196 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000195
theorem link000197 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000198 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000197 [(1, true)]
theorem link000199 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000198
theorem link000200 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000201 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000200 [(1, true)]
theorem link000202 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000201
theorem link000203 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000204 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000203
theorem link000205 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000204
theorem link000206 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000205 [(1, false),(1, false),(1, false),(1, false)]
theorem link000207 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000206
theorem link000208 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000207 [(1, true),(1, true)]
theorem link000209 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000208
theorem link000210 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000209
theorem link000211 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000210 [(1, true)]
theorem link000212 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000211
theorem link000213 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000214 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000213 [(1, false)]
theorem link000215 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000214
theorem link000216 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000217 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000216 [(1, true)]
theorem link000218 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000217
theorem link000219 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000220 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000219 [(1, true)]
theorem link000221 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000220
theorem link000222 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link000223 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000222
theorem link000224 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000223
theorem link000225 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000224 [(1, false),(1, false),(1, false),(1, false)]
theorem link000226 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000225
theorem link000227 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000226 [(1, true),(1, true)]
theorem link000228 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000227
theorem link000229 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000228
theorem link000230 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000229 [(1, true)]
theorem link000231 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000230
theorem link000232 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000114 [(1, true)]
theorem link000233 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000232
theorem link000234 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000233 [(1, true)]
theorem link000235 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000234
theorem link000236 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(0, true)] := by
  exact right link000235 [(0, true)]
theorem link000237 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true)] := by
  exact trans link000236 link000034
theorem link000238 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(1, true)] := by
  exact right link000237 [(1, true)]
theorem link000239 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(0, true)] := by
  exact trans link000238 link000020
theorem link000240 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(0, true),(1, true)] := by
  exact right link000239 [(1, true)]
theorem link000241 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [] := by
  exact trans link000240 link000003
theorem link000242 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(0, true)] := by
  exact right link000241 [(0, true)]
theorem link000243 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(0, true),(1, true)] := by
  exact right link000242 [(1, true)]
theorem link000244 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [] := by
  exact trans link000243 link000003
theorem link000245 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true)] := by
  exact right link000244 [(1, true)]
theorem link000246 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true)] := by
  exact right link000245 [(0, true)]
theorem link000247 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] := by
  exact right link000246 [(1, true)]
theorem link000248 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] := by
  exact right link000247 [(1, true)]
theorem link000249 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link000248 link000056
theorem link000250 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact right link000249 [(0, true)]
theorem link000251 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact right link000250 [(1, true)]
theorem link000252 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact right link000251 [(1, true)]
theorem link000253 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact trans link000252 link000177
theorem link000254 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact relator H generators [(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] relation3
theorem link000255 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000254

end SymmetricSubgroupAsymptotics.M11OldCosetCover
