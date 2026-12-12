import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0003

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link001024 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact trans link001023 link000082
theorem link001025 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001024 [(1, false)]
theorem link001026 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact right link001025 [(1, false)]
theorem link001027 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link001026 [(0, false)]
theorem link001028 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link001027 link000391
theorem link001029 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact right link001028 [(1, false)]
theorem link001030 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact right link001029 [(1, false)]
theorem link001031 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link001030 [(0, false)]
theorem link001032 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link001031 link000880
theorem link001033 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] relation3
theorem link001034 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001033
theorem link001035 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact right link001034 [(0, true)]
theorem link001036 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact right link001035 [(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)]
theorem link001037 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact reduce_endpoints link001036
theorem link001038 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link001037 link001032
theorem link001039 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact symm link001038
theorem link001040 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, false)] := by
  exact right link001039 [(1, false)]
theorem link001041 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001040
theorem link001042 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001043 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001042 [(1, true)]
theorem link001044 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001043
theorem link001045 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] relation1
theorem link001046 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true)] := by
  exact symm link001045
theorem link001047 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001046 [(1, false),(1, false),(1, false),(1, false)]
theorem link001048 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001047
theorem link001049 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact right link001048 [(1, true),(1, true)]
theorem link001050 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link001049
theorem link001051 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link001050 link001038
theorem link001052 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact symm link001051
theorem link001053 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001052 [(1, true)]
theorem link001054 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001053
theorem link001055 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001056 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001055 [(0, false)]
theorem link001057 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link001056
theorem link001058 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link001059 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link001058
theorem link001060 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link001059 [(0, false)]
theorem link001061 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001060
theorem link001062 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001063 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001062 [(0, false)]
theorem link001064 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001063
theorem link001065 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] relation0
theorem link001066 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link001065
theorem link001067 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001066 [(0, false)]
theorem link001068 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001067
theorem link001069 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001070 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001069 [(0, false)]
theorem link001071 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001070
theorem link001072 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link001073 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001072
theorem link001074 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001073 [(0, false)]
theorem link001075 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001074
theorem link001076 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001077 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001076 [(0, false)]
theorem link001078 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001077
theorem link001079 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link001080 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link001079
theorem link001081 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001080 [(0, false)]
theorem link001082 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001081
theorem link001083 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001084 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001083 [(0, false)]
theorem link001085 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001084
theorem link001086 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link001087 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001086
theorem link001088 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001087 [(0, false)]
theorem link001089 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001088
theorem link001090 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001091 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001090 [(0, false)]
theorem link001092 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link001091
theorem link001093 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link001094 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link001093
theorem link001095 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link001094 [(0, false)]
theorem link001096 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001095
theorem link001097 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001098 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001097 [(0, false)]
theorem link001099 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001098
theorem link001100 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link001101 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001100
theorem link001102 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001101 [(0, false)]
theorem link001103 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001102
theorem link001104 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001105 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001104 [(0, false)]
theorem link001106 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001105
theorem link001107 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link001108 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link001107
theorem link001109 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link001108 [(0, false)]
theorem link001110 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001109
theorem link001111 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001112 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001111 [(0, false)]
theorem link001113 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001112
theorem link001114 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link001115 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link001114
theorem link001116 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001115 [(0, false)]
theorem link001117 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001116
theorem link001118 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001119 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001118 [(1, false)]
theorem link001120 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001119
theorem link001121 : Link H generators [(1, true),(1, true),(1, true),(0, false)] [(0, true),(0, false)] := by
  exact right link000020 [(0, false)]
theorem link001122 : Link H generators [(1, true),(1, true),(1, true),(0, false)] [] := by
  exact reduce_endpoints link001121
theorem link001123 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false)] [(1, false)] := by
  exact right link001122 [(1, false)]
theorem link001124 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false)] [(0, true)] := by
  exact trans link001123 link000006
theorem link001125 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false)] [(0, true),(1, false)] := by
  exact right link001124 [(1, false)]
theorem link001126 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false)] [(1, true),(1, true)] := by
  exact trans link001125 link000023
theorem link001127 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, false)] := by
  exact right link001126 [(0, false)]
theorem link001128 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true)] := by
  exact trans link001127 link000037
theorem link001129 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact right link001128 [(1, false)]
theorem link001130 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, false)] := by
  exact right link001129 [(0, false)]
theorem link001131 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link001130 link000110
theorem link001132 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link001131 [(1, true)]
theorem link001133 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact right link001132 [(0, false)]
theorem link001134 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link001133 link000447
theorem link001135 : Link H generators [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001134 [(1, false)]
theorem link001136 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] relation4
theorem link001137 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001136
theorem link001138 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact right link001137 [(0, true)]
theorem link001139 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] := by
  exact right link001138 [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)]
theorem link001140 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] := by
  exact reduce_endpoints link001139
theorem link001141 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link001140 link001135
theorem link001142 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact symm link001141
theorem link001143 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001142 [(0, false)]
theorem link001144 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001143
theorem link001145 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001114 [(1, true)]
theorem link001146 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001145
theorem link001147 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact right link001146 [(0, true)]
theorem link001148 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link001147 link000437
theorem link001149 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link001148 [(1, true)]
theorem link001150 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001149
theorem link001151 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact right link001150 [(0, true)]
theorem link001152 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact trans link001151 link000100
theorem link001153 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link001152 [(1, false)]
theorem link001154 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001153
theorem link001155 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(0, true)] := by
  exact right link001154 [(0, true)]
theorem link001156 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true)] := by
  exact trans link001155 link000034
theorem link001157 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(1, true)] := by
  exact right link001156 [(1, true)]
theorem link001158 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(0, true)] := by
  exact trans link001157 link000020
theorem link001159 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(0, true),(0, true)] := by
  exact right link001158 [(0, true)]
theorem link001160 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [] := by
  exact trans link001159 link000007
theorem link001161 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true)] := by
  exact right link001160 [(1, true)]
theorem link001162 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true)] := by
  exact right link001161 [(1, true)]
theorem link001163 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true)] := by
  exact right link001162 [(0, true)]
theorem link001164 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact right link001163 [(1, false)]
theorem link001165 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact right link001164 [(0, true)]
theorem link001166 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link001165 [(1, true)]
theorem link001167 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact right link001166 [(0, true)]
theorem link001168 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001167 [(1, false)]
theorem link001169 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] relation4
theorem link001170 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact symm link001169
theorem link001171 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact right link001170 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)]
theorem link001172 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001171
theorem link001173 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001172 [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
theorem link001174 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001173
theorem link001175 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link001174 link001168
theorem link001176 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact symm link001175
theorem link001177 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false),(0, true)] := by
  exact right link001176 [(0, true)]
theorem link001178 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001177
theorem link001179 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link001180 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001179
theorem link001181 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001180 [(0, false)]
theorem link001182 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001181
theorem link001183 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001184 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001183 [(0, false)]
theorem link001185 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001184
theorem link001186 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link001187 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001186
theorem link001188 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001187 [(0, false)]
theorem link001189 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001188
theorem link001190 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001191 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001190 [(0, false)]
theorem link001192 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001191
theorem link001193 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link001194 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link001193
theorem link001195 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link001194 [(0, false)]
theorem link001196 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001195
theorem link001197 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001198 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001197 [(0, false)]
theorem link001199 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001198
theorem link001200 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link001201 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link001200
theorem link001202 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001201 [(0, false)]
theorem link001203 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001202
theorem link001204 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001205 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001204 [(0, false)]
theorem link001206 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001205
theorem link001207 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link001208 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001207
theorem link001209 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001208 [(0, false)]
theorem link001210 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001209
theorem link001211 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001212 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001211 [(0, false)]
theorem link001213 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001212
theorem link001214 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link001215 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link001214
theorem link001216 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link001215 [(0, false)]
theorem link001217 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001216
theorem link001218 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001219 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001218 [(0, false)]
theorem link001220 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001219
theorem link001221 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link001222 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link001221
theorem link001223 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001222 [(0, false)]
theorem link001224 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001223
theorem link001225 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001226 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001225 [(0, false)]
theorem link001227 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001226
theorem link001228 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link001229 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link001228
theorem link001230 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link001229 [(0, false)]
theorem link001231 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001230
theorem link001232 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001233 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001232 [(1, false)]
theorem link001234 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001233
theorem link001235 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000783 [(1, false)]
theorem link001236 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001235
theorem link001237 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link001236 [(0, false)]
theorem link001238 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001237
theorem link001239 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link001238 [(1, false)]
theorem link001240 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact trans link001239 link000209
theorem link001241 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001240 [(1, false)]
theorem link001242 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001241
theorem link001243 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001242 [(0, false)]
theorem link001244 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001243
theorem link001245 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact right link001244 [(1, false)]
theorem link001246 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link001245 [(1, false)]
theorem link001247 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact trans link001246 link000072
theorem link001248 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, false)] := by
  exact right link001247 [(0, false)]
theorem link001249 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact trans link001248 link000103
theorem link001250 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001249 [(1, false)]
theorem link001251 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact right link001250 [(1, false)]
theorem link001252 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link001251 [(0, false)]
theorem link001253 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact trans link001252 link000347
theorem link001254 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001253 [(1, false)]
theorem link001255 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001254
theorem link001256 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact right link001255 [(1, false)]
theorem link001257 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] := by
  exact right link001256 [(0, false)]
theorem link001258 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link001257 link000852
theorem link001259 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] relation3
theorem link001260 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001259
theorem link001261 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact right link001260 [(0, true)]
theorem link001262 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact right link001261 [(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)]
theorem link001263 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact reduce_endpoints link001262
theorem link001264 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link001263 link001258
theorem link001265 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact symm link001264
theorem link001266 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, false)] := by
  exact right link001265 [(1, false)]
theorem link001267 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001266
theorem link001268 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001269 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001268 [(1, true)]
theorem link001270 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001269
theorem link001271 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] relation1
theorem link001272 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true)] := by
  exact symm link001271
theorem link001273 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001272 [(1, false),(1, false),(1, false),(1, false)]
theorem link001274 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001273
theorem link001275 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact right link001274 [(1, true),(1, true)]
theorem link001276 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link001275
theorem link001277 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link001276 link001264
theorem link001278 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact symm link001277
theorem link001279 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001278 [(1, true)]

end SymmetricSubgroupAsymptotics.M11OldCosetCover
