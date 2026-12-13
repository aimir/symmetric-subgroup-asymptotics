module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationNestedRecovery
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRecoveryBatch
import Mathlib.Tactic.IntervalCases
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRecovery1Batch10
section

public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationRecovery0Closed
open SymmetricSubgroupAsymptotics.ONPresentationNestedRecovery
theorem all_points : ∀ t < 154, recoveryCheck 0 t = true := by
  intro t ht
  interval_cases t
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p000
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p001
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p002
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p003
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p004
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p005
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p006
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p007
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p008
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p009
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p010
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p011
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p012
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch00.p013
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p014
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p015
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p016
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p017
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p018
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p019
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p020
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p021
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p022
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p023
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p024
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p025
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p026
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch01.p027
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p028
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p029
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p030
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p031
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p032
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p033
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p034
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p035
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p036
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p037
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p038
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p039
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p040
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch02.p041
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p042
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p043
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p044
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p045
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p046
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p047
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p048
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p049
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p050
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p051
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p052
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p053
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p054
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch03.p055
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p056
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p057
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p058
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p059
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p060
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p061
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p062
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p063
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p064
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p065
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p066
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p067
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p068
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch04.p069
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p070
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p071
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p072
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p073
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p074
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p075
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p076
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p077
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p078
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p079
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p080
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p081
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p082
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch05.p083
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p084
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p085
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p086
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p087
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p088
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p089
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p090
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p091
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p092
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p093
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p094
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p095
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p096
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch06.p097
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p098
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p099
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p100
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p101
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p102
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p103
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p104
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p105
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p106
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p107
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p108
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p109
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p110
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch07.p111
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p112
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p113
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p114
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p115
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p116
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p117
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p118
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p119
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p120
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p121
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p122
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p123
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p124
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch08.p125
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p126
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p127
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p128
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p129
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p130
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p131
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p132
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p133
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p134
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p135
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p136
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p137
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p138
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch09.p139
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p140
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p141
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p142
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p143
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p144
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p145
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p146
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p147
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p148
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p149
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p150
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p151
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p152
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery0Batch10.p153

theorem recovery : CFSG.Sporadic.Bridge.wordProd
    SymmetricSubgroupAsymptotics.ONPresentationWordAlgebra.image
    (((CFSG.Sporadic.Bridge.ONGPL.Native.surjWords ())[0]!).map
      SymmetricSubgroupAsymptotics.ONPresentationWordAlgebra.signedPair) = CFSG.Sporadic.ON.ga := by
  simpa using recovery_of_all (⟨0, by decide⟩ : Fin 2) all_points
end SymmetricSubgroupAsymptotics.ONPresentationRecovery0Closed
end

end

section

public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationRecovery1Closed
open SymmetricSubgroupAsymptotics.ONPresentationNestedRecovery
theorem all_points : ∀ t < 154, recoveryCheck 1 t = true := by
  intro t ht
  interval_cases t
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p000
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p001
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p002
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p003
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p004
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p005
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p006
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p007
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p008
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p009
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p010
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p011
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p012
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00.p013
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p014
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p015
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p016
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p017
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p018
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p019
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p020
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p021
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p022
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p023
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p024
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p025
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p026
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch01.p027
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p028
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p029
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p030
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p031
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p032
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p033
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p034
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p035
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p036
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p037
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p038
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p039
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p040
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch02.p041
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p042
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p043
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p044
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p045
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p046
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p047
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p048
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p049
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p050
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p051
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p052
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p053
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p054
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch03.p055
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p056
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p057
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p058
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p059
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p060
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p061
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p062
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p063
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p064
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p065
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p066
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p067
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p068
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch04.p069
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p070
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p071
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p072
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p073
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p074
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p075
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p076
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p077
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p078
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p079
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p080
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p081
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p082
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch05.p083
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p084
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p085
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p086
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p087
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p088
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p089
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p090
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p091
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p092
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p093
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p094
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p095
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p096
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch06.p097
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p098
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p099
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p100
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p101
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p102
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p103
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p104
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p105
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p106
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p107
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p108
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p109
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p110
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch07.p111
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p112
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p113
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p114
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p115
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p116
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p117
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p118
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p119
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p120
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p121
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p122
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p123
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p124
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch08.p125
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p126
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p127
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p128
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p129
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p130
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p131
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p132
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p133
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p134
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p135
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p136
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p137
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p138
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch09.p139
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p140
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p141
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p142
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p143
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p144
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p145
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p146
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p147
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p148
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p149
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p150
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p151
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p152
  · exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch10.p153

theorem recovery : CFSG.Sporadic.Bridge.wordProd
    SymmetricSubgroupAsymptotics.ONPresentationWordAlgebra.image
    (((CFSG.Sporadic.Bridge.ONGPL.Native.surjWords ())[1]!).map
      SymmetricSubgroupAsymptotics.ONPresentationWordAlgebra.signedPair) = CFSG.Sporadic.ON.gb := by
  simpa using recovery_of_all (⟨1, by decide⟩ : Fin 2) all_points
end SymmetricSubgroupAsymptotics.ONPresentationRecovery1Closed
end

end
