import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesData
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesInputRow0To87
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesInputRow88To183
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesInput168Pilot
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesInputRow184To191
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegular46FullConstantOuterCarriesTargetRow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryRegular46FullConstantOuterCarries

theorem input_basis : ∀ i j, binaryRowFunctional (input i) (Pi.single j 1) =
    inputActual i (Pi.single j 1) := by
  intro i j
  fin_cases i
  · exact input_basis_row_0 j
  · exact input_basis_row_1 j
  · exact input_basis_row_2 j
  · exact input_basis_row_3 j
  · exact input_basis_row_4 j
  · exact input_basis_row_5 j
  · exact input_basis_row_6 j
  · exact input_basis_row_7 j
  · exact input_basis_row_8 j
  · exact input_basis_row_9 j
  · exact input_basis_row_10 j
  · exact input_basis_row_11 j
  · exact input_basis_row_12 j
  · exact input_basis_row_13 j
  · exact input_basis_row_14 j
  · exact input_basis_row_15 j
  · exact input_basis_row_16 j
  · exact input_basis_row_17 j
  · exact input_basis_row_18 j
  · exact input_basis_row_19 j
  · exact input_basis_row_20 j
  · exact input_basis_row_21 j
  · exact input_basis_row_22 j
  · exact input_basis_row_23 j
  · exact input_basis_row_24 j
  · exact input_basis_row_25 j
  · exact input_basis_row_26 j
  · exact input_basis_row_27 j
  · exact input_basis_row_28 j
  · exact input_basis_row_29 j
  · exact input_basis_row_30 j
  · exact input_basis_row_31 j
  · exact input_basis_row_32 j
  · exact input_basis_row_33 j
  · exact input_basis_row_34 j
  · exact input_basis_row_35 j
  · exact input_basis_row_36 j
  · exact input_basis_row_37 j
  · exact input_basis_row_38 j
  · exact input_basis_row_39 j
  · exact input_basis_row_40 j
  · exact input_basis_row_41 j
  · exact input_basis_row_42 j
  · exact input_basis_row_43 j
  · exact input_basis_row_44 j
  · exact input_basis_row_45 j
  · exact input_basis_row_46 j
  · exact input_basis_row_47 j
  · exact input_basis_row_48 j
  · exact input_basis_row_49 j
  · exact input_basis_row_50 j
  · exact input_basis_row_51 j
  · exact input_basis_row_52 j
  · exact input_basis_row_53 j
  · exact input_basis_row_54 j
  · exact input_basis_row_55 j
  · exact input_basis_row_56 j
  · exact input_basis_row_57 j
  · exact input_basis_row_58 j
  · exact input_basis_row_59 j
  · exact input_basis_row_60 j
  · exact input_basis_row_61 j
  · exact input_basis_row_62 j
  · exact input_basis_row_63 j
  · exact input_basis_row_64 j
  · exact input_basis_row_65 j
  · exact input_basis_row_66 j
  · exact input_basis_row_67 j
  · exact input_basis_row_68 j
  · exact input_basis_row_69 j
  · exact input_basis_row_70 j
  · exact input_basis_row_71 j
  · exact input_basis_row_72 j
  · exact input_basis_row_73 j
  · exact input_basis_row_74 j
  · exact input_basis_row_75 j
  · exact input_basis_row_76 j
  · exact input_basis_row_77 j
  · exact input_basis_row_78 j
  · exact input_basis_row_79 j
  · exact input_basis_row_80 j
  · exact input_basis_row_81 j
  · exact input_basis_row_82 j
  · exact input_basis_row_83 j
  · exact input_basis_row_84 j
  · exact input_basis_row_85 j
  · exact input_basis_row_86 j
  · exact input_basis_row_87 j
  · exact input_basis_row_88 j
  · exact input_basis_row_89 j
  · exact input_basis_row_90 j
  · exact input_basis_row_91 j
  · exact input_basis_row_92 j
  · exact input_basis_row_93 j
  · exact input_basis_row_94 j
  · exact input_basis_row_95 j
  · exact input_basis_row_96 j
  · exact input_basis_row_97 j
  · exact input_basis_row_98 j
  · exact input_basis_row_99 j
  · exact input_basis_row_100 j
  · exact input_basis_row_101 j
  · exact input_basis_row_102 j
  · exact input_basis_row_103 j
  · exact input_basis_row_104 j
  · exact input_basis_row_105 j
  · exact input_basis_row_106 j
  · exact input_basis_row_107 j
  · exact input_basis_row_108 j
  · exact input_basis_row_109 j
  · exact input_basis_row_110 j
  · exact input_basis_row_111 j
  · exact input_basis_row_112 j
  · exact input_basis_row_113 j
  · exact input_basis_row_114 j
  · exact input_basis_row_115 j
  · exact input_basis_row_116 j
  · exact input_basis_row_117 j
  · exact input_basis_row_118 j
  · exact input_basis_row_119 j
  · exact input_basis_row_120 j
  · exact input_basis_row_121 j
  · exact input_basis_row_122 j
  · exact input_basis_row_123 j
  · exact input_basis_row_124 j
  · exact input_basis_row_125 j
  · exact input_basis_row_126 j
  · exact input_basis_row_127 j
  · exact input_basis_row_128 j
  · exact input_basis_row_129 j
  · exact input_basis_row_130 j
  · exact input_basis_row_131 j
  · exact input_basis_row_132 j
  · exact input_basis_row_133 j
  · exact input_basis_row_134 j
  · exact input_basis_row_135 j
  · exact input_basis_row_136 j
  · exact input_basis_row_137 j
  · exact input_basis_row_138 j
  · exact input_basis_row_139 j
  · exact input_basis_row_140 j
  · exact input_basis_row_141 j
  · exact input_basis_row_142 j
  · exact input_basis_row_143 j
  · exact input_basis_row_144 j
  · exact input_basis_row_145 j
  · exact input_basis_row_146 j
  · exact input_basis_row_147 j
  · exact input_basis_row_148 j
  · exact input_basis_row_149 j
  · exact input_basis_row_150 j
  · exact input_basis_row_151 j
  · exact input_basis_row_152 j
  · exact input_basis_row_153 j
  · exact input_basis_row_154 j
  · exact input_basis_row_155 j
  · exact input_basis_row_156 j
  · exact input_basis_row_157 j
  · exact input_basis_row_158 j
  · exact input_basis_row_159 j
  · exact input_basis_row_160 j
  · exact input_basis_row_161 j
  · exact input_basis_row_162 j
  · exact input_basis_row_163 j
  · exact input_basis_row_164 j
  · exact input_basis_row_165 j
  · exact input_basis_row_166 j
  · exact input_basis_row_167 j
  · exact input_basis_row_168 j
  · exact input_basis_row_169 j
  · exact input_basis_row_170 j
  · exact input_basis_row_171 j
  · exact input_basis_row_172 j
  · exact input_basis_row_173 j
  · exact input_basis_row_174 j
  · exact input_basis_row_175 j
  · exact input_basis_row_176 j
  · exact input_basis_row_177 j
  · exact input_basis_row_178 j
  · exact input_basis_row_179 j
  · exact input_basis_row_180 j
  · exact input_basis_row_181 j
  · exact input_basis_row_182 j
  · exact input_basis_row_183 j
  · exact input_basis_row_184 j
  · exact input_basis_row_185 j
  · exact input_basis_row_186 j
  · exact input_basis_row_187 j
  · exact input_basis_row_188 j
  · exact input_basis_row_189 j
  · exact input_basis_row_190 j
  · exact input_basis_row_191 j

theorem target_basis : ∀ i j k, binaryRowFunctional (target i j) (Pi.single k 1) =
    targetActual i j (Pi.single k 1) := by
  intro i j k
  fin_cases i <;> fin_cases j
  · exact target_basis_row_0_0 k
  · exact target_basis_row_0_1 k
  · exact target_basis_row_0_2 k
  · exact target_basis_row_0_3 k
  · exact target_basis_row_0_4 k
  · exact target_basis_row_0_5 k
  · exact target_basis_row_0_6 k
  · exact target_basis_row_0_7 k
  · exact target_basis_row_1_0 k
  · exact target_basis_row_1_1 k
  · exact target_basis_row_1_2 k
  · exact target_basis_row_1_3 k
  · exact target_basis_row_1_4 k
  · exact target_basis_row_1_5 k
  · exact target_basis_row_1_6 k
  · exact target_basis_row_1_7 k
  · exact target_basis_row_2_0 k
  · exact target_basis_row_2_1 k
  · exact target_basis_row_2_2 k
  · exact target_basis_row_2_3 k
  · exact target_basis_row_2_4 k
  · exact target_basis_row_2_5 k
  · exact target_basis_row_2_6 k
  · exact target_basis_row_2_7 k
  · exact target_basis_row_3_0 k
  · exact target_basis_row_3_1 k
  · exact target_basis_row_3_2 k
  · exact target_basis_row_3_3 k
  · exact target_basis_row_3_4 k
  · exact target_basis_row_3_5 k
  · exact target_basis_row_3_6 k
  · exact target_basis_row_3_7 k
  · exact target_basis_row_4_0 k
  · exact target_basis_row_4_1 k
  · exact target_basis_row_4_2 k
  · exact target_basis_row_4_3 k
  · exact target_basis_row_4_4 k
  · exact target_basis_row_4_5 k
  · exact target_basis_row_4_6 k
  · exact target_basis_row_4_7 k
  · exact target_basis_row_5_0 k
  · exact target_basis_row_5_1 k
  · exact target_basis_row_5_2 k
  · exact target_basis_row_5_3 k
  · exact target_basis_row_5_4 k
  · exact target_basis_row_5_5 k
  · exact target_basis_row_5_6 k
  · exact target_basis_row_5_7 k

end SymmetricSubgroupAsymptotics.BinaryRegular46FullConstantOuterCarries
