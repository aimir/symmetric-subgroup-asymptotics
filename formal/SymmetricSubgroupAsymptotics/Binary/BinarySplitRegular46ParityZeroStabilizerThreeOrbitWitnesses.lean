import SymmetricSubgroupAsymptotics.Binary.BinarySplitRegular46ParityZeroStabilizerCountData
import SymmetricSubgroupAsymptotics.Binary.BinarySplitRegular46ParityZeroStabilizerCodeThreeOrbitWitness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer

private theorem quotient_codes_surjective :
    Function.Surjective (fun n : Fin 256 => binaryVectorOfMask 8 n.val) := by
  change ∀ c : Fin 8 → ZMod 2, ∃ n : Fin 256, binaryVectorOfMask 8 n.val = c
  decide +kernel

theorem exists_three_literal_rows (c : Fin 8 → ZMod 2) (hc : c ≠ 0) :
    ∃ u : Fin 3 → Fin 128,
      (∀ i, topPermutation (u i) ∈ BinaryEightOriginalRowActions.regularH) ∧
      (∀ i, destinationOffset (u i) ∈ (BinaryRegularEightNaturalRegistry.charts 46).2.space) ∧
      (∀ i j : Fin 3, i ≠ j →
        rowAction (u i) (sectionMap c) - rowAction (u j) (sectionMap c) ∉ radical.space) := by
  obtain ⟨n,rfl⟩ := quotient_codes_surjective c
  fin_cases n
  · exact False.elim (hc (by decide +kernel))
  · exact ⟨orbitRows_code_1, top_mem_code_1, offset_mem_code_1, orbit_separated_code_1⟩
  · exact ⟨orbitRows_code_2, top_mem_code_2, offset_mem_code_2, orbit_separated_code_2⟩
  · exact ⟨orbitRows_code_3, top_mem_code_3, offset_mem_code_3, orbit_separated_code_3⟩
  · exact ⟨orbitRows_code_4, top_mem_code_4, offset_mem_code_4, orbit_separated_code_4⟩
  · exact ⟨orbitRows_code_5, top_mem_code_5, offset_mem_code_5, orbit_separated_code_5⟩
  · exact ⟨orbitRows_code_6, top_mem_code_6, offset_mem_code_6, orbit_separated_code_6⟩
  · exact ⟨orbitRows_code_7, top_mem_code_7, offset_mem_code_7, orbit_separated_code_7⟩
  · exact ⟨orbitRows_code_8, top_mem_code_8, offset_mem_code_8, orbit_separated_code_8⟩
  · exact ⟨orbitRows_code_9, top_mem_code_9, offset_mem_code_9, orbit_separated_code_9⟩
  · exact ⟨orbitRows_code_10, top_mem_code_10, offset_mem_code_10, orbit_separated_code_10⟩
  · exact ⟨orbitRows_code_11, top_mem_code_11, offset_mem_code_11, orbit_separated_code_11⟩
  · exact ⟨orbitRows_code_12, top_mem_code_12, offset_mem_code_12, orbit_separated_code_12⟩
  · exact ⟨orbitRows_code_13, top_mem_code_13, offset_mem_code_13, orbit_separated_code_13⟩
  · exact ⟨orbitRows_code_14, top_mem_code_14, offset_mem_code_14, orbit_separated_code_14⟩
  · exact ⟨orbitRows_code_15, top_mem_code_15, offset_mem_code_15, orbit_separated_code_15⟩
  · exact ⟨orbitRows_code_16, top_mem_code_16, offset_mem_code_16, orbit_separated_code_16⟩
  · exact ⟨orbitRows_code_17, top_mem_code_17, offset_mem_code_17, orbit_separated_code_17⟩
  · exact ⟨orbitRows_code_18, top_mem_code_18, offset_mem_code_18, orbit_separated_code_18⟩
  · exact ⟨orbitRows_code_19, top_mem_code_19, offset_mem_code_19, orbit_separated_code_19⟩
  · exact ⟨orbitRows_code_20, top_mem_code_20, offset_mem_code_20, orbit_separated_code_20⟩
  · exact ⟨orbitRows_code_21, top_mem_code_21, offset_mem_code_21, orbit_separated_code_21⟩
  · exact ⟨orbitRows_code_22, top_mem_code_22, offset_mem_code_22, orbit_separated_code_22⟩
  · exact ⟨orbitRows_code_23, top_mem_code_23, offset_mem_code_23, orbit_separated_code_23⟩
  · exact ⟨orbitRows_code_24, top_mem_code_24, offset_mem_code_24, orbit_separated_code_24⟩
  · exact ⟨orbitRows_code_25, top_mem_code_25, offset_mem_code_25, orbit_separated_code_25⟩
  · exact ⟨orbitRows_code_26, top_mem_code_26, offset_mem_code_26, orbit_separated_code_26⟩
  · exact ⟨orbitRows_code_27, top_mem_code_27, offset_mem_code_27, orbit_separated_code_27⟩
  · exact ⟨orbitRows_code_28, top_mem_code_28, offset_mem_code_28, orbit_separated_code_28⟩
  · exact ⟨orbitRows_code_29, top_mem_code_29, offset_mem_code_29, orbit_separated_code_29⟩
  · exact ⟨orbitRows_code_30, top_mem_code_30, offset_mem_code_30, orbit_separated_code_30⟩
  · exact ⟨orbitRows_code_31, top_mem_code_31, offset_mem_code_31, orbit_separated_code_31⟩
  · exact ⟨orbitRows_code_32, top_mem_code_32, offset_mem_code_32, orbit_separated_code_32⟩
  · exact ⟨orbitRows_code_33, top_mem_code_33, offset_mem_code_33, orbit_separated_code_33⟩
  · exact ⟨orbitRows_code_34, top_mem_code_34, offset_mem_code_34, orbit_separated_code_34⟩
  · exact ⟨orbitRows_code_35, top_mem_code_35, offset_mem_code_35, orbit_separated_code_35⟩
  · exact ⟨orbitRows_code_36, top_mem_code_36, offset_mem_code_36, orbit_separated_code_36⟩
  · exact ⟨orbitRows_code_37, top_mem_code_37, offset_mem_code_37, orbit_separated_code_37⟩
  · exact ⟨orbitRows_code_38, top_mem_code_38, offset_mem_code_38, orbit_separated_code_38⟩
  · exact ⟨orbitRows_code_39, top_mem_code_39, offset_mem_code_39, orbit_separated_code_39⟩
  · exact ⟨orbitRows_code_40, top_mem_code_40, offset_mem_code_40, orbit_separated_code_40⟩
  · exact ⟨orbitRows_code_41, top_mem_code_41, offset_mem_code_41, orbit_separated_code_41⟩
  · exact ⟨orbitRows_code_42, top_mem_code_42, offset_mem_code_42, orbit_separated_code_42⟩
  · exact ⟨orbitRows_code_43, top_mem_code_43, offset_mem_code_43, orbit_separated_code_43⟩
  · exact ⟨orbitRows_code_44, top_mem_code_44, offset_mem_code_44, orbit_separated_code_44⟩
  · exact ⟨orbitRows_code_45, top_mem_code_45, offset_mem_code_45, orbit_separated_code_45⟩
  · exact ⟨orbitRows_code_46, top_mem_code_46, offset_mem_code_46, orbit_separated_code_46⟩
  · exact ⟨orbitRows_code_47, top_mem_code_47, offset_mem_code_47, orbit_separated_code_47⟩
  · exact ⟨orbitRows_code_48, top_mem_code_48, offset_mem_code_48, orbit_separated_code_48⟩
  · exact ⟨orbitRows_code_49, top_mem_code_49, offset_mem_code_49, orbit_separated_code_49⟩
  · exact ⟨orbitRows_code_50, top_mem_code_50, offset_mem_code_50, orbit_separated_code_50⟩
  · exact ⟨orbitRows_code_51, top_mem_code_51, offset_mem_code_51, orbit_separated_code_51⟩
  · exact ⟨orbitRows_code_52, top_mem_code_52, offset_mem_code_52, orbit_separated_code_52⟩
  · exact ⟨orbitRows_code_53, top_mem_code_53, offset_mem_code_53, orbit_separated_code_53⟩
  · exact ⟨orbitRows_code_54, top_mem_code_54, offset_mem_code_54, orbit_separated_code_54⟩
  · exact ⟨orbitRows_code_55, top_mem_code_55, offset_mem_code_55, orbit_separated_code_55⟩
  · exact ⟨orbitRows_code_56, top_mem_code_56, offset_mem_code_56, orbit_separated_code_56⟩
  · exact ⟨orbitRows_code_57, top_mem_code_57, offset_mem_code_57, orbit_separated_code_57⟩
  · exact ⟨orbitRows_code_58, top_mem_code_58, offset_mem_code_58, orbit_separated_code_58⟩
  · exact ⟨orbitRows_code_59, top_mem_code_59, offset_mem_code_59, orbit_separated_code_59⟩
  · exact ⟨orbitRows_code_60, top_mem_code_60, offset_mem_code_60, orbit_separated_code_60⟩
  · exact ⟨orbitRows_code_61, top_mem_code_61, offset_mem_code_61, orbit_separated_code_61⟩
  · exact ⟨orbitRows_code_62, top_mem_code_62, offset_mem_code_62, orbit_separated_code_62⟩
  · exact ⟨orbitRows_code_63, top_mem_code_63, offset_mem_code_63, orbit_separated_code_63⟩
  · exact ⟨orbitRows_code_64, top_mem_code_64, offset_mem_code_64, orbit_separated_code_64⟩
  · exact ⟨orbitRows_code_65, top_mem_code_65, offset_mem_code_65, orbit_separated_code_65⟩
  · exact ⟨orbitRows_code_66, top_mem_code_66, offset_mem_code_66, orbit_separated_code_66⟩
  · exact ⟨orbitRows_code_67, top_mem_code_67, offset_mem_code_67, orbit_separated_code_67⟩
  · exact ⟨orbitRows_code_68, top_mem_code_68, offset_mem_code_68, orbit_separated_code_68⟩
  · exact ⟨orbitRows_code_69, top_mem_code_69, offset_mem_code_69, orbit_separated_code_69⟩
  · exact ⟨orbitRows_code_70, top_mem_code_70, offset_mem_code_70, orbit_separated_code_70⟩
  · exact ⟨orbitRows_code_71, top_mem_code_71, offset_mem_code_71, orbit_separated_code_71⟩
  · exact ⟨orbitRows_code_72, top_mem_code_72, offset_mem_code_72, orbit_separated_code_72⟩
  · exact ⟨orbitRows_code_73, top_mem_code_73, offset_mem_code_73, orbit_separated_code_73⟩
  · exact ⟨orbitRows_code_74, top_mem_code_74, offset_mem_code_74, orbit_separated_code_74⟩
  · exact ⟨orbitRows_code_75, top_mem_code_75, offset_mem_code_75, orbit_separated_code_75⟩
  · exact ⟨orbitRows_code_76, top_mem_code_76, offset_mem_code_76, orbit_separated_code_76⟩
  · exact ⟨orbitRows_code_77, top_mem_code_77, offset_mem_code_77, orbit_separated_code_77⟩
  · exact ⟨orbitRows_code_78, top_mem_code_78, offset_mem_code_78, orbit_separated_code_78⟩
  · exact ⟨orbitRows_code_79, top_mem_code_79, offset_mem_code_79, orbit_separated_code_79⟩
  · exact ⟨orbitRows_code_80, top_mem_code_80, offset_mem_code_80, orbit_separated_code_80⟩
  · exact ⟨orbitRows_code_81, top_mem_code_81, offset_mem_code_81, orbit_separated_code_81⟩
  · exact ⟨orbitRows_code_82, top_mem_code_82, offset_mem_code_82, orbit_separated_code_82⟩
  · exact ⟨orbitRows_code_83, top_mem_code_83, offset_mem_code_83, orbit_separated_code_83⟩
  · exact ⟨orbitRows_code_84, top_mem_code_84, offset_mem_code_84, orbit_separated_code_84⟩
  · exact ⟨orbitRows_code_85, top_mem_code_85, offset_mem_code_85, orbit_separated_code_85⟩
  · exact ⟨orbitRows_code_86, top_mem_code_86, offset_mem_code_86, orbit_separated_code_86⟩
  · exact ⟨orbitRows_code_87, top_mem_code_87, offset_mem_code_87, orbit_separated_code_87⟩
  · exact ⟨orbitRows_code_88, top_mem_code_88, offset_mem_code_88, orbit_separated_code_88⟩
  · exact ⟨orbitRows_code_89, top_mem_code_89, offset_mem_code_89, orbit_separated_code_89⟩
  · exact ⟨orbitRows_code_90, top_mem_code_90, offset_mem_code_90, orbit_separated_code_90⟩
  · exact ⟨orbitRows_code_91, top_mem_code_91, offset_mem_code_91, orbit_separated_code_91⟩
  · exact ⟨orbitRows_code_92, top_mem_code_92, offset_mem_code_92, orbit_separated_code_92⟩
  · exact ⟨orbitRows_code_93, top_mem_code_93, offset_mem_code_93, orbit_separated_code_93⟩
  · exact ⟨orbitRows_code_94, top_mem_code_94, offset_mem_code_94, orbit_separated_code_94⟩
  · exact ⟨orbitRows_code_95, top_mem_code_95, offset_mem_code_95, orbit_separated_code_95⟩
  · exact ⟨orbitRows_code_96, top_mem_code_96, offset_mem_code_96, orbit_separated_code_96⟩
  · exact ⟨orbitRows_code_97, top_mem_code_97, offset_mem_code_97, orbit_separated_code_97⟩
  · exact ⟨orbitRows_code_98, top_mem_code_98, offset_mem_code_98, orbit_separated_code_98⟩
  · exact ⟨orbitRows_code_99, top_mem_code_99, offset_mem_code_99, orbit_separated_code_99⟩
  · exact ⟨orbitRows_code_100, top_mem_code_100, offset_mem_code_100, orbit_separated_code_100⟩
  · exact ⟨orbitRows_code_101, top_mem_code_101, offset_mem_code_101, orbit_separated_code_101⟩
  · exact ⟨orbitRows_code_102, top_mem_code_102, offset_mem_code_102, orbit_separated_code_102⟩
  · exact ⟨orbitRows_code_103, top_mem_code_103, offset_mem_code_103, orbit_separated_code_103⟩
  · exact ⟨orbitRows_code_104, top_mem_code_104, offset_mem_code_104, orbit_separated_code_104⟩
  · exact ⟨orbitRows_code_105, top_mem_code_105, offset_mem_code_105, orbit_separated_code_105⟩
  · exact ⟨orbitRows_code_106, top_mem_code_106, offset_mem_code_106, orbit_separated_code_106⟩
  · exact ⟨orbitRows_code_107, top_mem_code_107, offset_mem_code_107, orbit_separated_code_107⟩
  · exact ⟨orbitRows_code_108, top_mem_code_108, offset_mem_code_108, orbit_separated_code_108⟩
  · exact ⟨orbitRows_code_109, top_mem_code_109, offset_mem_code_109, orbit_separated_code_109⟩
  · exact ⟨orbitRows_code_110, top_mem_code_110, offset_mem_code_110, orbit_separated_code_110⟩
  · exact ⟨orbitRows_code_111, top_mem_code_111, offset_mem_code_111, orbit_separated_code_111⟩
  · exact ⟨orbitRows_code_112, top_mem_code_112, offset_mem_code_112, orbit_separated_code_112⟩
  · exact ⟨orbitRows_code_113, top_mem_code_113, offset_mem_code_113, orbit_separated_code_113⟩
  · exact ⟨orbitRows_code_114, top_mem_code_114, offset_mem_code_114, orbit_separated_code_114⟩
  · exact ⟨orbitRows_code_115, top_mem_code_115, offset_mem_code_115, orbit_separated_code_115⟩
  · exact ⟨orbitRows_code_116, top_mem_code_116, offset_mem_code_116, orbit_separated_code_116⟩
  · exact ⟨orbitRows_code_117, top_mem_code_117, offset_mem_code_117, orbit_separated_code_117⟩
  · exact ⟨orbitRows_code_118, top_mem_code_118, offset_mem_code_118, orbit_separated_code_118⟩
  · exact ⟨orbitRows_code_119, top_mem_code_119, offset_mem_code_119, orbit_separated_code_119⟩
  · exact ⟨orbitRows_code_120, top_mem_code_120, offset_mem_code_120, orbit_separated_code_120⟩
  · exact ⟨orbitRows_code_121, top_mem_code_121, offset_mem_code_121, orbit_separated_code_121⟩
  · exact ⟨orbitRows_code_122, top_mem_code_122, offset_mem_code_122, orbit_separated_code_122⟩
  · exact ⟨orbitRows_code_123, top_mem_code_123, offset_mem_code_123, orbit_separated_code_123⟩
  · exact ⟨orbitRows_code_124, top_mem_code_124, offset_mem_code_124, orbit_separated_code_124⟩
  · exact ⟨orbitRows_code_125, top_mem_code_125, offset_mem_code_125, orbit_separated_code_125⟩
  · exact ⟨orbitRows_code_126, top_mem_code_126, offset_mem_code_126, orbit_separated_code_126⟩
  · exact ⟨orbitRows_code_127, top_mem_code_127, offset_mem_code_127, orbit_separated_code_127⟩
  · exact ⟨orbitRows_code_128, top_mem_code_128, offset_mem_code_128, orbit_separated_code_128⟩
  · exact ⟨orbitRows_code_129, top_mem_code_129, offset_mem_code_129, orbit_separated_code_129⟩
  · exact ⟨orbitRows_code_130, top_mem_code_130, offset_mem_code_130, orbit_separated_code_130⟩
  · exact ⟨orbitRows_code_131, top_mem_code_131, offset_mem_code_131, orbit_separated_code_131⟩
  · exact ⟨orbitRows_code_132, top_mem_code_132, offset_mem_code_132, orbit_separated_code_132⟩
  · exact ⟨orbitRows_code_133, top_mem_code_133, offset_mem_code_133, orbit_separated_code_133⟩
  · exact ⟨orbitRows_code_134, top_mem_code_134, offset_mem_code_134, orbit_separated_code_134⟩
  · exact ⟨orbitRows_code_135, top_mem_code_135, offset_mem_code_135, orbit_separated_code_135⟩
  · exact ⟨orbitRows_code_136, top_mem_code_136, offset_mem_code_136, orbit_separated_code_136⟩
  · exact ⟨orbitRows_code_137, top_mem_code_137, offset_mem_code_137, orbit_separated_code_137⟩
  · exact ⟨orbitRows_code_138, top_mem_code_138, offset_mem_code_138, orbit_separated_code_138⟩
  · exact ⟨orbitRows_code_139, top_mem_code_139, offset_mem_code_139, orbit_separated_code_139⟩
  · exact ⟨orbitRows_code_140, top_mem_code_140, offset_mem_code_140, orbit_separated_code_140⟩
  · exact ⟨orbitRows_code_141, top_mem_code_141, offset_mem_code_141, orbit_separated_code_141⟩
  · exact ⟨orbitRows_code_142, top_mem_code_142, offset_mem_code_142, orbit_separated_code_142⟩
  · exact ⟨orbitRows_code_143, top_mem_code_143, offset_mem_code_143, orbit_separated_code_143⟩
  · exact ⟨orbitRows_code_144, top_mem_code_144, offset_mem_code_144, orbit_separated_code_144⟩
  · exact ⟨orbitRows_code_145, top_mem_code_145, offset_mem_code_145, orbit_separated_code_145⟩
  · exact ⟨orbitRows_code_146, top_mem_code_146, offset_mem_code_146, orbit_separated_code_146⟩
  · exact ⟨orbitRows_code_147, top_mem_code_147, offset_mem_code_147, orbit_separated_code_147⟩
  · exact ⟨orbitRows_code_148, top_mem_code_148, offset_mem_code_148, orbit_separated_code_148⟩
  · exact ⟨orbitRows_code_149, top_mem_code_149, offset_mem_code_149, orbit_separated_code_149⟩
  · exact ⟨orbitRows_code_150, top_mem_code_150, offset_mem_code_150, orbit_separated_code_150⟩
  · exact ⟨orbitRows_code_151, top_mem_code_151, offset_mem_code_151, orbit_separated_code_151⟩
  · exact ⟨orbitRows_code_152, top_mem_code_152, offset_mem_code_152, orbit_separated_code_152⟩
  · exact ⟨orbitRows_code_153, top_mem_code_153, offset_mem_code_153, orbit_separated_code_153⟩
  · exact ⟨orbitRows_code_154, top_mem_code_154, offset_mem_code_154, orbit_separated_code_154⟩
  · exact ⟨orbitRows_code_155, top_mem_code_155, offset_mem_code_155, orbit_separated_code_155⟩
  · exact ⟨orbitRows_code_156, top_mem_code_156, offset_mem_code_156, orbit_separated_code_156⟩
  · exact ⟨orbitRows_code_157, top_mem_code_157, offset_mem_code_157, orbit_separated_code_157⟩
  · exact ⟨orbitRows_code_158, top_mem_code_158, offset_mem_code_158, orbit_separated_code_158⟩
  · exact ⟨orbitRows_code_159, top_mem_code_159, offset_mem_code_159, orbit_separated_code_159⟩
  · exact ⟨orbitRows_code_160, top_mem_code_160, offset_mem_code_160, orbit_separated_code_160⟩
  · exact ⟨orbitRows_code_161, top_mem_code_161, offset_mem_code_161, orbit_separated_code_161⟩
  · exact ⟨orbitRows_code_162, top_mem_code_162, offset_mem_code_162, orbit_separated_code_162⟩
  · exact ⟨orbitRows_code_163, top_mem_code_163, offset_mem_code_163, orbit_separated_code_163⟩
  · exact ⟨orbitRows_code_164, top_mem_code_164, offset_mem_code_164, orbit_separated_code_164⟩
  · exact ⟨orbitRows_code_165, top_mem_code_165, offset_mem_code_165, orbit_separated_code_165⟩
  · exact ⟨orbitRows_code_166, top_mem_code_166, offset_mem_code_166, orbit_separated_code_166⟩
  · exact ⟨orbitRows_code_167, top_mem_code_167, offset_mem_code_167, orbit_separated_code_167⟩
  · exact ⟨orbitRows_code_168, top_mem_code_168, offset_mem_code_168, orbit_separated_code_168⟩
  · exact ⟨orbitRows_code_169, top_mem_code_169, offset_mem_code_169, orbit_separated_code_169⟩
  · exact ⟨orbitRows_code_170, top_mem_code_170, offset_mem_code_170, orbit_separated_code_170⟩
  · exact ⟨orbitRows_code_171, top_mem_code_171, offset_mem_code_171, orbit_separated_code_171⟩
  · exact ⟨orbitRows_code_172, top_mem_code_172, offset_mem_code_172, orbit_separated_code_172⟩
  · exact ⟨orbitRows_code_173, top_mem_code_173, offset_mem_code_173, orbit_separated_code_173⟩
  · exact ⟨orbitRows_code_174, top_mem_code_174, offset_mem_code_174, orbit_separated_code_174⟩
  · exact ⟨orbitRows_code_175, top_mem_code_175, offset_mem_code_175, orbit_separated_code_175⟩
  · exact ⟨orbitRows_code_176, top_mem_code_176, offset_mem_code_176, orbit_separated_code_176⟩
  · exact ⟨orbitRows_code_177, top_mem_code_177, offset_mem_code_177, orbit_separated_code_177⟩
  · exact ⟨orbitRows_code_178, top_mem_code_178, offset_mem_code_178, orbit_separated_code_178⟩
  · exact ⟨orbitRows_code_179, top_mem_code_179, offset_mem_code_179, orbit_separated_code_179⟩
  · exact ⟨orbitRows_code_180, top_mem_code_180, offset_mem_code_180, orbit_separated_code_180⟩
  · exact ⟨orbitRows_code_181, top_mem_code_181, offset_mem_code_181, orbit_separated_code_181⟩
  · exact ⟨orbitRows_code_182, top_mem_code_182, offset_mem_code_182, orbit_separated_code_182⟩
  · exact ⟨orbitRows_code_183, top_mem_code_183, offset_mem_code_183, orbit_separated_code_183⟩
  · exact ⟨orbitRows_code_184, top_mem_code_184, offset_mem_code_184, orbit_separated_code_184⟩
  · exact ⟨orbitRows_code_185, top_mem_code_185, offset_mem_code_185, orbit_separated_code_185⟩
  · exact ⟨orbitRows_code_186, top_mem_code_186, offset_mem_code_186, orbit_separated_code_186⟩
  · exact ⟨orbitRows_code_187, top_mem_code_187, offset_mem_code_187, orbit_separated_code_187⟩
  · exact ⟨orbitRows_code_188, top_mem_code_188, offset_mem_code_188, orbit_separated_code_188⟩
  · exact ⟨orbitRows_code_189, top_mem_code_189, offset_mem_code_189, orbit_separated_code_189⟩
  · exact ⟨orbitRows_code_190, top_mem_code_190, offset_mem_code_190, orbit_separated_code_190⟩
  · exact ⟨orbitRows_code_191, top_mem_code_191, offset_mem_code_191, orbit_separated_code_191⟩
  · exact ⟨orbitRows_code_192, top_mem_code_192, offset_mem_code_192, orbit_separated_code_192⟩
  · exact ⟨orbitRows_code_193, top_mem_code_193, offset_mem_code_193, orbit_separated_code_193⟩
  · exact ⟨orbitRows_code_194, top_mem_code_194, offset_mem_code_194, orbit_separated_code_194⟩
  · exact ⟨orbitRows_code_195, top_mem_code_195, offset_mem_code_195, orbit_separated_code_195⟩
  · exact ⟨orbitRows_code_196, top_mem_code_196, offset_mem_code_196, orbit_separated_code_196⟩
  · exact ⟨orbitRows_code_197, top_mem_code_197, offset_mem_code_197, orbit_separated_code_197⟩
  · exact ⟨orbitRows_code_198, top_mem_code_198, offset_mem_code_198, orbit_separated_code_198⟩
  · exact ⟨orbitRows_code_199, top_mem_code_199, offset_mem_code_199, orbit_separated_code_199⟩
  · exact ⟨orbitRows_code_200, top_mem_code_200, offset_mem_code_200, orbit_separated_code_200⟩
  · exact ⟨orbitRows_code_201, top_mem_code_201, offset_mem_code_201, orbit_separated_code_201⟩
  · exact ⟨orbitRows_code_202, top_mem_code_202, offset_mem_code_202, orbit_separated_code_202⟩
  · exact ⟨orbitRows_code_203, top_mem_code_203, offset_mem_code_203, orbit_separated_code_203⟩
  · exact ⟨orbitRows_code_204, top_mem_code_204, offset_mem_code_204, orbit_separated_code_204⟩
  · exact ⟨orbitRows_code_205, top_mem_code_205, offset_mem_code_205, orbit_separated_code_205⟩
  · exact ⟨orbitRows_code_206, top_mem_code_206, offset_mem_code_206, orbit_separated_code_206⟩
  · exact ⟨orbitRows_code_207, top_mem_code_207, offset_mem_code_207, orbit_separated_code_207⟩
  · exact ⟨orbitRows_code_208, top_mem_code_208, offset_mem_code_208, orbit_separated_code_208⟩
  · exact ⟨orbitRows_code_209, top_mem_code_209, offset_mem_code_209, orbit_separated_code_209⟩
  · exact ⟨orbitRows_code_210, top_mem_code_210, offset_mem_code_210, orbit_separated_code_210⟩
  · exact ⟨orbitRows_code_211, top_mem_code_211, offset_mem_code_211, orbit_separated_code_211⟩
  · exact ⟨orbitRows_code_212, top_mem_code_212, offset_mem_code_212, orbit_separated_code_212⟩
  · exact ⟨orbitRows_code_213, top_mem_code_213, offset_mem_code_213, orbit_separated_code_213⟩
  · exact ⟨orbitRows_code_214, top_mem_code_214, offset_mem_code_214, orbit_separated_code_214⟩
  · exact ⟨orbitRows_code_215, top_mem_code_215, offset_mem_code_215, orbit_separated_code_215⟩
  · exact ⟨orbitRows_code_216, top_mem_code_216, offset_mem_code_216, orbit_separated_code_216⟩
  · exact ⟨orbitRows_code_217, top_mem_code_217, offset_mem_code_217, orbit_separated_code_217⟩
  · exact ⟨orbitRows_code_218, top_mem_code_218, offset_mem_code_218, orbit_separated_code_218⟩
  · exact ⟨orbitRows_code_219, top_mem_code_219, offset_mem_code_219, orbit_separated_code_219⟩
  · exact ⟨orbitRows_code_220, top_mem_code_220, offset_mem_code_220, orbit_separated_code_220⟩
  · exact ⟨orbitRows_code_221, top_mem_code_221, offset_mem_code_221, orbit_separated_code_221⟩
  · exact ⟨orbitRows_code_222, top_mem_code_222, offset_mem_code_222, orbit_separated_code_222⟩
  · exact ⟨orbitRows_code_223, top_mem_code_223, offset_mem_code_223, orbit_separated_code_223⟩
  · exact ⟨orbitRows_code_224, top_mem_code_224, offset_mem_code_224, orbit_separated_code_224⟩
  · exact ⟨orbitRows_code_225, top_mem_code_225, offset_mem_code_225, orbit_separated_code_225⟩
  · exact ⟨orbitRows_code_226, top_mem_code_226, offset_mem_code_226, orbit_separated_code_226⟩
  · exact ⟨orbitRows_code_227, top_mem_code_227, offset_mem_code_227, orbit_separated_code_227⟩
  · exact ⟨orbitRows_code_228, top_mem_code_228, offset_mem_code_228, orbit_separated_code_228⟩
  · exact ⟨orbitRows_code_229, top_mem_code_229, offset_mem_code_229, orbit_separated_code_229⟩
  · exact ⟨orbitRows_code_230, top_mem_code_230, offset_mem_code_230, orbit_separated_code_230⟩
  · exact ⟨orbitRows_code_231, top_mem_code_231, offset_mem_code_231, orbit_separated_code_231⟩
  · exact ⟨orbitRows_code_232, top_mem_code_232, offset_mem_code_232, orbit_separated_code_232⟩
  · exact ⟨orbitRows_code_233, top_mem_code_233, offset_mem_code_233, orbit_separated_code_233⟩
  · exact ⟨orbitRows_code_234, top_mem_code_234, offset_mem_code_234, orbit_separated_code_234⟩
  · exact ⟨orbitRows_code_235, top_mem_code_235, offset_mem_code_235, orbit_separated_code_235⟩
  · exact ⟨orbitRows_code_236, top_mem_code_236, offset_mem_code_236, orbit_separated_code_236⟩
  · exact ⟨orbitRows_code_237, top_mem_code_237, offset_mem_code_237, orbit_separated_code_237⟩
  · exact ⟨orbitRows_code_238, top_mem_code_238, offset_mem_code_238, orbit_separated_code_238⟩
  · exact ⟨orbitRows_code_239, top_mem_code_239, offset_mem_code_239, orbit_separated_code_239⟩
  · exact ⟨orbitRows_code_240, top_mem_code_240, offset_mem_code_240, orbit_separated_code_240⟩
  · exact ⟨orbitRows_code_241, top_mem_code_241, offset_mem_code_241, orbit_separated_code_241⟩
  · exact ⟨orbitRows_code_242, top_mem_code_242, offset_mem_code_242, orbit_separated_code_242⟩
  · exact ⟨orbitRows_code_243, top_mem_code_243, offset_mem_code_243, orbit_separated_code_243⟩
  · exact ⟨orbitRows_code_244, top_mem_code_244, offset_mem_code_244, orbit_separated_code_244⟩
  · exact ⟨orbitRows_code_245, top_mem_code_245, offset_mem_code_245, orbit_separated_code_245⟩
  · exact ⟨orbitRows_code_246, top_mem_code_246, offset_mem_code_246, orbit_separated_code_246⟩
  · exact ⟨orbitRows_code_247, top_mem_code_247, offset_mem_code_247, orbit_separated_code_247⟩
  · exact ⟨orbitRows_code_248, top_mem_code_248, offset_mem_code_248, orbit_separated_code_248⟩
  · exact ⟨orbitRows_code_249, top_mem_code_249, offset_mem_code_249, orbit_separated_code_249⟩
  · exact ⟨orbitRows_code_250, top_mem_code_250, offset_mem_code_250, orbit_separated_code_250⟩
  · exact ⟨orbitRows_code_251, top_mem_code_251, offset_mem_code_251, orbit_separated_code_251⟩
  · exact ⟨orbitRows_code_252, top_mem_code_252, offset_mem_code_252, orbit_separated_code_252⟩
  · exact ⟨orbitRows_code_253, top_mem_code_253, offset_mem_code_253, orbit_separated_code_253⟩
  · exact ⟨orbitRows_code_254, top_mem_code_254, offset_mem_code_254, orbit_separated_code_254⟩
  · exact ⟨orbitRows_code_255, top_mem_code_255, offset_mem_code_255, orbit_separated_code_255⟩

end SymmetricSubgroupAsymptotics.BinarySplitRegular46ParityZeroStabilizer
