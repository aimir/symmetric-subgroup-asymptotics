module
public import SymmetricSubgroupAsymptotics.ONPresentationNestedRecovery
public import SymmetricSubgroupAsymptotics.ONPresentationRecovery1Point0
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00
open SymmetricSubgroupAsymptotics.ONPresentationNestedRecovery
theorem p000 : recoveryCheck 1 0 = true := by exact SymmetricSubgroupAsymptotics.ONPresentationRecovery1Point0.p000

theorem p001 : recoveryCheck 1 1 = true := by decide +kernel

theorem p002 : recoveryCheck 1 2 = true := by decide +kernel

theorem p003 : recoveryCheck 1 3 = true := by decide +kernel

theorem p004 : recoveryCheck 1 4 = true := by decide +kernel

theorem p005 : recoveryCheck 1 5 = true := by decide +kernel

theorem p006 : recoveryCheck 1 6 = true := by decide +kernel

theorem p007 : recoveryCheck 1 7 = true := by decide +kernel

theorem p008 : recoveryCheck 1 8 = true := by decide +kernel

theorem p009 : recoveryCheck 1 9 = true := by decide +kernel

theorem p010 : recoveryCheck 1 10 = true := by decide +kernel

theorem p011 : recoveryCheck 1 11 = true := by decide +kernel

theorem p012 : recoveryCheck 1 12 = true := by decide +kernel

theorem p013 : recoveryCheck 1 13 = true := by decide +kernel
end SymmetricSubgroupAsymptotics.ONPresentationRecovery1Batch00
end
