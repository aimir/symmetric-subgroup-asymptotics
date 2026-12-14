module

public import SymmetricSubgroupAsymptotics.Certificates.TopNormals.PilotStates
section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge000Group : Group Source := BinaryTopSource046.group

def child0 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 1) else (if x.index.val < 11 then 2 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 3 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges0 : ∀ x : Source,
    N0.state.liftTests generators x →
    (∀ y, N0.mask y=true → (states (child0 x)).mask y=true) ∧
    (states (child0 x)).mask x=true ∧
    (states (child0 x)).size=N0.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N0.values x≠(1 : Equiv.Perm (Fin 6)) ∧
        N0.values x*N0.values x=1 ∧
        ∀ j : Fin 3, N0.values x*N0.values (generators j).index=
          N0.values (generators j).index*N0.values x) →
      (∀ y : Fin 16, N0.mask ⟨y⟩=true → (states (child0 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child0 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child0 ⟨x⟩)).size=N0.state.size*2 := by
    simp only [states_size,N0.size_checked]
    decide +kernel
  intro x hx
  have ht := (N0.state.liftTests_iff_hom generators x).mp hx
  simp only [N0.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge001Group : Group Source := BinaryTopSource046.group

def child1 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 0) else (if x.index.val < 11 then 6 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 6 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges1 : ∀ x : Source,
    N1.state.liftTests generators x →
    (∀ y, N1.mask y=true → (states (child1 x)).mask y=true) ∧
    (states (child1 x)).mask x=true ∧
    (states (child1 x)).size=N1.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N1.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N1.values x*N1.values x=1 ∧
        ∀ j : Fin 3, N1.values x*N1.values (generators j).index=
          N1.values (generators j).index*N1.values x) →
      (∀ y : Fin 16, N1.mask ⟨y⟩=true → (states (child1 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child1 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child1 ⟨x⟩)).size=N1.state.size*2 := by
    simp only [states_size,N1.size_checked]
    decide +kernel
  intro x hx
  have ht := (N1.state.liftTests_iff_hom generators x).mp hx
  simp only [N1.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge002Group : Group Source := BinaryTopSource046.group

def child2 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 6) else (if x.index.val < 11 then 0 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 6 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges2 : ∀ x : Source,
    N2.state.liftTests generators x →
    (∀ y, N2.mask y=true → (states (child2 x)).mask y=true) ∧
    (states (child2 x)).mask x=true ∧
    (states (child2 x)).size=N2.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N2.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N2.values x*N2.values x=1 ∧
        ∀ j : Fin 3, N2.values x*N2.values (generators j).index=
          N2.values (generators j).index*N2.values x) →
      (∀ y : Fin 16, N2.mask ⟨y⟩=true → (states (child2 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child2 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child2 ⟨x⟩)).size=N2.state.size*2 := by
    simp only [states_size,N2.size_checked]
    decide +kernel
  intro x hx
  have ht := (N2.state.liftTests_iff_hom generators x).mp hx
  simp only [N2.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge003Group : Group Source := BinaryTopSource046.group

def child3 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 10 else 9) else (if x.index.val < 3 then 8 else 7)) else (if x.index.val < 6 then (if x.index.val < 5 then 7 else 8) else (if x.index.val < 7 then 9 else 10))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 5 else 6) else (if x.index.val < 11 then 6 else 5)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 4) else (if x.index.val < 15 then 4 else 0))))

theorem edges3 : ∀ x : Source,
    N3.state.liftTests generators x →
    (∀ y, N3.mask y=true → (states (child3 x)).mask y=true) ∧
    (states (child3 x)).mask x=true ∧
    (states (child3 x)).size=N3.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N3.values x≠(1 : Equiv.Perm (Fin 6)) ∧
        N3.values x*N3.values x=1 ∧
        ∀ j : Fin 3, N3.values x*N3.values (generators j).index=
          N3.values (generators j).index*N3.values x) →
      (∀ y : Fin 16, N3.mask ⟨y⟩=true → (states (child3 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child3 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child3 ⟨x⟩)).size=N3.state.size*2 := by
    simp only [states_size,N3.size_checked]
    decide +kernel
  intro x hx
  have ht := (N3.state.liftTests_iff_hom generators x).mp hx
  simp only [N3.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge004Group : Group Source := BinaryTopSource046.group

def child4 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 13 else 13) else (if x.index.val < 3 then 12 else 12)) else (if x.index.val < 6 then (if x.index.val < 5 then 12 else 12) else (if x.index.val < 7 then 13 else 13))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 11 else 11) else (if x.index.val < 11 then 11 else 11)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges4 : ∀ x : Source,
    N4.state.liftTests generators x →
    (∀ y, N4.mask y=true → (states (child4 x)).mask y=true) ∧
    (states (child4 x)).mask x=true ∧
    (states (child4 x)).size=N4.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N4.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N4.values x*N4.values x=1 ∧
        ∀ j : Fin 3, N4.values x*N4.values (generators j).index=
          N4.values (generators j).index*N4.values x) →
      (∀ y : Fin 16, N4.mask ⟨y⟩=true → (states (child4 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child4 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child4 ⟨x⟩)).size=N4.state.size*2 := by
    simp only [states_size,N4.size_checked]
    decide +kernel
  intro x hx
  have ht := (N4.state.liftTests_iff_hom generators x).mp hx
  simp only [N4.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge005Group : Group Source := BinaryTopSource046.group

def child5 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 15 else 14) else (if x.index.val < 3 then 15 else 14)) else (if x.index.val < 6 then (if x.index.val < 5 then 14 else 15) else (if x.index.val < 7 then 14 else 15))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 11) else (if x.index.val < 11 then 11 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 11) else (if x.index.val < 15 then 11 else 0))))

theorem edges5 : ∀ x : Source,
    N5.state.liftTests generators x →
    (∀ y, N5.mask y=true → (states (child5 x)).mask y=true) ∧
    (states (child5 x)).mask x=true ∧
    (states (child5 x)).size=N5.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N5.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N5.values x*N5.values x=1 ∧
        ∀ j : Fin 3, N5.values x*N5.values (generators j).index=
          N5.values (generators j).index*N5.values x) →
      (∀ y : Fin 16, N5.mask ⟨y⟩=true → (states (child5 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child5 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child5 ⟨x⟩)).size=N5.state.size*2 := by
    simp only [states_size,N5.size_checked]
    decide +kernel
  intro x hx
  have ht := (N5.state.liftTests_iff_hom generators x).mp hx
  simp only [N5.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge006Group : Group Source := BinaryTopSource046.group

def child6 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 16 else 17) else (if x.index.val < 3 then 17 else 16)) else (if x.index.val < 6 then (if x.index.val < 5 then 16 else 17) else (if x.index.val < 7 then 17 else 16))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 11 else 0) else (if x.index.val < 11 then 0 else 11)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 11) else (if x.index.val < 15 then 11 else 0))))

theorem edges6 : ∀ x : Source,
    N6.state.liftTests generators x →
    (∀ y, N6.mask y=true → (states (child6 x)).mask y=true) ∧
    (states (child6 x)).mask x=true ∧
    (states (child6 x)).size=N6.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N6.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N6.values x*N6.values x=1 ∧
        ∀ j : Fin 3, N6.values x*N6.values (generators j).index=
          N6.values (generators j).index*N6.values x) →
      (∀ y : Fin 16, N6.mask ⟨y⟩=true → (states (child6 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child6 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child6 ⟨x⟩)).size=N6.state.size*2 := by
    simp only [states_size,N6.size_checked]
    decide +kernel
  intro x hx
  have ht := (N6.state.liftTests_iff_hom generators x).mp hx
  simp only [N6.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge007Group : Group Source := BinaryTopSource046.group

def child7 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 16 else 14) else (if x.index.val < 3 then 12 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 12) else (if x.index.val < 7 then 14 else 16))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 14 else 16) else (if x.index.val < 11 then 16 else 14)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 12) else (if x.index.val < 15 then 12 else 0))))

theorem edges7 : ∀ x : Source,
    N7.state.liftTests generators x →
    (∀ y, N7.mask y=true → (states (child7 x)).mask y=true) ∧
    (states (child7 x)).mask x=true ∧
    (states (child7 x)).size=N7.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N7.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N7.values x*N7.values x=1 ∧
        ∀ j : Fin 3, N7.values x*N7.values (generators j).index=
          N7.values (generators j).index*N7.values x) →
      (∀ y : Fin 16, N7.mask ⟨y⟩=true → (states (child7 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child7 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child7 ⟨x⟩)).size=N7.state.size*2 := by
    simp only [states_size,N7.size_checked]
    decide +kernel
  intro x hx
  have ht := (N7.state.liftTests_iff_hom generators x).mp hx
  simp only [N7.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge008Group : Group Source := BinaryTopSource046.group

def child8 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 15 else 17) else (if x.index.val < 3 then 0 else 12)) else (if x.index.val < 6 then (if x.index.val < 5 then 12 else 0) else (if x.index.val < 7 then 17 else 15))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 15 else 17) else (if x.index.val < 11 then 17 else 15)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 12) else (if x.index.val < 15 then 12 else 0))))

theorem edges8 : ∀ x : Source,
    N8.state.liftTests generators x →
    (∀ y, N8.mask y=true → (states (child8 x)).mask y=true) ∧
    (states (child8 x)).mask x=true ∧
    (states (child8 x)).size=N8.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N8.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N8.values x*N8.values x=1 ∧
        ∀ j : Fin 3, N8.values x*N8.values (generators j).index=
          N8.values (generators j).index*N8.values x) →
      (∀ y : Fin 16, N8.mask ⟨y⟩=true → (states (child8 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child8 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child8 ⟨x⟩)).size=N8.state.size*2 := by
    simp only [states_size,N8.size_checked]
    decide +kernel
  intro x hx
  have ht := (N8.state.liftTests_iff_hom generators x).mp hx
  simp only [N8.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge009Group : Group Source := BinaryTopSource046.group

def child9 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 13 else 0) else (if x.index.val < 3 then 17 else 14)) else (if x.index.val < 6 then (if x.index.val < 5 then 14 else 17) else (if x.index.val < 7 then 0 else 13))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 14 else 17) else (if x.index.val < 11 then 17 else 14)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 13) else (if x.index.val < 15 then 13 else 0))))

theorem edges9 : ∀ x : Source,
    N9.state.liftTests generators x →
    (∀ y, N9.mask y=true → (states (child9 x)).mask y=true) ∧
    (states (child9 x)).mask x=true ∧
    (states (child9 x)).size=N9.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N9.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N9.values x*N9.values x=1 ∧
        ∀ j : Fin 3, N9.values x*N9.values (generators j).index=
          N9.values (generators j).index*N9.values x) →
      (∀ y : Fin 16, N9.mask ⟨y⟩=true → (states (child9 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child9 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child9 ⟨x⟩)).size=N9.state.size*2 := by
    simp only [states_size,N9.size_checked]
    decide +kernel
  intro x hx
  have ht := (N9.state.liftTests_iff_hom generators x).mp hx
  simp only [N9.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge010Group : Group Source := BinaryTopSource046.group

def child10 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 13) else (if x.index.val < 3 then 15 else 16)) else (if x.index.val < 6 then (if x.index.val < 5 then 16 else 15) else (if x.index.val < 7 then 13 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 15 else 16) else (if x.index.val < 11 then 16 else 15)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 13) else (if x.index.val < 15 then 13 else 0))))

theorem edges10 : ∀ x : Source,
    N10.state.liftTests generators x →
    (∀ y, N10.mask y=true → (states (child10 x)).mask y=true) ∧
    (states (child10 x)).mask x=true ∧
    (states (child10 x)).size=N10.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N10.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N10.values x*N10.values x=1 ∧
        ∀ j : Fin 3, N10.values x*N10.values (generators j).index=
          N10.values (generators j).index*N10.values x) →
      (∀ y : Fin 16, N10.mask ⟨y⟩=true → (states (child10 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child10 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child10 ⟨x⟩)).size=N10.state.size*2 := by
    simp only [states_size,N10.size_checked]
    decide +kernel
  intro x hx
  have ht := (N10.state.liftTests_iff_hom generators x).mp hx
  simp only [N10.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge011Group : Group Source := BinaryTopSource046.group

def child11 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 18 else 18) else (if x.index.val < 3 then 18 else 18)) else (if x.index.val < 6 then (if x.index.val < 5 then 18 else 18) else (if x.index.val < 7 then 18 else 18))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 0) else (if x.index.val < 11 then 0 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges11 : ∀ x : Source,
    N11.state.liftTests generators x →
    (∀ y, N11.mask y=true → (states (child11 x)).mask y=true) ∧
    (states (child11 x)).mask x=true ∧
    (states (child11 x)).size=N11.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N11.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N11.values x*N11.values x=1 ∧
        ∀ j : Fin 3, N11.values x*N11.values (generators j).index=
          N11.values (generators j).index*N11.values x) →
      (∀ y : Fin 16, N11.mask ⟨y⟩=true → (states (child11 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child11 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child11 ⟨x⟩)).size=N11.state.size*2 := by
    simp only [states_size,N11.size_checked]
    decide +kernel
  intro x hx
  have ht := (N11.state.liftTests_iff_hom generators x).mp hx
  simp only [N11.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge012Group : Group Source := BinaryTopSource046.group

def child12 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 18 else 18) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 18 else 18))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 18 else 18) else (if x.index.val < 11 then 18 else 18)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges12 : ∀ x : Source,
    N12.state.liftTests generators x →
    (∀ y, N12.mask y=true → (states (child12 x)).mask y=true) ∧
    (states (child12 x)).mask x=true ∧
    (states (child12 x)).size=N12.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N12.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N12.values x*N12.values x=1 ∧
        ∀ j : Fin 3, N12.values x*N12.values (generators j).index=
          N12.values (generators j).index*N12.values x) →
      (∀ y : Fin 16, N12.mask ⟨y⟩=true → (states (child12 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child12 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child12 ⟨x⟩)).size=N12.state.size*2 := by
    simp only [states_size,N12.size_checked]
    decide +kernel
  intro x hx
  have ht := (N12.state.liftTests_iff_hom generators x).mp hx
  simp only [N12.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge013Group : Group Source := BinaryTopSource046.group

def child13 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 18 else 18)) else (if x.index.val < 6 then (if x.index.val < 5 then 18 else 18) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 18 else 18) else (if x.index.val < 11 then 18 else 18)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges13 : ∀ x : Source,
    N13.state.liftTests generators x →
    (∀ y, N13.mask y=true → (states (child13 x)).mask y=true) ∧
    (states (child13 x)).mask x=true ∧
    (states (child13 x)).size=N13.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N13.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N13.values x*N13.values x=1 ∧
        ∀ j : Fin 3, N13.values x*N13.values (generators j).index=
          N13.values (generators j).index*N13.values x) →
      (∀ y : Fin 16, N13.mask ⟨y⟩=true → (states (child13 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child13 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child13 ⟨x⟩)).size=N13.state.size*2 := by
    simp only [states_size,N13.size_checked]
    decide +kernel
  intro x hx
  have ht := (N13.state.liftTests_iff_hom generators x).mp hx
  simp only [N13.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge014Group : Group Source := BinaryTopSource046.group

def child14 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 18 else 0) else (if x.index.val < 3 then 18 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 18) else (if x.index.val < 7 then 0 else 18))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 18) else (if x.index.val < 11 then 18 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 18) else (if x.index.val < 15 then 18 else 0))))

theorem edges14 : ∀ x : Source,
    N14.state.liftTests generators x →
    (∀ y, N14.mask y=true → (states (child14 x)).mask y=true) ∧
    (states (child14 x)).mask x=true ∧
    (states (child14 x)).size=N14.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N14.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N14.values x*N14.values x=1 ∧
        ∀ j : Fin 3, N14.values x*N14.values (generators j).index=
          N14.values (generators j).index*N14.values x) →
      (∀ y : Fin 16, N14.mask ⟨y⟩=true → (states (child14 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child14 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child14 ⟨x⟩)).size=N14.state.size*2 := by
    simp only [states_size,N14.size_checked]
    decide +kernel
  intro x hx
  have ht := (N14.state.liftTests_iff_hom generators x).mp hx
  simp only [N14.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge015Group : Group Source := BinaryTopSource046.group

def child15 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 18) else (if x.index.val < 3 then 0 else 18)) else (if x.index.val < 6 then (if x.index.val < 5 then 18 else 0) else (if x.index.val < 7 then 18 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 18) else (if x.index.val < 11 then 18 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 18) else (if x.index.val < 15 then 18 else 0))))

theorem edges15 : ∀ x : Source,
    N15.state.liftTests generators x →
    (∀ y, N15.mask y=true → (states (child15 x)).mask y=true) ∧
    (states (child15 x)).mask x=true ∧
    (states (child15 x)).size=N15.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N15.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N15.values x*N15.values x=1 ∧
        ∀ j : Fin 3, N15.values x*N15.values (generators j).index=
          N15.values (generators j).index*N15.values x) →
      (∀ y : Fin 16, N15.mask ⟨y⟩=true → (states (child15 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child15 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child15 ⟨x⟩)).size=N15.state.size*2 := by
    simp only [states_size,N15.size_checked]
    decide +kernel
  intro x hx
  have ht := (N15.state.liftTests_iff_hom generators x).mp hx
  simp only [N15.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge016Group : Group Source := BinaryTopSource046.group

def child16 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 18) else (if x.index.val < 3 then 18 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 18) else (if x.index.val < 7 then 18 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 18 else 0) else (if x.index.val < 11 then 0 else 18)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 18) else (if x.index.val < 15 then 18 else 0))))

theorem edges16 : ∀ x : Source,
    N16.state.liftTests generators x →
    (∀ y, N16.mask y=true → (states (child16 x)).mask y=true) ∧
    (states (child16 x)).mask x=true ∧
    (states (child16 x)).size=N16.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N16.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N16.values x*N16.values x=1 ∧
        ∀ j : Fin 3, N16.values x*N16.values (generators j).index=
          N16.values (generators j).index*N16.values x) →
      (∀ y : Fin 16, N16.mask ⟨y⟩=true → (states (child16 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child16 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child16 ⟨x⟩)).size=N16.state.size*2 := by
    simp only [states_size,N16.size_checked]
    decide +kernel
  intro x hx
  have ht := (N16.state.liftTests_iff_hom generators x).mp hx
  simp only [N16.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge017Group : Group Source := BinaryTopSource046.group

def child17 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 18 else 0) else (if x.index.val < 3 then 0 else 18)) else (if x.index.val < 6 then (if x.index.val < 5 then 18 else 0) else (if x.index.val < 7 then 0 else 18))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 18 else 0) else (if x.index.val < 11 then 0 else 18)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 18) else (if x.index.val < 15 then 18 else 0))))

theorem edges17 : ∀ x : Source,
    N17.state.liftTests generators x →
    (∀ y, N17.mask y=true → (states (child17 x)).mask y=true) ∧
    (states (child17 x)).mask x=true ∧
    (states (child17 x)).size=N17.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N17.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N17.values x*N17.values x=1 ∧
        ∀ j : Fin 3, N17.values x*N17.values (generators j).index=
          N17.values (generators j).index*N17.values x) →
      (∀ y : Fin 16, N17.mask ⟨y⟩=true → (states (child17 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child17 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child17 ⟨x⟩)).size=N17.state.size*2 := by
    simp only [states_size,N17.size_checked]
    decide +kernel
  intro x hx
  have ht := (N17.state.liftTests_iff_hom generators x).mp hx
  simp only [N17.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry046
local instance pilotEdge018Group : Group Source := BinaryTopSource046.group

def child18 (x : Source) : Fin 19 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 0) else (if x.index.val < 11 then 0 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges18 : ∀ x : Source,
    N18.state.liftTests generators x →
    (∀ y, N18.mask y=true → (states (child18 x)).mask y=true) ∧
    (states (child18 x)).mask x=true ∧
    (states (child18 x)).size=N18.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N18.values x≠(1 : Equiv.Perm (Fin 0)) ∧
        N18.values x*N18.values x=1 ∧
        ∀ j : Fin 3, N18.values x*N18.values (generators j).index=
          N18.values (generators j).index*N18.values x) →
      (∀ y : Fin 16, N18.mask ⟨y⟩=true → (states (child18 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child18 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child18 ⟨x⟩)).size=N18.state.size*2 := by
    simp only [states_size,N18.size_checked]
    decide +kernel
  intro x hx
  have ht := (N18.state.liftTests_iff_hom generators x).mp hx
  simp only [N18.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry046

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge000Group : Group Source := BinaryTopSource056.group

def child0 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 1) else (if x.index.val < 11 then 2 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 3 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges0 : ∀ x : Source,
    N0.state.liftTests generators x →
    (∀ y, N0.mask y=true → (states (child0 x)).mask y=true) ∧
    (states (child0 x)).mask x=true ∧
    (states (child0 x)).size=N0.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N0.values x≠(1 : Equiv.Perm (Fin 8)) ∧
        N0.values x*N0.values x=1 ∧
        ∀ j : Fin 2, N0.values x*N0.values (generators j).index=
          N0.values (generators j).index*N0.values x) →
      (∀ y : Fin 16, N0.mask ⟨y⟩=true → (states (child0 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child0 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child0 ⟨x⟩)).size=N0.state.size*2 := by
    simp only [states_size,N0.size_checked]
    decide +kernel
  intro x hx
  have ht := (N0.state.liftTests_iff_hom generators x).mp hx
  simp only [N0.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge001Group : Group Source := BinaryTopSource056.group

def child1 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 0) else (if x.index.val < 11 then 6 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 6 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges1 : ∀ x : Source,
    N1.state.liftTests generators x →
    (∀ y, N1.mask y=true → (states (child1 x)).mask y=true) ∧
    (states (child1 x)).mask x=true ∧
    (states (child1 x)).size=N1.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N1.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N1.values x*N1.values x=1 ∧
        ∀ j : Fin 2, N1.values x*N1.values (generators j).index=
          N1.values (generators j).index*N1.values x) →
      (∀ y : Fin 16, N1.mask ⟨y⟩=true → (states (child1 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child1 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child1 ⟨x⟩)).size=N1.state.size*2 := by
    simp only [states_size,N1.size_checked]
    decide +kernel
  intro x hx
  have ht := (N1.state.liftTests_iff_hom generators x).mp hx
  simp only [N1.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge002Group : Group Source := BinaryTopSource056.group

def child2 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 5 else 6) else (if x.index.val < 11 then 0 else 4)) else (if x.index.val < 14 then (if x.index.val < 13 then 6 else 5) else (if x.index.val < 15 then 4 else 0))))

theorem edges2 : ∀ x : Source,
    N2.state.liftTests generators x →
    (∀ y, N2.mask y=true → (states (child2 x)).mask y=true) ∧
    (states (child2 x)).mask x=true ∧
    (states (child2 x)).size=N2.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N2.values x≠(1 : Equiv.Perm (Fin 6)) ∧
        N2.values x*N2.values x=1 ∧
        ∀ j : Fin 2, N2.values x*N2.values (generators j).index=
          N2.values (generators j).index*N2.values x) →
      (∀ y : Fin 16, N2.mask ⟨y⟩=true → (states (child2 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child2 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child2 ⟨x⟩)).size=N2.state.size*2 := by
    simp only [states_size,N2.size_checked]
    decide +kernel
  intro x hx
  have ht := (N2.state.liftTests_iff_hom generators x).mp hx
  simp only [N2.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge003Group : Group Source := BinaryTopSource056.group

def child3 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 6) else (if x.index.val < 11 then 6 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges3 : ∀ x : Source,
    N3.state.liftTests generators x →
    (∀ y, N3.mask y=true → (states (child3 x)).mask y=true) ∧
    (states (child3 x)).mask x=true ∧
    (states (child3 x)).size=N3.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N3.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N3.values x*N3.values x=1 ∧
        ∀ j : Fin 2, N3.values x*N3.values (generators j).index=
          N3.values (generators j).index*N3.values x) →
      (∀ y : Fin 16, N3.mask ⟨y⟩=true → (states (child3 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child3 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child3 ⟨x⟩)).size=N3.state.size*2 := by
    simp only [states_size,N3.size_checked]
    decide +kernel
  intro x hx
  have ht := (N3.state.liftTests_iff_hom generators x).mp hx
  simp only [N3.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge004Group : Group Source := BinaryTopSource056.group

def child4 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 7 else 7) else (if x.index.val < 11 then 0 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 7 else 7) else (if x.index.val < 15 then 0 else 0))))

theorem edges4 : ∀ x : Source,
    N4.state.liftTests generators x →
    (∀ y, N4.mask y=true → (states (child4 x)).mask y=true) ∧
    (states (child4 x)).mask x=true ∧
    (states (child4 x)).size=N4.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N4.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N4.values x*N4.values x=1 ∧
        ∀ j : Fin 2, N4.values x*N4.values (generators j).index=
          N4.values (generators j).index*N4.values x) →
      (∀ y : Fin 16, N4.mask ⟨y⟩=true → (states (child4 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child4 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child4 ⟨x⟩)).size=N4.state.size*2 := by
    simp only [states_size,N4.size_checked]
    decide +kernel
  intro x hx
  have ht := (N4.state.liftTests_iff_hom generators x).mp hx
  simp only [N4.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge005Group : Group Source := BinaryTopSource056.group

def child5 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 7) else (if x.index.val < 11 then 0 else 7)) else (if x.index.val < 14 then (if x.index.val < 13 then 7 else 0) else (if x.index.val < 15 then 7 else 0))))

theorem edges5 : ∀ x : Source,
    N5.state.liftTests generators x →
    (∀ y, N5.mask y=true → (states (child5 x)).mask y=true) ∧
    (states (child5 x)).mask x=true ∧
    (states (child5 x)).size=N5.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N5.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N5.values x*N5.values x=1 ∧
        ∀ j : Fin 2, N5.values x*N5.values (generators j).index=
          N5.values (generators j).index*N5.values x) →
      (∀ y : Fin 16, N5.mask ⟨y⟩=true → (states (child5 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child5 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child5 ⟨x⟩)).size=N5.state.size*2 := by
    simp only [states_size,N5.size_checked]
    decide +kernel
  intro x hx
  have ht := (N5.state.liftTests_iff_hom generators x).mp hx
  simp only [N5.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge006Group : Group Source := BinaryTopSource056.group

def child6 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 8 else 9) else (if x.index.val < 3 then 9 else 8)) else (if x.index.val < 6 then (if x.index.val < 5 then 9 else 8) else (if x.index.val < 7 then 8 else 9))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 7 else 0) else (if x.index.val < 11 then 0 else 7)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 7) else (if x.index.val < 15 then 7 else 0))))

theorem edges6 : ∀ x : Source,
    N6.state.liftTests generators x →
    (∀ y, N6.mask y=true → (states (child6 x)).mask y=true) ∧
    (states (child6 x)).mask x=true ∧
    (states (child6 x)).size=N6.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N6.values x≠(1 : Equiv.Perm (Fin 4)) ∧
        N6.values x*N6.values x=1 ∧
        ∀ j : Fin 2, N6.values x*N6.values (generators j).index=
          N6.values (generators j).index*N6.values x) →
      (∀ y : Fin 16, N6.mask ⟨y⟩=true → (states (child6 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child6 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child6 ⟨x⟩)).size=N6.state.size*2 := by
    simp only [states_size,N6.size_checked]
    decide +kernel
  intro x hx
  have ht := (N6.state.liftTests_iff_hom generators x).mp hx
  simp only [N6.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge007Group : Group Source := BinaryTopSource056.group

def child7 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 10 else 10) else (if x.index.val < 3 then 10 else 10)) else (if x.index.val < 6 then (if x.index.val < 5 then 10 else 10) else (if x.index.val < 7 then 10 else 10))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 0) else (if x.index.val < 11 then 0 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges7 : ∀ x : Source,
    N7.state.liftTests generators x →
    (∀ y, N7.mask y=true → (states (child7 x)).mask y=true) ∧
    (states (child7 x)).mask x=true ∧
    (states (child7 x)).size=N7.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N7.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N7.values x*N7.values x=1 ∧
        ∀ j : Fin 2, N7.values x*N7.values (generators j).index=
          N7.values (generators j).index*N7.values x) →
      (∀ y : Fin 16, N7.mask ⟨y⟩=true → (states (child7 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child7 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child7 ⟨x⟩)).size=N7.state.size*2 := by
    simp only [states_size,N7.size_checked]
    decide +kernel
  intro x hx
  have ht := (N7.state.liftTests_iff_hom generators x).mp hx
  simp only [N7.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge008Group : Group Source := BinaryTopSource056.group

def child8 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 10) else (if x.index.val < 3 then 10 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 10 else 0) else (if x.index.val < 7 then 0 else 10))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 10 else 0) else (if x.index.val < 11 then 0 else 10)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 10) else (if x.index.val < 15 then 10 else 0))))

theorem edges8 : ∀ x : Source,
    N8.state.liftTests generators x →
    (∀ y, N8.mask y=true → (states (child8 x)).mask y=true) ∧
    (states (child8 x)).mask x=true ∧
    (states (child8 x)).size=N8.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N8.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N8.values x*N8.values x=1 ∧
        ∀ j : Fin 2, N8.values x*N8.values (generators j).index=
          N8.values (generators j).index*N8.values x) →
      (∀ y : Fin 16, N8.mask ⟨y⟩=true → (states (child8 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child8 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child8 ⟨x⟩)).size=N8.state.size*2 := by
    simp only [states_size,N8.size_checked]
    decide +kernel
  intro x hx
  have ht := (N8.state.liftTests_iff_hom generators x).mp hx
  simp only [N8.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge009Group : Group Source := BinaryTopSource056.group

def child9 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 10 else 0) else (if x.index.val < 3 then 0 else 10)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 10) else (if x.index.val < 7 then 10 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 10 else 0) else (if x.index.val < 11 then 0 else 10)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 10) else (if x.index.val < 15 then 10 else 0))))

theorem edges9 : ∀ x : Source,
    N9.state.liftTests generators x →
    (∀ y, N9.mask y=true → (states (child9 x)).mask y=true) ∧
    (states (child9 x)).mask x=true ∧
    (states (child9 x)).size=N9.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N9.values x≠(1 : Equiv.Perm (Fin 2)) ∧
        N9.values x*N9.values x=1 ∧
        ∀ j : Fin 2, N9.values x*N9.values (generators j).index=
          N9.values (generators j).index*N9.values x) →
      (∀ y : Fin 16, N9.mask ⟨y⟩=true → (states (child9 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child9 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child9 ⟨x⟩)).size=N9.state.size*2 := by
    simp only [states_size,N9.size_checked]
    decide +kernel
  intro x hx
  have ht := (N9.state.liftTests_iff_hom generators x).mp hx
  simp only [N9.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryTopRegistry056
local instance pilotEdge010Group : Group Source := BinaryTopSource056.group

def child10 (x : Source) : Fin 11 :=
  (if x.index.val < 8 then (if x.index.val < 4 then (if x.index.val < 2 then (if x.index.val < 1 then 0 else 0) else (if x.index.val < 3 then 0 else 0)) else (if x.index.val < 6 then (if x.index.val < 5 then 0 else 0) else (if x.index.val < 7 then 0 else 0))) else (if x.index.val < 12 then (if x.index.val < 10 then (if x.index.val < 9 then 0 else 0) else (if x.index.val < 11 then 0 else 0)) else (if x.index.val < 14 then (if x.index.val < 13 then 0 else 0) else (if x.index.val < 15 then 0 else 0))))

theorem edges10 : ∀ x : Source,
    N10.state.liftTests generators x →
    (∀ y, N10.mask y=true → (states (child10 x)).mask y=true) ∧
    (states (child10 x)).mask x=true ∧
    (states (child10 x)).size=N10.state.size*2 := by
  have checked : ∀ x : Fin 16,
      (N10.values x≠(1 : Equiv.Perm (Fin 0)) ∧
        N10.values x*N10.values x=1 ∧
        ∀ j : Fin 2, N10.values x*N10.values (generators j).index=
          N10.values (generators j).index*N10.values x) →
      (∀ y : Fin 16, N10.mask ⟨y⟩=true → (states (child10 ⟨x⟩)).mask ⟨y⟩=true) ∧
      (states (child10 ⟨x⟩)).mask ⟨x⟩=true ∧
      (states (child10 ⟨x⟩)).size=N10.state.size*2 := by
    simp only [states_size,N10.size_checked]
    decide +kernel
  intro x hx
  have ht := (N10.state.liftTests_iff_hom generators x).mp hx
  simp only [N10.state_hom_apply] at ht
  have hc := checked x.index ht
  exact ⟨fun y hy => hc.1 y.index hy,hc.2⟩

end SymmetricSubgroupAsymptotics.BinaryTopRegistry056

end
end

end
