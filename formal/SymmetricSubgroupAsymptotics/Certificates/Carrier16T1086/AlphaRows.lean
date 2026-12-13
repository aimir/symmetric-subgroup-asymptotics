module

public import SymmetricSubgroupAsymptotics.Certificates.Carrier16T1086.AlphaData
section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked000 : ∀ i : Fin 1024,
    (0 : ℕ) ≤ i.val → i.val < 32 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked000 : ∀ i : Fin 1024,
    (0 : ℕ) ≤ i.val → i.val < 32 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked000 : ∀ i : Fin 1024,
    (0 : ℕ) ≤ i.val → i.val < 32 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked001 : ∀ i : Fin 1024,
    (32 : ℕ) ≤ i.val → i.val < 64 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked001 : ∀ i : Fin 1024,
    (32 : ℕ) ≤ i.val → i.val < 64 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked001 : ∀ i : Fin 1024,
    (32 : ℕ) ≤ i.val → i.val < 64 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked002 : ∀ i : Fin 1024,
    (64 : ℕ) ≤ i.val → i.val < 96 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked002 : ∀ i : Fin 1024,
    (64 : ℕ) ≤ i.val → i.val < 96 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked002 : ∀ i : Fin 1024,
    (64 : ℕ) ≤ i.val → i.val < 96 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked003 : ∀ i : Fin 1024,
    (96 : ℕ) ≤ i.val → i.val < 128 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked003 : ∀ i : Fin 1024,
    (96 : ℕ) ≤ i.val → i.val < 128 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked003 : ∀ i : Fin 1024,
    (96 : ℕ) ≤ i.val → i.val < 128 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked004 : ∀ i : Fin 1024,
    (128 : ℕ) ≤ i.val → i.val < 160 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked004 : ∀ i : Fin 1024,
    (128 : ℕ) ≤ i.val → i.val < 160 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked004 : ∀ i : Fin 1024,
    (128 : ℕ) ≤ i.val → i.val < 160 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked005 : ∀ i : Fin 1024,
    (160 : ℕ) ≤ i.val → i.val < 192 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked005 : ∀ i : Fin 1024,
    (160 : ℕ) ≤ i.val → i.val < 192 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked005 : ∀ i : Fin 1024,
    (160 : ℕ) ≤ i.val → i.val < 192 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked006 : ∀ i : Fin 1024,
    (192 : ℕ) ≤ i.val → i.val < 224 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked006 : ∀ i : Fin 1024,
    (192 : ℕ) ≤ i.val → i.val < 224 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked006 : ∀ i : Fin 1024,
    (192 : ℕ) ≤ i.val → i.val < 224 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked007 : ∀ i : Fin 1024,
    (224 : ℕ) ≤ i.val → i.val < 256 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked007 : ∀ i : Fin 1024,
    (224 : ℕ) ≤ i.val → i.val < 256 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked007 : ∀ i : Fin 1024,
    (224 : ℕ) ≤ i.val → i.val < 256 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked008 : ∀ i : Fin 1024,
    (256 : ℕ) ≤ i.val → i.val < 288 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked008 : ∀ i : Fin 1024,
    (256 : ℕ) ≤ i.val → i.val < 288 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked008 : ∀ i : Fin 1024,
    (256 : ℕ) ≤ i.val → i.val < 288 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked009 : ∀ i : Fin 1024,
    (288 : ℕ) ≤ i.val → i.val < 320 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked009 : ∀ i : Fin 1024,
    (288 : ℕ) ≤ i.val → i.val < 320 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked009 : ∀ i : Fin 1024,
    (288 : ℕ) ≤ i.val → i.val < 320 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked010 : ∀ i : Fin 1024,
    (320 : ℕ) ≤ i.val → i.val < 352 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked010 : ∀ i : Fin 1024,
    (320 : ℕ) ≤ i.val → i.val < 352 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked010 : ∀ i : Fin 1024,
    (320 : ℕ) ≤ i.val → i.val < 352 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked011 : ∀ i : Fin 1024,
    (352 : ℕ) ≤ i.val → i.val < 384 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked011 : ∀ i : Fin 1024,
    (352 : ℕ) ≤ i.val → i.val < 384 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked011 : ∀ i : Fin 1024,
    (352 : ℕ) ≤ i.val → i.val < 384 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked012 : ∀ i : Fin 1024,
    (384 : ℕ) ≤ i.val → i.val < 416 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked012 : ∀ i : Fin 1024,
    (384 : ℕ) ≤ i.val → i.val < 416 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked012 : ∀ i : Fin 1024,
    (384 : ℕ) ≤ i.val → i.val < 416 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked013 : ∀ i : Fin 1024,
    (416 : ℕ) ≤ i.val → i.val < 448 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked013 : ∀ i : Fin 1024,
    (416 : ℕ) ≤ i.val → i.val < 448 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked013 : ∀ i : Fin 1024,
    (416 : ℕ) ≤ i.val → i.val < 448 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked014 : ∀ i : Fin 1024,
    (448 : ℕ) ≤ i.val → i.val < 480 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked014 : ∀ i : Fin 1024,
    (448 : ℕ) ≤ i.val → i.val < 480 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked014 : ∀ i : Fin 1024,
    (448 : ℕ) ≤ i.val → i.val < 480 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked015 : ∀ i : Fin 1024,
    (480 : ℕ) ≤ i.val → i.val < 512 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked015 : ∀ i : Fin 1024,
    (480 : ℕ) ≤ i.val → i.val < 512 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked015 : ∀ i : Fin 1024,
    (480 : ℕ) ≤ i.val → i.val < 512 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked016 : ∀ i : Fin 1024,
    (512 : ℕ) ≤ i.val → i.val < 544 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked016 : ∀ i : Fin 1024,
    (512 : ℕ) ≤ i.val → i.val < 544 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked016 : ∀ i : Fin 1024,
    (512 : ℕ) ≤ i.val → i.val < 544 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked017 : ∀ i : Fin 1024,
    (544 : ℕ) ≤ i.val → i.val < 576 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked017 : ∀ i : Fin 1024,
    (544 : ℕ) ≤ i.val → i.val < 576 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked017 : ∀ i : Fin 1024,
    (544 : ℕ) ≤ i.val → i.val < 576 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked018 : ∀ i : Fin 1024,
    (576 : ℕ) ≤ i.val → i.val < 608 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked018 : ∀ i : Fin 1024,
    (576 : ℕ) ≤ i.val → i.val < 608 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked018 : ∀ i : Fin 1024,
    (576 : ℕ) ≤ i.val → i.val < 608 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked019 : ∀ i : Fin 1024,
    (608 : ℕ) ≤ i.val → i.val < 640 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked019 : ∀ i : Fin 1024,
    (608 : ℕ) ≤ i.val → i.val < 640 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked019 : ∀ i : Fin 1024,
    (608 : ℕ) ≤ i.val → i.val < 640 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked020 : ∀ i : Fin 1024,
    (640 : ℕ) ≤ i.val → i.val < 672 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked020 : ∀ i : Fin 1024,
    (640 : ℕ) ≤ i.val → i.val < 672 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked020 : ∀ i : Fin 1024,
    (640 : ℕ) ≤ i.val → i.val < 672 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked021 : ∀ i : Fin 1024,
    (672 : ℕ) ≤ i.val → i.val < 704 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked021 : ∀ i : Fin 1024,
    (672 : ℕ) ≤ i.val → i.val < 704 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked021 : ∀ i : Fin 1024,
    (672 : ℕ) ≤ i.val → i.val < 704 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked022 : ∀ i : Fin 1024,
    (704 : ℕ) ≤ i.val → i.val < 736 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked022 : ∀ i : Fin 1024,
    (704 : ℕ) ≤ i.val → i.val < 736 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked022 : ∀ i : Fin 1024,
    (704 : ℕ) ≤ i.val → i.val < 736 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked023 : ∀ i : Fin 1024,
    (736 : ℕ) ≤ i.val → i.val < 768 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked023 : ∀ i : Fin 1024,
    (736 : ℕ) ≤ i.val → i.val < 768 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked023 : ∀ i : Fin 1024,
    (736 : ℕ) ≤ i.val → i.val < 768 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked024 : ∀ i : Fin 1024,
    (768 : ℕ) ≤ i.val → i.val < 800 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked024 : ∀ i : Fin 1024,
    (768 : ℕ) ≤ i.val → i.val < 800 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked024 : ∀ i : Fin 1024,
    (768 : ℕ) ≤ i.val → i.val < 800 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked025 : ∀ i : Fin 1024,
    (800 : ℕ) ≤ i.val → i.val < 832 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked025 : ∀ i : Fin 1024,
    (800 : ℕ) ≤ i.val → i.val < 832 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked025 : ∀ i : Fin 1024,
    (800 : ℕ) ≤ i.val → i.val < 832 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked026 : ∀ i : Fin 1024,
    (832 : ℕ) ≤ i.val → i.val < 864 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked026 : ∀ i : Fin 1024,
    (832 : ℕ) ≤ i.val → i.val < 864 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked026 : ∀ i : Fin 1024,
    (832 : ℕ) ≤ i.val → i.val < 864 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked027 : ∀ i : Fin 1024,
    (864 : ℕ) ≤ i.val → i.val < 896 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked027 : ∀ i : Fin 1024,
    (864 : ℕ) ≤ i.val → i.val < 896 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked027 : ∀ i : Fin 1024,
    (864 : ℕ) ≤ i.val → i.val < 896 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked028 : ∀ i : Fin 1024,
    (896 : ℕ) ≤ i.val → i.val < 928 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked028 : ∀ i : Fin 1024,
    (896 : ℕ) ≤ i.val → i.val < 928 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked028 : ∀ i : Fin 1024,
    (896 : ℕ) ≤ i.val → i.val < 928 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked029 : ∀ i : Fin 1024,
    (928 : ℕ) ≤ i.val → i.val < 960 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked029 : ∀ i : Fin 1024,
    (928 : ℕ) ≤ i.val → i.val < 960 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked029 : ∀ i : Fin 1024,
    (928 : ℕ) ≤ i.val → i.val < 960 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked030 : ∀ i : Fin 1024,
    (960 : ℕ) ≤ i.val → i.val < 992 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked030 : ∀ i : Fin 1024,
    (960 : ℕ) ≤ i.val → i.val < 992 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked030 : ∀ i : Fin 1024,
    (960 : ℕ) ≤ i.val → i.val < 992 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end

section

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaNextChecked031 : ∀ i : Fin 1024,
    (992 : ℕ) ≤ i.val → i.val < 1024 → ∀ j : Fin 4, (alphaSource ((alphaNextTable i)[j.val]!), alphaTarget ((alphaNextTable i)[j.val]!)) = (alphaSource i, alphaTarget i) * (fun j => (alphaGenerators j, alphaImages j)) j := by decide +kernel

theorem alphaWordsChecked031 : ∀ i : Fin 1024,
    (992 : ℕ) ≤ i.val → i.val < 1024 → (alphaSource i, alphaTarget i) = ((alphaWordTable i).map (fun j => (alphaGenerators j, alphaImages j))).prod := by decide +kernel

theorem alphaFirstKernelChecked031 : ∀ i : Fin 1024,
    (992 : ℕ) ≤ i.val → i.val < 1024 → alphaSource i = 1 → alphaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086

end
end

end
