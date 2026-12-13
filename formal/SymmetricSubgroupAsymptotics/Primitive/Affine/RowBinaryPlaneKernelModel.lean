import SymmetricSubgroupAsymptotics.Binary.Plane.BinaryPlaneThreeTranslations
import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalQuartetFrame
import SymmetricSubgroupAsymptotics.Binary.Plane.BinaryPlaneAugmentationTranslations
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row27BinaryPlaneKernelModel
open BinaryPlaneThreeTranslations (Plane Model Point)
private def planeLabel : Plane ≃ Fin 4 where
  toFun v := if v 0=0 then (if v 1=0 then 0 else 2) else (if v 1=0 then 1 else 3)
  invFun i := ![![0,0],![1,0],![0,1],![1,1]] i
  left_inv := by decide +kernel
  right_inv := by decide +kernel
 def points : Point ≃ Fin 12 :=
  ((Equiv.prodComm Plane (Fin 3)).trans
    (Equiv.prodCongr (Equiv.refl (Fin 3)) planeLabel)).trans Row27OriginalQuartetFrame.points
abbrev action := BinaryPlaneThreeTranslations.action points
 theorem action_injective : Function.Injective action :=
  BinaryPlaneThreeTranslations.action_injective points
end SymmetricSubgroupAsymptotics.Row27BinaryPlaneKernelModel

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row67BinaryPlaneKernelModel
open BinaryPlaneAugmentationTranslations (Model Point)
def points : Point ≃ Fin 12 where
  toFun x := (#[0,4,8,3,7,11,6,10,2,9,1,5] : Array (Fin 12))[
    3*((x.1 0).val+2*(x.1 1).val)+x.2.val]!
  invFun x := (#[( (![0,0]),0),((![1,1]),1),((![0,1]),2),
    ((![1,0]),0),((![0,0]),1),((![1,1]),2),((![0,1]),0),
    ((![1,0]),1),((![0,0]),2),((![1,1]),0),((![0,1]),1),((![1,0]),2)] : Array Point)[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel
abbrev action := BinaryPlaneAugmentationTranslations.action points
theorem action_injective : Function.Injective action :=
  BinaryPlaneAugmentationTranslations.action_injective points
end SymmetricSubgroupAsymptotics.Row67BinaryPlaneKernelModel

end

end
