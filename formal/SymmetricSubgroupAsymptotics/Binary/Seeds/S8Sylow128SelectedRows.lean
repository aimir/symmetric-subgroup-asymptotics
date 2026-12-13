import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Sylow128LeftCosets
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineEightTopCatalogueBinding

/-! Selected literal target rows for the128-subgroup adjunction pilot.
Coverage is not a premise or theorem of this file; later ordinary-word
certificates must establish it for each of the sixteen double-coset roots. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.S8Sylow128SelectedRows

def rows : Fin 5 → Subgroup (Equiv.Perm (Fin 8)) :=
  ![S8Sylow128LeftCosets.H,
    PrimitiveAffineEightTop17CatalogueBinding.catalogueAction,
    PrimitiveAffineEightTop8CatalogueBinding.catalogueAction,
    PrimitiveAffineEightTop10CatalogueBinding.catalogueAction,
    PrimitiveAffineEightTop24CatalogueBinding.catalogueAction]

end SymmetricSubgroupAsymptotics.S8Sylow128SelectedRows

end
