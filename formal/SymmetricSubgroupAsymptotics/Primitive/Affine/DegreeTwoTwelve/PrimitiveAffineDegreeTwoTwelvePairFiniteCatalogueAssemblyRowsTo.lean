import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
section

/-! Chunk-local assembly data for count-twelve pair-top catalogue rows
1--50. Keeping these dispatchers behind an imported module prevents the
final catalogue from elaborating a 301-deep chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePairFiniteCatalogue

/-- Branch metadata for catalogue rows 1--50. -/
def branchRows1To50 : Fin 50 → DegreeTwoTwelvePairTopBranch :=
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .core <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .core <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .core <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.elim0

/-- Joint-profile first parameter for catalogue rows 1--50. -/
def kappaRows1To50 : Fin 50 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.elim0

/-- Joint-profile section cap for catalogue rows 1--50. -/
def sectionCapRows1To50 : Fin 50 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.elim0

/-- Concrete finite interfaces for catalogue rows 1--50. -/
noncomputable def finiteInterfaceRows1To50 : Fin 50 →
    DegreeTwoPairTopFiniteInterface 12 :=
  Fin.cases row1Interface <|
  Fin.cases row2Interface <|
  Fin.cases row3Interface <|
  Fin.cases row4Interface <|
  Fin.cases row5Interface <|
  Fin.cases row6Interface <|
  Fin.cases row7Interface <|
  Fin.cases row8Interface <|
  Fin.cases row9Interface <|
  Fin.cases row10Interface <|
  Fin.cases row11Interface <|
  Fin.cases row12Interface <|
  Fin.cases row13Interface <|
  Fin.cases row14Interface <|
  Fin.cases row15Interface <|
  Fin.cases row16Interface <|
  Fin.cases row17Interface <|
  Fin.cases row18Interface <|
  Fin.cases row19Interface <|
  Fin.cases row20Interface <|
  Fin.cases row21Interface <|
  Fin.cases row22Interface <|
  Fin.cases row23Interface <|
  Fin.cases row24Interface <|
  Fin.cases row25Interface <|
  Fin.cases row26Interface <|
  Fin.cases row27Interface <|
  Fin.cases row28Interface <|
  Fin.cases row29Interface <|
  Fin.cases row30Interface <|
  Fin.cases row31Interface <|
  Fin.cases row32Interface <|
  Fin.cases row33Interface <|
  Fin.cases row34Interface <|
  Fin.cases row35Interface <|
  Fin.cases row36Interface <|
  Fin.cases row37Interface <|
  Fin.cases row38Interface <|
  Fin.cases row39Interface <|
  Fin.cases row40Interface <|
  Fin.cases row41Interface <|
  Fin.cases row42Interface <|
  Fin.cases row43Interface <|
  Fin.cases row44Interface <|
  Fin.cases row45Interface <|
  Fin.cases row46Interface <|
  Fin.cases row47Interface <|
  Fin.cases row48Interface <|
  Fin.cases row49Interface <|
  Fin.cases row50Interface <|
  Fin.elim0

end DegreeTwoTwelvePairFiniteCatalogue
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Chunk-local assembly data for count-twelve pair-top catalogue rows
51--100. Keeping these dispatchers behind an imported module prevents the
final catalogue from elaborating a 301-deep chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePairFiniteCatalogue

/-- Branch metadata for catalogue rows 51--100. -/
def branchRows51To100 : Fin 50 → DegreeTwoTwelvePairTopBranch :=
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.elim0

/-- Joint-profile first parameter for catalogue rows 51--100. -/
def kappaRows51To100 : Fin 50 → ℕ :=
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.elim0

/-- Joint-profile section cap for catalogue rows 51--100. -/
def sectionCapRows51To100 : Fin 50 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.elim0

/-- Concrete finite interfaces for catalogue rows 51--100. -/
noncomputable def finiteInterfaceRows51To100 : Fin 50 →
    DegreeTwoPairTopFiniteInterface 12 :=
  Fin.cases row51Interface <|
  Fin.cases row52Interface <|
  Fin.cases row53Interface <|
  Fin.cases row54Interface <|
  Fin.cases row55Interface <|
  Fin.cases row56Interface <|
  Fin.cases row57Interface <|
  Fin.cases row58Interface <|
  Fin.cases row59Interface <|
  Fin.cases row60Interface <|
  Fin.cases row61Interface <|
  Fin.cases row62Interface <|
  Fin.cases row63Interface <|
  Fin.cases row64Interface <|
  Fin.cases row65Interface <|
  Fin.cases row66Interface <|
  Fin.cases row67Interface <|
  Fin.cases row68Interface <|
  Fin.cases row69Interface <|
  Fin.cases row70Interface <|
  Fin.cases row71Interface <|
  Fin.cases row72Interface <|
  Fin.cases row73Interface <|
  Fin.cases row74Interface <|
  Fin.cases row75Interface <|
  Fin.cases row76Interface <|
  Fin.cases row77Interface <|
  Fin.cases row78Interface <|
  Fin.cases row79Interface <|
  Fin.cases row80Interface <|
  Fin.cases row81Interface <|
  Fin.cases row82Interface <|
  Fin.cases row83Interface <|
  Fin.cases row84Interface <|
  Fin.cases row85Interface <|
  Fin.cases row86Interface <|
  Fin.cases row87Interface <|
  Fin.cases row88Interface <|
  Fin.cases row89Interface <|
  Fin.cases row90Interface <|
  Fin.cases row91Interface <|
  Fin.cases row92Interface <|
  Fin.cases row93Interface <|
  Fin.cases row94Interface <|
  Fin.cases row95Interface <|
  Fin.cases row96Interface <|
  Fin.cases row97Interface <|
  Fin.cases row98Interface <|
  Fin.cases row99Interface <|
  Fin.cases row100Interface <|
  Fin.elim0

end DegreeTwoTwelvePairFiniteCatalogue
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Chunk-local assembly data for count-twelve pair-top catalogue rows
101--150. Keeping these dispatchers behind an imported module prevents the
final catalogue from elaborating a 301-deep chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePairFiniteCatalogue

/-- Branch metadata for catalogue rows 101--150. -/
def branchRows101To150 : Fin 50 → DegreeTwoTwelvePairTopBranch :=
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .core <|
  Fin.cases .core <|
  Fin.cases .core <|
  Fin.cases .core <|
  Fin.cases .core <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.elim0

/-- Joint-profile first parameter for catalogue rows 101--150. -/
def kappaRows101To150 : Fin 50 → ℕ :=
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.elim0

/-- Joint-profile section cap for catalogue rows 101--150. -/
def sectionCapRows101To150 : Fin 50 → ℕ :=
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.elim0

/-- Concrete finite interfaces for catalogue rows 101--150. -/
noncomputable def finiteInterfaceRows101To150 : Fin 50 →
    DegreeTwoPairTopFiniteInterface 12 :=
  Fin.cases row101Interface <|
  Fin.cases row102Interface <|
  Fin.cases row103Interface <|
  Fin.cases row104Interface <|
  Fin.cases row105Interface <|
  Fin.cases row106Interface <|
  Fin.cases row107Interface <|
  Fin.cases row108Interface <|
  Fin.cases row109Interface <|
  Fin.cases row110Interface <|
  Fin.cases row111Interface <|
  Fin.cases row112Interface <|
  Fin.cases row113Interface <|
  Fin.cases row114Interface <|
  Fin.cases row115Interface <|
  Fin.cases row116Interface <|
  Fin.cases row117Interface <|
  Fin.cases row118Interface <|
  Fin.cases row119Interface <|
  Fin.cases row120Interface <|
  Fin.cases row121Interface <|
  Fin.cases row122Interface <|
  Fin.cases row123Interface <|
  Fin.cases row124Interface <|
  Fin.cases row125Interface <|
  Fin.cases row126Interface <|
  Fin.cases row127Interface <|
  Fin.cases row128Interface <|
  Fin.cases row129Interface <|
  Fin.cases row130Interface <|
  Fin.cases row131Interface <|
  Fin.cases row132Interface <|
  Fin.cases row133Interface <|
  Fin.cases row134Interface <|
  Fin.cases row135Interface <|
  Fin.cases row136Interface <|
  Fin.cases row137Interface <|
  Fin.cases row138Interface <|
  Fin.cases row139Interface <|
  Fin.cases row140Interface <|
  Fin.cases row141Interface <|
  Fin.cases row142Interface <|
  Fin.cases row143Interface <|
  Fin.cases row144Interface <|
  Fin.cases row145Interface <|
  Fin.cases row146Interface <|
  Fin.cases row147Interface <|
  Fin.cases row148Interface <|
  Fin.cases row149Interface <|
  Fin.cases row150Interface <|
  Fin.elim0

end DegreeTwoTwelvePairFiniteCatalogue
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Chunk-local assembly data for count-twelve pair-top catalogue rows
151--200. Keeping these dispatchers behind an imported module prevents the
final catalogue from elaborating a 301-deep chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePairFiniteCatalogue

/-- Branch metadata for catalogue rows 151--200. -/
def branchRows151To200 : Fin 50 → DegreeTwoTwelvePairTopBranch :=
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .paired <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.elim0

/-- Joint-profile first parameter for catalogue rows 151--200. -/
def kappaRows151To200 : Fin 50 → ℕ :=
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.elim0

/-- Joint-profile section cap for catalogue rows 151--200. -/
def sectionCapRows151To200 : Fin 50 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.elim0

/-- Concrete finite interfaces for catalogue rows 151--200. -/
noncomputable def finiteInterfaceRows151To200 : Fin 50 →
    DegreeTwoPairTopFiniteInterface 12 :=
  Fin.cases row151Interface <|
  Fin.cases row152Interface <|
  Fin.cases row153Interface <|
  Fin.cases row154Interface <|
  Fin.cases row155Interface <|
  Fin.cases row156Interface <|
  Fin.cases row157Interface <|
  Fin.cases row158Interface <|
  Fin.cases row159Interface <|
  Fin.cases row160Interface <|
  Fin.cases row161Interface <|
  Fin.cases row162Interface <|
  Fin.cases row163Interface <|
  Fin.cases row164Interface <|
  Fin.cases row165Interface <|
  Fin.cases row166Interface <|
  Fin.cases row167Interface <|
  Fin.cases row168Interface <|
  Fin.cases row169Interface <|
  Fin.cases row170Interface <|
  Fin.cases row171Interface <|
  Fin.cases row172Interface <|
  Fin.cases row173Interface <|
  Fin.cases row174Interface <|
  Fin.cases row175Interface <|
  Fin.cases row176Interface <|
  Fin.cases row177Interface <|
  Fin.cases row178Interface <|
  Fin.cases row179Interface <|
  Fin.cases row180Interface <|
  Fin.cases row181Interface <|
  Fin.cases row182Interface <|
  Fin.cases row183Interface <|
  Fin.cases row184Interface <|
  Fin.cases row185Interface <|
  Fin.cases row186Interface <|
  Fin.cases row187Interface <|
  Fin.cases row188Interface <|
  Fin.cases row189Interface <|
  Fin.cases row190Interface <|
  Fin.cases row191Interface <|
  Fin.cases row192Interface <|
  Fin.cases row193Interface <|
  Fin.cases row194Interface <|
  Fin.cases row195Interface <|
  Fin.cases row196Interface <|
  Fin.cases row197Interface <|
  Fin.cases row198Interface <|
  Fin.cases row199Interface <|
  Fin.cases row200Interface <|
  Fin.elim0

end DegreeTwoTwelvePairFiniteCatalogue
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Chunk-local assembly data for count-twelve pair-top catalogue rows
201--250. Keeping these dispatchers behind an imported module prevents the
final catalogue from elaborating a 301-deep chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePairFiniteCatalogue

/-- Branch metadata for catalogue rows 201--250. -/
def branchRows201To250 : Fin 50 → DegreeTwoTwelvePairTopBranch :=
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .paired <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.elim0

/-- Joint-profile first parameter for catalogue rows 201--250. -/
def kappaRows201To250 : Fin 50 → ℕ :=
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 4 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.elim0

/-- Joint-profile section cap for catalogue rows 201--250. -/
def sectionCapRows201To250 : Fin 50 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.elim0

/-- Concrete finite interfaces for catalogue rows 201--250. -/
noncomputable def finiteInterfaceRows201To250 : Fin 50 →
    DegreeTwoPairTopFiniteInterface 12 :=
  Fin.cases row201Interface <|
  Fin.cases row202Interface <|
  Fin.cases row203Interface <|
  Fin.cases row204Interface <|
  Fin.cases row205Interface <|
  Fin.cases row206Interface <|
  Fin.cases row207Interface <|
  Fin.cases row208Interface <|
  Fin.cases row209Interface <|
  Fin.cases row210Interface <|
  Fin.cases row211Interface <|
  Fin.cases row212Interface <|
  Fin.cases row213Interface <|
  Fin.cases row214Interface <|
  Fin.cases row215Interface <|
  Fin.cases row216Interface <|
  Fin.cases row217Interface <|
  Fin.cases row218Interface <|
  Fin.cases row219Interface <|
  Fin.cases row220Interface <|
  Fin.cases row221Interface <|
  Fin.cases row222Interface <|
  Fin.cases row223Interface <|
  Fin.cases row224Interface <|
  Fin.cases row225Interface <|
  Fin.cases row226Interface <|
  Fin.cases row227Interface <|
  Fin.cases row228Interface <|
  Fin.cases row229Interface <|
  Fin.cases row230Interface <|
  Fin.cases row231Interface <|
  Fin.cases row232Interface <|
  Fin.cases row233Interface <|
  Fin.cases row234Interface <|
  Fin.cases row235Interface <|
  Fin.cases row236Interface <|
  Fin.cases row237Interface <|
  Fin.cases row238Interface <|
  Fin.cases row239Interface <|
  Fin.cases row240Interface <|
  Fin.cases row241Interface <|
  Fin.cases row242Interface <|
  Fin.cases row243Interface <|
  Fin.cases row244Interface <|
  Fin.cases row245Interface <|
  Fin.cases row246Interface <|
  Fin.cases row247Interface <|
  Fin.cases row248Interface <|
  Fin.cases row249Interface <|
  Fin.cases row250Interface <|
  Fin.elim0

end DegreeTwoTwelvePairFiniteCatalogue
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end

section

/-! Chunk-local assembly data for count-twelve pair-top catalogue rows
251--301. Keeping these dispatchers behind an imported module prevents the
final catalogue from elaborating a 301-deep chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer
namespace DegreeTwoTwelvePairFiniteCatalogue

/-- Branch metadata for catalogue rows 251--301. -/
def branchRows251To301 : Fin 51 → DegreeTwoTwelvePairTopBranch :=
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .ternary <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.cases .joint <|
  Fin.elim0

/-- Joint-profile first parameter for catalogue rows 251--301. -/
def kappaRows251To301 : Fin 51 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 3 <|
  Fin.cases 3 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 3 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.elim0

/-- Joint-profile section cap for catalogue rows 251--301. -/
def sectionCapRows251To301 : Fin 51 → ℕ :=
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 2 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.cases 1 <|
  Fin.elim0

/-- Concrete finite interfaces for catalogue rows 251--301. -/
noncomputable def finiteInterfaceRows251To301 : Fin 51 →
    DegreeTwoPairTopFiniteInterface 12 :=
  Fin.cases row251Interface <|
  Fin.cases row252Interface <|
  Fin.cases row253Interface <|
  Fin.cases row254Interface <|
  Fin.cases row255Interface <|
  Fin.cases row256Interface <|
  Fin.cases row257Interface <|
  Fin.cases row258Interface <|
  Fin.cases row259Interface <|
  Fin.cases row260Interface <|
  Fin.cases row261Interface <|
  Fin.cases row262Interface <|
  Fin.cases row263Interface <|
  Fin.cases row264Interface <|
  Fin.cases row265Interface <|
  Fin.cases row266Interface <|
  Fin.cases row267Interface <|
  Fin.cases row268Interface <|
  Fin.cases row269Interface <|
  Fin.cases row270Interface <|
  Fin.cases row271Interface <|
  Fin.cases row272Interface <|
  Fin.cases row273Interface <|
  Fin.cases row274Interface <|
  Fin.cases row275Interface <|
  Fin.cases row276Interface <|
  Fin.cases row277Interface <|
  Fin.cases row278Interface <|
  Fin.cases row279Interface <|
  Fin.cases row280Interface <|
  Fin.cases row281Interface <|
  Fin.cases row282Interface <|
  Fin.cases row283Interface <|
  Fin.cases row284Interface <|
  Fin.cases row285Interface <|
  Fin.cases row286Interface <|
  Fin.cases row287Interface <|
  Fin.cases row288Interface <|
  Fin.cases row289Interface <|
  Fin.cases row290Interface <|
  Fin.cases row291Interface <|
  Fin.cases row292Interface <|
  Fin.cases row293Interface <|
  Fin.cases row294Interface <|
  Fin.cases row295Interface <|
  Fin.cases row296Interface <|
  Fin.cases row297Interface <|
  Fin.cases row298Interface <|
  Fin.cases row299Interface <|
  Fin.cases row300Interface <|
  Fin.cases row301Interface <|
  Fin.elim0

end DegreeTwoTwelvePairFiniteCatalogue
end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end

end
