module
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic

public section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeD4RootExpansion
open TauCeti TauCeti.DynkinType
open scoped BigOperators

theorem sum_smul_root {n : ℕ} (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    ∑ i : Fin n, typeDSimpleRootCoordinates n hn (typeDRootEquiv n hn k) i •
        (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i) =
      (typeDSimplyConnectedRootDatum n hn).root k :=
  DynkinType.sum_smul_root_typeDSimpleIndex hn k

end SymmetricSubgroupAsymptotics.TauCetiNativeD4RootExpansion
