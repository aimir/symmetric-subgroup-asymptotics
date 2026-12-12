import SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSGWithoutTraceyONan
import SymmetricSubgroupAsymptotics.GaronziMarotiAssembly
import SymmetricSubgroupAsymptotics.SporadicDataSmall
import SymmetricSubgroupAsymptotics.SporadicDataMiddle
import SymmetricSubgroupAsymptotics.SporadicDataFischer
import SymmetricSubgroupAsymptotics.SporadicDataConway
import SymmetricSubgroupAsymptotics.BoundedDataBabyMonster
import SymmetricSubgroupAsymptotics.BoundedDataMonster
import SymmetricSubgroupAsymptotics.BoundedDataThompson
import SymmetricSubgroupAsymptotics.SimpleDataNativeLie

/-! The Erdős 1162 corollary with the classification of finite simple groups as its only hypothesis.

The class bound of Garonzi and Maróti, the last literature hypothesis of `erdos_1162_of_cfsg_without_traceyo_nan`, is proved here from
the classification: `GaronziMarotiAssembly` reduces it to class bounds for single simple groups, and `allData` collects them. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open Filter Asymptotics

/-- The class bounds for the Tits group, the sporadic groups, and the native models of `G2(q)` and `F4(q)`. -/
theorem garonziMaroti_allData : GaronziMarotiAssembly.AllData where
  tits := SporadicDataSmall.tits_data
  m22Old := SporadicDataSmall.m22_data
  m23Old := SporadicDataSmall.m23_data
  m24Old := SporadicDataSmall.m24_data
  j1Old := SporadicDataSmall.j1_data
  j2Old := SporadicDataSmall.j2_data
  j3Old := SporadicDataSmall.j3_data
  j4Old := SporadicDataFischer.j4_data
  co1Old := SporadicDataConway.co1_data
  co2Old := SporadicDataConway.co2_data
  co3Old := SporadicDataMiddle.co3_data
  fi22Old := SporadicDataFischer.fi22_data
  fi23Old := SporadicDataFischer.fi23_data
  fi24PrimeOld := SporadicDataFischer.fi24Prime_data
  hsOld := SporadicDataSmall.hs_data
  mclOld := SporadicDataMiddle.mcl_data
  heOld := SporadicDataSmall.he_data
  ruOld := SporadicDataSmall.ru_data
  suzOld := SporadicDataSmall.suz_data
  onanOld := SporadicDataMiddle.onan_data
  hnOld := SporadicDataMiddle.hn_data
  lyOld := SporadicDataMiddle.ly_data
  babyMonsterOld := @fun hf hs hn => @BoundedDataBabyMonster.baby hf hs hn
  monster := @fun hf hs hn => @BoundedDataMonster.derived hf hs hn
  finite := @fun j hf hs hn => by
    cases j with
    | j2 => exact @BoundedDataJankoTwo.of_native _ _ hf hs hn (MulEquiv.refl _)
    | ru => exact @BoundedDataRudvalis.of_native _ _ hf hs hn (MulEquiv.refl _)
    | th => exact @BoundedDataThompson.of_equiv _ _ hf hs hn CFSG.Sporadic.Th.thEquivJ.symm
  g2 := @fun q hv hf hs hn => @SimpleDataNativeLie.g2 q hv hf hs hn
  f4 := @fun q hv hf hs hn => @SimpleDataNativeLie.f4 q hv hf hs hn

/-- The class bound of Garonzi and Maróti, from the classification. -/
theorem garonziMaroti_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) : GaronziMarotiConjugacyClassBound :=
  GaronziMarotiAssembly.garonziMaroti hCFSG garonziMaroti_allData

/-- Erdős problem 1162, from the classification of finite simple groups alone. -/
theorem erdos_1162_of_cfsg_alone (hCFSG : TauCeti.ClassificationStatement.{0}) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_without_traceyo_nan hCFSG ⟨garonziMaroti_of_cfsg hCFSG⟩

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
