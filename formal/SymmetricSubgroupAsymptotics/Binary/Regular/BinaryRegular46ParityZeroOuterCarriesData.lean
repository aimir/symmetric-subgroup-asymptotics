import SymmetricSubgroupAsymptotics.Binary.FiniteEightRowSlices
import SymmetricSubgroupAsymptotics.Binary.DerivedSignedPairOffsetWords
import SymmetricSubgroupAsymptotics.Binary.BinaryLinearConstraintCertificate
import SymmetricSubgroupAsymptotics.Binary.BinaryBitmaskCoordinates
import Mathlib.Logic.Equiv.Fin.Basic

/-! Literal selected top generators and sparse scalar functionals for one
outer regularK46/parity0 case. Point-value offsets are transformed to the
same inner zero/sum coordinates before testing the actual W/R state. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarries
abbrev V := Fin 16 → ZMod 2
abbrev Offsets := Fin 96 → ZMod 2

def generatorImages : Fin 6 → Fin 16 → Fin 16 := ![![8,9,10,3,4,5,6,15,0,1,2,11,12,13,14,7],![8,9,2,11,4,5,14,7,0,1,10,3,12,13,6,15],![8,1,10,11,4,13,6,7,0,9,2,3,12,5,14,15],![7,2,1,4,3,6,5,0,15,10,9,12,11,14,13,8],![2,7,0,5,6,3,4,1,10,15,8,13,14,11,12,9],![4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11]]
theorem generator_involution : ∀ i j, generatorImages i (generatorImages i j) = j := by decide +kernel
def generators (i : Fin 6) : Equiv.Perm (Fin 16) := {
  toFun := generatorImages i
  invFun := generatorImages i
  left_inv := generator_involution i
  right_inv := generator_involution i }
def relators : Fin 21 → DerivedGeneratorWord (Fin 6) := ![(.comm 0 1),(.comm 0 2),(.comm 0 3),(.comm 0 4),(.comm 1 2),(.mul (.comm 1 3) (.inv (.comm 0 5))),(.mul (.comm 1 4) (.inv (.comm 0 5))),(.mul (.comm 1 5) (.inv (.comm 0 5))),(.mul (.comm 2 3) (.inv (.comm 0 5))),(.comm 2 4),(.mul (.comm 2 5) (.inv (.comm 0 5))),(.comm 3 4),(.comm 3 5),(.comm 4 5),(.mul (.comm 0 5) (.comm 0 5)),(.mul (.comm 0 5) (.conj 0 (.inv (.comm 0 5)))),(.mul (.comm 0 5) (.conj 1 (.inv (.comm 0 5)))),(.mul (.comm 0 5) (.conj 2 (.inv (.comm 0 5)))),(.mul (.comm 0 5) (.conj 3 (.inv (.comm 0 5)))),(.mul (.comm 0 5) (.conj 4 (.inv (.comm 0 5)))),(.mul (.comm 0 5) (.conj 5 (.inv (.comm 0 5))))]
def rawWords : Fin 21 → List (BinarySignedOffsetWord.Letter (Fin 6)) := ![[(0, true),(1, true),(0, false),(1, false)],[(0, true),(2, true),(0, false),(2, false)],[(0, true),(3, true),(0, false),(3, false)],[(0, true),(4, true),(0, false),(4, false)],[(1, true),(2, true),(1, false),(2, false)],[(1, true),(3, true),(1, false),(3, false),(5, true),(0, true),(5, false),(0, false)],[(1, true),(4, true),(1, false),(4, false),(5, true),(0, true),(5, false),(0, false)],[(1, true),(5, true),(1, false),(5, false),(5, true),(0, true),(5, false),(0, false)],[(2, true),(3, true),(2, false),(3, false),(5, true),(0, true),(5, false),(0, false)],[(2, true),(4, true),(2, false),(4, false)],[(2, true),(5, true),(2, false),(5, false),(5, true),(0, true),(5, false),(0, false)],[(3, true),(4, true),(3, false),(4, false)],[(3, true),(5, true),(3, false),(5, false)],[(4, true),(5, true),(4, false),(5, false)],[(0, true),(5, true),(0, false),(5, false),(0, true),(5, true),(0, false),(5, false)],[(0, true),(5, true),(0, false),(5, false),(0, true),(5, true),(0, true),(5, false),(0, false),(0, false)],[(0, true),(5, true),(0, false),(5, false),(1, true),(5, true),(0, true),(5, false),(0, false),(1, false)],[(0, true),(5, true),(0, false),(5, false),(2, true),(5, true),(0, true),(5, false),(0, false),(2, false)],[(0, true),(5, true),(0, false),(5, false),(3, true),(5, true),(0, true),(5, false),(0, false),(3, false)],[(0, true),(5, true),(0, false),(5, false),(4, true),(5, true),(0, true),(5, false),(0, false),(4, false)],[(0, true),(5, true),(0, false),(5, false),(5, true),(5, true),(0, true),(5, false),(0, false),(5, false)]]
theorem relators_words : ∀ r, BinarySignedOffsetWord.ofDerived (relators r) = rawWords r := by decide +kernel
theorem relators_top : ∀ r, (relators r).eval generators = 1 := by decide +kernel

/-- The diagnostic uses destination offsets; the generic signed-word
engine uses source offsets. Their conversion retains every coordinate. -/
def sourceOffsets : Offsets →ₗ[ZMod 2] (Fin 6 → Fin 16 → ZMod 2) where
  toFun x i j := x (finProdFinEquiv (i, generatorImages i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def layerChange : V →ₗ[ZMod 2] V :=
  (binaryRectangularMatrixOfColumnMasks 16 16 (![257,514,1028,2056,4112,8224,16448,32896,256,512,1024,2048,4096,8192,16384,32768] : Fin 16 → ℕ)).mulVecLin
def squareMap (i : Fin 6) : Offsets →ₗ[ZMod 2] V :=
  layerChange.comp ((BinarySignedOffsetWord.offset generators [(i,true),(i,true)]).comp sourceOffsets)
def relatorMap (r : Fin 21) : Offsets →ₗ[ZMod 2] V :=
  layerChange.comp ((BinarySignedOffsetWord.offset generators (rawWords r)).comp sourceOffsets)
def annihilatorSpace {q : ℕ} (masks : Fin q → ℕ) : Submodule (ZMod 2) V :=
  ⨅ i, (binaryRowFunctional (binaryVectorOfMask 16 (masks i))).ker
def stateAnnihilator : Fin 8 → ℕ := ![255,33024,33280,33792,34816,36864,40960,49152]
def radicalAnnihilator : Fin 12 → ℕ := ![225,210,180,120,256,512,1024,2048,4096,8192,16384,32768]
abbrev wideState := annihilatorSpace stateAnnihilator
abbrev lowerRadical := annihilatorSpace radicalAnnihilator
abbrev pointState := wideState.comap layerChange
abbrev pointRadical := lowerRadical.comap layerChange

def inputMasks : Fin 300 → ℕ := ![34695,0,0,0,0,0,0,0,1263206400,0,0,0,0,0,0,0,49671296778240,0,0,0,0,0,0,0,0,0,9765774316976209920,9765774316976209920,11067877559239704576,11067877559239704576,16276290528293683200,16276290528293683200,0,640009785637352893317120,0,640009785637352893317120,805938248580370310103040,995570777658104500715520,805938248580370310103040,995570777658104500715520,0,47536172153066833778621546496,52817969058963148642912829440,63381562870755778371495395328,0,47536172153066833778621546496,52817969058963148642912829440,63381562870755778371495395328,2172731713,2189574722,2223243264,18504,0,0,0,0,0,0,0,0,142391050772769,143494857359360,145702470558756,10280,0,0,0,0,0,0,0,0,9331739902888378368,9404078971903017215,9548757109932294399,0,33153,1542,1542,6168,6168,24672,24672,33153,611564906275692764725503,616305719502636119490560,625787345956522829021439,0,1285,33410,1285,10280,20560,10280,20560,33410,71747984490496,72851235274752,606339072,79474748555264,0,0,0,0,0,0,0,0,29826617833106382044482576097,24855514861693601770835684818,14913308923787097923080440756,37283272280387439062662285176,2172719377,101065250,101073988,404261000,404230417,1616912930,1616921668,2172749960,29827376351648441935631294177,24856197528381455678582173138,14914162257146915304303250356,37283499835950057030988367736,84218129,2189566498,84231236,673745032,1347424529,673718818,1347437636,2189592712,59653235643064261997219618529,59653235643064261997470297554,41011599504606680124002421684,22369963366149098251035903864,286331153,572662306,1145324612,2290649224,286331153,572662306,1145324612,2290649224,29826617835421480605645283041,24855514866468030704999476690,14913308921182974673749560244,37283272282702421725900998520,142391050768657,6622839579170,6622839587908,26491358316680,26491358286097,105965433135650,105965433144388,142391050799240,156446836490225923915776,0,170669276171055988211712,189632529077734190612480,5519032975360,143494857359360,5519032975360,44152263802880,88304527605760,44152263802880,88304527605760,143494857359360,49711029702553585615634439905,40390211633324811106899733970,49711029702553634900384172980,12427757425638536865445349240,18764712120593,37529424241186,75058848482372,150117696964744,18764712120593,37529424241186,75058848482372,150117696964744,71776119061217280,4703919738795935662080,4703991514914996879360,0,611565267971037837918208,28454283440632031608832,28445241057005201784832,113782411009401099911168,113785304572161685454848,455120963349322643013632,455123856912083228557312,611574310354664667742208,71776119061217280,308276084073506558611292160,308276084073506558611292160,71776119061217280,40079517698913565202282708992,1864163616305286533894635520,1864163618764814880392347648,7456654465221146135578542080,7456654456612796922836549632,29826617823991659344848486400,29826617826451187691346198528,40079517707521914415024701440,308280787921469235485736960,4703919738795935662080,308280787921469235485736960,4703919738795935662080,1553550272029656526528446464,40390372820974476800995360768,1553792053504230637621477376,12428402176237252212227571712,24855595445101633868989988864,12427918613288103990041509888,24855837226576207980083019776,40390856383923625023181422592,65535,65535,65535,65535,0,0,0,0,0,0,0,0,30840,30840,30840,30840,0,0,0,0,0,0,0,0,3789641045,3537004134,3031695360,2021182668,0,0,0,0,0,0,0,0,248356483904307,231799384965120,198685187139174,132456791452330,0,0,0,0,0,0,0,0,16276290528293683200,37283272292106368241012637695,37283272289936196170573479935,8680688281756631040,39321,26214,26214,39321,39321,26214,26214,39321,37284338959891226002760728575,995570777658104500715520,37284125623296013551796289535,568897587233202571837440,21845,43690,21845,43690,21845,43690,21845,43690,47536172153066833778621612031,52817969058963148642912894975,63381562870755778371495460863,65535,0,0,0,0,0,0,0,0]
def targetMasks : Fin 72 → ℕ := ![33153,33410,33924,0,0,0,0,0,0,0,0,0,1094778880,1111621632,0,1212678144,0,0,0,0,0,0,0,0,36425617637376,0,39737037422592,44152263802880,0,0,0,0,0,0,0,0,0,71776119061217280,71776119061217280,0,9331739902888378368,434034414087831552,434034414087831552,1736137656351326208,1736137656351326208,6944550625405304832,6944550625405304832,9331739902888378368,4703919738795935662080,0,4703919738795935662080,0,23704066134716773826560,616305719502636119490560,23704066134716773826560,189632529077734190612480,379265058155468381224960,189632529077734190612480,379265058155468381224960,616305719502636119490560,308276084001730439550074880,308276084001730439550074880,308276084001730439550074880,308276084001730439550074880,5281796905896314864291282944,10563593811792629728582565888,21127187623585259457165131776,42254375247170518914330263552,5281796905896314864291282944,10563593811792629728582565888,21127187623585259457165131776,42254375247170518914330263552]
def input (i : Fin 300) : Offsets := binaryVectorOfMask 96 (inputMasks i)
def target (j : Fin 72) : Offsets := binaryVectorOfMask 96 (targetMasks j)
def inputActual (i : Fin 300) : Offsets →ₗ[ZMod 2] ZMod 2 :=
  if h : i.val < 48 then
    (binaryRowFunctional (binaryVectorOfMask 16 (stateAnnihilator ⟨i.val % 8, by omega⟩))).comp
      (squareMap ⟨i.val / 8, by omega⟩)
  else
    (binaryRowFunctional (binaryVectorOfMask 16 (radicalAnnihilator ⟨(i.val - 48) % 12, by omega⟩))).comp
      (relatorMap ⟨(i.val - 48) / 12, by omega⟩)
def targetActual (j : Fin 72) : Offsets →ₗ[ZMod 2] ZMod 2 :=
  (binaryRowFunctional (binaryVectorOfMask 16 (radicalAnnihilator ⟨j.val % 12, by omega⟩))).comp
    (squareMap ⟨j.val / 12, by omega⟩)


end SymmetricSubgroupAsymptotics.BinaryRegular46ParityZeroOuterCarries
