import MuPVLean
open MuPVLean

def flipBit (b : KTm) : KTm :=
  .case b ktmTT ktmFF

def nbStep : KTm :=
  .case (.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0)))

def neg_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w nbStep w

def h0 : KTm := .var 0
def t0 : KTm := .var 1
def b0 : KTm := ktmCons tyTwo h0 t0
def recFn0 : KTm := .iter (fList tyTwo) tyW2 (.var 0) nbStep (ktmShift b0)

-- 1. Inspect checkKAxiom on d5SumL and d5One
theorem _chk_d5SumL : checkKAxiom [tyTwo, tyW2] (.d5SumL .one .one [tyW2] [recFn0] .unit) = none := by
  dsimp [checkKAxiom]

theorem _chk_d5One : checkKAxiom [tyTwo, tyW2] (.d5One [tyW2] [recFn0]) = none := by
  dsimp [checkKAxiom]

-- 2. Test each part of pTwoFF0 individually
theorem _part1_d5SumL :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyTwo (.map tyTwo [tyW2] ktmFF [recFn0]) (.inl .one .one (.map .one [tyW2] .unit [recFn0])),
      some .muIPV, .ax (.d5SumL .one .one [tyW2] [recFn0] .unit)⟩] = true := rfl

theorem _part2_d5One :
    checkModule [⟨[tyTwo, tyW2],
      .eq .one (.map .one [tyW2] .unit [recFn0]) .unit,
      some .muIPV, .ax (.d5One [tyW2] [recFn0])⟩] = true := rfl

theorem _part3_mkCong :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyTwo (.inl .one .one (.map .one [tyW2] .unit [recFn0])) ktmFF,
      some .muIPV, mkCong tyTwo (.inl .one .one (.var 0)) (.map .one [tyW2] .unit [recFn0]) (.ax (.d5One [tyW2] [recFn0]))⟩] = true := rfl

-- 3. Test pfD1Comp assuming neg_bits_nil and neg_bits_cons as hypotheses!
def pfFlipFlip (h : KTm) : KProof :=
  let pL : KProof := .ax (.d3BetaL .one .unit ktmTT ktmFF)
  let pR : KProof := .ax (.d3BetaR .one .unit ktmTT ktmFF)
  let pFF : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmFF))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmFF) pL) pR
  let pTT : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmTT))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmTT) pR) pL
  mkTwoCases h (.eq tyTwo (flipBit (flipBit (.var 0))) (.var 0)) pFF pTT

def forallConsFm : KFm :=
  .forall_ tyW2 (.forall_ tyTwo
    (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (flipBit (.var 0)) (neg_bits (.var 1)))))

def nilEqFm : KFm :=
  .eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)

def pfD1CompMock : KProof :=
  let pNil1 : KProof := .hyp 1
  let pNilOuter := mkCong tyW2 (neg_bits (.var 0)) (neg_bits (ktmNil tyTwo)) pNil1
  let pNil := mkEqTrans tyW2 (neg_bits (neg_bits (ktmNil tyTwo))) pNilOuter pNil1
  let t := KTm.var 0
  let h := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let p1 : KProof := .forallE (.forallE (.hyp 1) t) h
  let pStep1 : KProof := mkCong tyW2 (neg_bits (.var 0)) (neg_bits consHT) p1
  let pStep2 : KProof := .forallE (.forallE (.hyp 1) (neg_bits t)) (flipBit h)
  let pFlip := pfFlipFlip h
  let pCongHead : KProof :=
    mkCong tyW2 (ktmCons tyTwo (.var 0) (neg_bits (neg_bits (ktmShift t)))) (flipBit (flipBit h)) pFlip
  let pCongTail : KProof :=
    mkCong tyW2 (ktmCons tyTwo (ktmShift h) (.var 0)) (neg_bits (neg_bits t)) (.hyp 0)
  let p12 := mkEqTrans tyW2 (neg_bits (neg_bits consHT)) pStep1 pStep2
  let p13 := mkEqTrans tyW2 (neg_bits (neg_bits consHT)) p12 pCongHead
  let pCons := mkEqTrans tyW2 (neg_bits (neg_bits consHT)) p13 pCongTail
  (mkListInd tyTwo (.var 0) (.eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0)) pNil pCons).getD (.eqI (.var 0))

theorem _test_d1_mock :
    checkModule [⟨[tyW2],
      .imp nilEqFm (.imp forallConsFm (.eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0))),
      some .muIPV,
      .impI nilEqFm (.impI forallConsFm pfD1CompMock)⟩] = true := rfl
