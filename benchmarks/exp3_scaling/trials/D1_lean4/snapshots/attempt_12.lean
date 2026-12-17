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
def pair0 : KTm := .pair h0 t0
def consArg0 : KTm := .inr .one (.prod tyTwo tyW2) pair0
def recFnIn (bOut : KTm) : KTm := .iter (fList tyTwo) tyW2 (.var 0) nbStep (ktmShift bOut)
def recFn0 : KTm := recFnIn b0
def recCall0 : KTm := .iter (fList tyTwo) tyW2 t0 nbStep b0
def m0 : KTm := .map (fList tyTwo) [tyW2] consArg0 [recFn0]
def rhs0 : KTm := ktmSubst (scons m0 KTm.var) nbStep

def pTwoFF0 : KProof :=
  mkEqTrans tyTwo (.map tyTwo [tyW2] ktmFF [recFn0])
    (.ax (.d5SumL .one .one [tyW2] [recFn0] .unit))
    (mkCong tyTwo (.inl .one .one (.var 0)) (.map .one [tyW2] .unit [recFn0]) (.ax (.d5One [tyW2] [recFn0])))

def pTwoTT0 : KProof :=
  mkEqTrans tyTwo (.map tyTwo [tyW2] ktmTT [recFn0])
    (.ax (.d5SumR .one .one [tyW2] [recFn0] .unit))
    (mkCong tyTwo (.inr .one .one (.var 0)) (.map .one [tyW2] .unit [recFn0]) (.ax (.d5One [tyW2] [recFn0])))

def pMapTwo0 : KProof :=
  mkTwoCases h0 (.eq tyTwo (.map tyTwo [tyW2] (.var 0) [recFnIn (ktmShift b0)]) (.var 0)) pTwoFF0 pTwoTT0

theorem _s1_twoFF :
    checkModule [⟨[tyTwo, tyW2], .eq tyTwo (.map tyTwo [tyW2] ktmFF [recFn0]) ktmFF, some .muIPV, pTwoFF0⟩] = true := rfl

theorem _s2_mapTwo :
    checkModule [⟨[tyTwo, tyW2], .eq tyTwo (.map tyTwo [tyW2] h0 [recFn0]) h0, some .muIPV, pMapTwo0⟩] = true := rfl

def pPairL0 : KProof :=
  mkCong (.prod tyTwo tyW2) (.pair (.var 0) (.map (.var 0) [tyW2] (ktmShift t0) [recFnIn (ktmShift b0)]))
    (.map tyTwo [tyW2] h0 [recFn0]) pMapTwo0

theorem _s3_pairL :
    checkModule [⟨[tyTwo, tyW2],
      .eq (.prod tyTwo tyW2)
        (.pair (.map tyTwo [tyW2] h0 [recFn0]) (.map (.var 0) [tyW2] t0 [recFn0]))
        (.pair h0 (.map (.var 0) [tyW2] t0 [recFn0])),
      some .muIPV, pPairL0⟩] = true := rfl

def pMapVar0 : KProof := .ax (.d5Var [tyW2] [recFn0] 0 t0)

theorem _s4_mapVar :
    checkModule [⟨[tyTwo, tyW2], .eq tyW2 (.map (.var 0) [tyW2] t0 [recFn0]) recCall0, some .muIPV, pMapVar0⟩] = true := rfl

def pPairEq0 : KProof :=
  mkEqTrans (.prod tyTwo tyW2) (.map (.prod (tyShift tyTwo) (.var 0)) [tyW2] pair0 [recFn0])
    (.ax (.d5Prod (tyShift tyTwo) (.var 0) [tyW2] [recFn0] h0 t0))
    (mkEqTrans (.prod tyTwo tyW2) (.pair (.map tyTwo [tyW2] h0 [recFn0]) (.map (.var 0) [tyW2] t0 [recFn0])) pPairL0
      (mkCong (.prod tyTwo tyW2) (.pair (ktmShift h0) (.var 0)) (.map (.var 0) [tyW2] t0 [recFn0]) pMapVar0))

theorem _s5_pairEq :
    checkModule [⟨[tyTwo, tyW2],
      .eq (.prod tyTwo tyW2) (.map (.prod (tyShift tyTwo) (.var 0)) [tyW2] pair0 [recFn0]) (.pair h0 recCall0),
      some .muIPV, pPairEq0⟩] = true := rfl

def pMapEq0 : KProof :=
  mkEqTrans (.sum .one (.prod tyTwo tyW2)) m0
    (.ax (.d5SumR .one (.prod (tyShift tyTwo) (.var 0)) [tyW2] [recFn0] pair0))
    (mkCong (.sum .one (.prod tyTwo tyW2)) (.inr .one (.prod tyTwo tyW2) (.var 0))
      (.map (.prod (tyShift tyTwo) (.var 0)) [tyW2] pair0 [recFn0]) pPairEq0)

theorem _s6_mapEq :
    checkModule [⟨[tyTwo, tyW2],
      .eq (.sum .one (.prod tyTwo tyW2)) m0 (.inr .one (.prod tyTwo tyW2) (.pair h0 recCall0)),
      some .muIPV, pMapEq0⟩] = true := rfl

def pRhsStep0 : KProof := mkCong tyW2 nbStep m0 pMapEq0

theorem _s7_rhsStep :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 rhs0 (.case (.inr .one (.prod tyTwo tyW2) (.pair h0 recCall0)) (ktmNil tyTwo) (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0)))),
      some .muIPV, pRhsStep0⟩] = true := rfl

def pCaseBeta0 : KProof :=
  .ax (.d3BetaR .one (.pair h0 recCall0) (ktmNil tyTwo) (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0))))

def pCongFst0 : KProof :=
  mkCong tyW2 (ktmCons tyTwo (flipBit (.var 0)) (.snd (.pair (ktmShift h0) (ktmShift recCall0))))
    (.fst (.pair h0 recCall0)) (.ax (.d2Fst h0 recCall0))

def pCongSnd0 : KProof :=
  mkCong tyW2 (ktmCons tyTwo (flipBit (ktmShift h0)) (.var 0))
    (.snd (.pair h0 recCall0)) (.ax (.d2Snd h0 recCall0))

theorem _s8_caseBeta :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 (.case (.inr .one (.prod tyTwo tyW2) (.pair h0 recCall0)) (ktmNil tyTwo) (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0))))
               (ktmCons tyTwo (flipBit (.fst (.pair h0 recCall0))) (.snd (.pair h0 recCall0))),
      some .muIPV, pCaseBeta0⟩] = true := rfl

theorem _s9_congFst :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 (ktmCons tyTwo (flipBit (.fst (.pair h0 recCall0))) (.snd (.pair h0 recCall0)))
               (ktmCons tyTwo (flipBit h0) (.snd (.pair h0 recCall0))),
      some .muIPV, pCongFst0⟩] = true := rfl

theorem _s10_congSnd :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 (ktmCons tyTwo (flipBit h0) (.snd (.pair h0 recCall0)))
               (ktmCons tyTwo (flipBit h0) recCall0),
      some .muIPV, pCongSnd0⟩] = true := rfl

-- Also test pfFlipFlip
def pfFlipFlip0 : KProof :=
  let pL : KProof := .ax (.d3BetaL .one .unit ktmTT ktmFF)
  let pR : KProof := .ax (.d3BetaR .one .unit ktmTT ktmFF)
  let pFF : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmFF))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmFF) pL) pR
  let pTT : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmTT))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmTT) pR) pL
  mkTwoCases (.var 0) (.eq tyTwo (flipBit (flipBit (.var 0))) (.var 0)) pFF pTT

theorem _s11_flipFlip :
    checkModule [⟨[tyTwo], .eq tyTwo (flipBit (flipBit (.var 0))) (.var 0), some .muIPV, pfFlipFlip0⟩] = true := rfl
