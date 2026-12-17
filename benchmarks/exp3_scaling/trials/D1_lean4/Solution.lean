import MuPVLean
open MuPVLean

def flipBit (b : KTm) : KTm :=
  .case b ktmTT ktmFF

def neg_bits (w : KTm) : KTm :=
  .map (tyList (.var 0)) [tyTwo] w [flipBit (.var 0)]

private def pfNegBitsNil : KProof :=
  let f := fList (.var 0)
  let bs := [flipBit (.var 0)]
  let alphas' := [tyW2, tyTwo]
  let bs' := [neg_bits (.var 0), flipBit (.var 0)]
  let nilArg := KTm.inl .one (.prod tyTwo tyW2) .unit
  let p1 : KProof := .ax (.d5Mu f [tyTwo] bs nilArg)
  let p2 : KProof := .ax (.d5SumL .one (.prod (.var 1) (.var 0)) alphas' bs' .unit)
  let p3 : KProof := .ax (.d5One alphas' bs')
  let p23 : KProof :=
    mkEqTrans (.sum .one (.prod tyTwo tyW2)) (.map f alphas' nilArg bs') p2
      (mkCong (.sum .one (.prod tyTwo tyW2)) (.inl .one (.prod tyTwo tyW2) (.var 0)) (.map .one alphas' .unit bs') p3)
  mkEqTrans tyW2 (neg_bits (ktmNil tyTwo)) p1
    (mkCong tyW2 (.in_ (fList tyTwo) (.var 0)) (.map f alphas' nilArg bs') p23)

private def pfNegBitsCons : KProof :=
  let f := fList (.var 0)
  let bs := [flipBit (.var 0)]
  let alphas' := [tyW2, tyTwo]
  let bs' := [neg_bits (.var 0), flipBit (.var 0)]
  let h := KTm.var 0
  let t := KTm.var 1
  let pairHT := KTm.pair h t
  let consArg := KTm.inr .one (.prod tyTwo tyW2) pairHT
  let p1 : KProof := .ax (.d5Mu f [tyTwo] bs consArg)
  let p2 : KProof := .ax (.d5SumR .one (.prod (.var 1) (.var 0)) alphas' bs' pairHT)
  let p3 : KProof := .ax (.d5Prod (.var 1) (.var 0) alphas' bs' h t)
  let p4L : KProof := .ax (.d5Var alphas' bs' 1 h)
  let p4R : KProof := .ax (.d5Var alphas' bs' 0 t)
  let p4LCong : KProof :=
    mkCong (.prod tyTwo tyW2) (.pair (.var 0) (.map (.var 0) alphas' (ktmShift t) bs'))
      (.map (.var 1) alphas' h bs') p4L
  let p4RCong : KProof :=
    mkCong (.prod tyTwo tyW2) (.pair (flipBit (ktmShift h)) (.var 0))
      (.map (.var 0) alphas' t bs') p4R
  let pProdEq : KProof :=
    mkEqTrans (.prod tyTwo tyW2) (.map (.prod (.var 1) (.var 0)) alphas' pairHT bs') p3
      (mkEqTrans (.prod tyTwo tyW2) (.pair (.map (.var 1) alphas' h bs') (.map (.var 0) alphas' t bs')) p4LCong p4RCong)
  let pSumEq : KProof :=
    mkEqTrans (.sum .one (.prod tyTwo tyW2)) (.map f alphas' consArg bs') p2
      (mkCong (.sum .one (.prod tyTwo tyW2)) (.inr .one (.prod tyTwo tyW2) (.var 0))
        (.map (.prod (.var 1) (.var 0)) alphas' pairHT bs') pProdEq)
  mkEqTrans tyW2 (neg_bits (ktmCons tyTwo h t)) p1
    (mkCong tyW2 (.in_ (fList tyTwo) (.var 0)) (.map f alphas' consArg bs') pSumEq)

private def pfClosedNegBitsCons : KProof :=
  .forallI tyW2 (.forallI tyTwo pfNegBitsCons)

private def pfFlipFlip (h : KTm) : KProof :=
  let pL : KProof := .ax (.d3BetaL .one .unit ktmTT ktmFF)
  let pR : KProof := .ax (.d3BetaR .one .unit ktmTT ktmFF)
  let pFF : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmFF))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmFF) pL) pR
  let pTT : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmTT))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmTT) pR) pL
  mkTwoCases h (.eq tyTwo (flipBit (flipBit (.var 0))) (.var 0)) pFF pTT

private def pfD1Comp : KProof :=
  let pNil1 := pfNegBitsNil
  let pNilOuter := mkCong tyW2 (neg_bits (.var 0)) (neg_bits (ktmNil tyTwo)) pNil1
  let pNil := mkEqTrans tyW2 (neg_bits (neg_bits (ktmNil tyTwo))) pNilOuter pNil1
  let t := KTm.var 0
  let h := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let p1 : KProof := .forallE (.forallE pfClosedNegBitsCons t) h
  let pStep1 : KProof := mkCong tyW2 (neg_bits (.var 0)) (neg_bits consHT) p1
  let pStep2 : KProof := .forallE (.forallE pfClosedNegBitsCons (neg_bits t)) (flipBit h)
  let pFlip := pfFlipFlip h
  let pCongHead : KProof :=
    mkCong tyW2 (ktmCons tyTwo (.var 0) (neg_bits (neg_bits (ktmShift t)))) (flipBit (flipBit h)) pFlip
  let pCongTail : KProof :=
    mkCong tyW2 (ktmCons tyTwo (ktmShift h) (.var 0)) (neg_bits (neg_bits t)) (.hyp 0)
  let p12 := mkEqTrans tyW2 (neg_bits (neg_bits consHT)) pStep1 pStep2
  let p13 := mkEqTrans tyW2 (neg_bits (neg_bits consHT)) p12 pCongHead
  let pCons := mkEqTrans tyW2 (neg_bits (neg_bits consHT)) p13 pCongTail
  (mkListInd tyTwo (.var 0) (.eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0)) pNil pCons).getD (.eqI (.var 0))

theorem neg_bits_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  checkSingle_sound
    ⟨[], .eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo), some .muIPV, pfNegBitsNil⟩
    .muIPV rfl rfl

theorem neg_bits_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1)))) :=
  checkSingle_sound
    ⟨[tyTwo, tyW2],
      .eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1))),
      some .muIPV, pfNegBitsCons⟩
    .muIPV rfl rfl

theorem d1_comp :
    NDPrv Footprint.muIPV [tyW2] [] (.eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0)) :=
  checkSingle_sound
    ⟨[tyW2], .eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0), some .muIPV, pfD1Comp⟩
    .muIPV rfl rfl
