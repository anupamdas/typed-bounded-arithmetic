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

private def succN : Nat → KTm → KTm
  | 0, x => x
  | n + 1, x => ktmSucc (succN n x)

private def pfSubRefl (ty : Ty) (t : KTm) : KProof :=
  (mkSubReflOfTy ty t).getD (.eqI t)

private def pfLeTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  .impE (.ax (.s5Trans a b c)) (.andI p1 p2)

private def pfNormMono (a b : KTm) (pSub : KProof) : KProof :=
  .impE (.ax (.s5NormMono a b)) pSub

private def pfLeSuccStep (a b : KTm) (pLe : KProof) : KProof :=
  let sumTy := Ty.sum .one tyN1
  let inrB := KTm.inr .one tyN1 b
  let g1 := kfmGuardEq tyN1 sumTy (.eq tyN1 a inrB)
  let pInr : KProof := .impE (.andE2 (.ax (.s3R .one a b))) (.orI2 g1 pLe)
  let g2 := kfmGuardEq tyN1 tyN1 (.eq tyN1 a (ktmSucc b))
  .impE (.andE2 (.ax (.s4 fN1 a inrB))) (.orI2 g2 pInr)

private def pfSuccLeMonoCore : KProof :=
  let x := KTm.var 1
  let y := KTm.var 0
  let phi : KFm := .imp (.sub tyN1 tyN1 x y) (.sub tyN1 tyN1 (ktmSucc x) (ktmSucc y))
  let x0 := KTm.var 0
  let goalBase := KFm.sub tyN1 tyN1 (ktmSucc x0) (ktmSucc ktmZeroN1)
  let pRefl0 := pfSubRefl tyN1 (ktmSucc ktmZeroN1)
  let pBaseEq : KProof :=
    .eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1)) (mkEqSym tyN1 x0 (.hyp 0)) pRefl0
  let inl0 := KTm.inl .one tyN1 .unit
  let pBaseUnit : KProof :=
    .botE goalBase (.impE (.andE1 (.ax (.s1 x0))) (.hyp 0))
  let pBaseInl : KProof :=
    .orE (.impE (.andE1 (.ax (.s3L tyN1 x0 .unit))) (.hyp 0))
      (.botE goalBase (.hyp 0))
      pBaseUnit
  let pBase : KProof :=
    .impI (.sub tyN1 tyN1 x0 ktmZeroN1)
      (.orE (.impE (.andE1 (.ax (.s4 fN1 x0 inl0))) (.hyp 0)) pBaseEq pBaseInl)
  let k := KTm.var 0
  let xs := KTm.var 1
  let goalStep := KFm.sub tyN1 tyN1 (ktmSucc xs) (ktmSucc (ktmSucc k))
  let pReflS := pfSubRefl tyN1 (ktmSucc (ktmSucc k))
  let pStepEq : KProof :=
    .eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k)))) (mkEqSym tyN1 xs (.hyp 0)) pReflS
  let inrK := KTm.inr .one tyN1 k
  let pStepLe : KProof :=
    pfLeSuccStep (ktmSucc xs) (ktmSucc k) (.impE (.hyp 3) (.hyp 0))
  let pStepInr : KProof :=
    .orE (.impE (.andE1 (.ax (.s3R .one xs k))) (.hyp 0))
      (.botE goalStep (.hyp 0))
      pStepLe
  let pStep : KProof :=
    .impI (.sub tyN1 tyN1 xs (ktmSucc k))
      (.orE (.impE (.andE1 (.ax (.s4 fN1 xs inrK))) (.hyp 0)) pStepEq pStepInr)
  (mkN1Ind (.var 1) phi pBase pStep).getD (.eqI (.var 0))

private def pfClosedSuccLeMono : KProof :=
  .forallI tyN1 (.forallI tyN1 pfSuccLeMonoCore)

private def pfSuccLeMonoN : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, p => p
  | n + 1, a, b, p =>
    let pPrev := pfSuccLeMonoN n a b p
    let sa := succN n a
    let sb := succN n b
    .impE (.forallE (.forallE pfClosedSuccLeMono sb) sa) pPrev

private def pfBitNorm (h : KTm) : KProof :=
  let target := succN 2 ktmZeroN1
  let pFF1 : KProof := .ax (.n2Inl .one .unit)
  let pU : KProof := .ax .n2Unit
  let pFF2 : KProof := mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) pU
  let pFF : KProof := mkEqTrans tyN1 (.norm ktmFF) pFF1 pFF2
  let pTT1 : KProof := .ax (.n2Inr .one .unit)
  let pTT : KProof := mkEqTrans tyN1 (.norm ktmTT) pTT1 pFF2
  mkTwoCases h (.eq tyN1 (.norm (.var 0)) target) pFF pTT

private def pfNormConsEq (h t : KTm) : KProof :=
  let pairHT := KTm.pair h t
  let inrHT := KTm.inr .one (.prod tyTwo tyW2) pairHT
  let consHT := ktmCons tyTwo h t
  let e1 : KProof := .ax (.n2In (fList tyTwo) inrHT)
  let e2 : KProof := mkCong tyN1 (ktmSucc (.var 0)) (.norm inrHT) (.ax (.n2Inr .one pairHT))
  let e3 : KProof := mkCong tyN1 (succN 2 (.var 0)) (.norm pairHT) (.ax (.n2Pair h t))
  let e4 : KProof := mkCong tyN1 (succN 3 (.add (.var 0) (.norm (ktmShift t)))) (.norm h) (pfBitNorm h)
  let e5 : KProof := mkCong tyN1 (succN 3 (.var 0)) (.add (succN 2 ktmZeroN1) (.norm t))
    (.ax (.n1AddSucc (ktmSucc ktmZeroN1) (.norm t)))
  let e6 : KProof := mkCong tyN1 (succN 4 (.var 0)) (.add (ktmSucc ktmZeroN1) (.norm t))
    (.ax (.n1AddSucc ktmZeroN1 (.norm t)))
  let e7 : KProof := mkCong tyN1 (succN 5 (.var 0)) (.add ktmZeroN1 (.norm t))
    (.ax (.n1AddZero (.norm t)))
  let p12 := mkEqTrans tyN1 (.norm consHT) e1 e2
  let p13 := mkEqTrans tyN1 (.norm consHT) p12 e3
  let p14 := mkEqTrans tyN1 (.norm consHT) p13 e4
  let p15 := mkEqTrans tyN1 (.norm consHT) p14 e5
  let p16 := mkEqTrans tyN1 (.norm consHT) p15 e6
  mkEqTrans tyN1 (.norm consHT) p16 e7

private def pfPrecConsMono (h1 h2 t1 t2 : KTm) (pLe : KProof) : KProof :=
  let c1 := ktmCons tyTwo h1 t1
  let c2 := ktmCons tyTwo h2 t2
  let pS5 := pfSuccLeMonoN 5 (.norm t1) (.norm t2) pLe
  let e1 := pfNormConsEq h1 t1
  let e2 := pfNormConsEq h2 t2
  let pL := .eqE (.sub tyN1 tyN1 (.var 0) (succN 5 (.norm (ktmShift t2)))) (mkEqSym tyN1 (.norm c1) e1) pS5
  .eqE (.sub tyN1 tyN1 (.norm (ktmShift c1)) (.var 0)) (mkEqSym tyN1 (.norm c2) e2) pL

private def pfTSubCons (h t : KTm) : KProof :=
  let pRefl := pfSubRefl tyW2 t
  let pairHT := KTm.pair h t
  let inrHT := KTm.inr .one (.prod tyTwo tyW2) pairHT
  let consHT := ktmCons tyTwo h t
  let pPair : KProof :=
    .impE (.andE2 (.ax (.s2 t h t)))
      (.orI2 ((kfmGuardEq tyW2 (.prod tyTwo tyW2) (.eq tyW2 t pairHT)).or (.sub tyW2 tyTwo t h)) pRefl)
  let pInr : KProof :=
    .impE (.andE2 (.ax (.s3R .one t pairHT)))
      (.orI2 (kfmGuardEq tyW2 (.sum .one (.prod tyTwo tyW2)) (.eq tyW2 t inrHT)) pPair)
  let pCons : KProof :=
    .impE (.andE2 (.ax (.s4 (fList tyTwo) t inrHT)))
      (.orI2 (kfmGuardEq tyW2 tyW2 (.eq tyW2 t consHT)) pInr)
  pfNormMono t consHT pCons

private def pfIterNil (b : KTm) (pPrecNil : KProof) : KProof :=
  let nilArg := KTm.inl .one (.prod tyTwo tyW2) .unit
  let bSh := ktmShift b
  let recFn := KTm.iter (fList tyTwo) tyW2 (.var 0) nbStep bSh
  let m := KTm.map (fList tyTwo) [tyW2] nilArg [recFn]
  let rhs := ktmSubst (scons m KTm.var) nbStep
  let pMapSum : KProof := .ax (.d5SumL .one (.prod (tyShift tyTwo) (.var 0)) [tyW2] [recFn] .unit)
  let pMapOne : KProof := .ax (.d5One [tyW2] [recFn])
  let pMapEq : KProof :=
    mkEqTrans (.sum .one (.prod tyTwo tyW2)) m pMapSum
      (mkCong (.sum .one (.prod tyTwo tyW2)) (.inl .one (.prod tyTwo tyW2) (.var 0)) (.map .one [tyW2] .unit [recFn]) pMapOne)
  let pRhsStep : KProof := mkCong tyW2 nbStep m pMapEq
  let pCaseBeta : KProof :=
    .ax (.d3BetaL (.prod tyTwo tyW2) .unit (ktmNil tyTwo) (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0))))
  let pRhsEqNil : KProof := mkEqTrans tyW2 rhs pRhsStep pCaseBeta
  let pPrecRhs : KProof := .eqE (kfmPrec (.var 0) bSh) (mkEqSym tyW2 rhs pRhsEqNil) pPrecNil
  let pI1 : KProof := .impE (.ax (.i1 (fList tyTwo) tyW2 nilArg nbStep b)) pPrecRhs
  mkEqTrans tyW2 (.iter (fList tyTwo) tyW2 (ktmNil tyTwo) nbStep b) pI1 pRhsEqNil

private def pfIterConsStep (h t b : KTm) (pPrecResB : KProof) : KProof :=
  let pairHT := KTm.pair h t
  let consArg := KTm.inr .one (.prod tyTwo tyW2) pairHT
  let recFnIn (bOut : KTm) : KTm := KTm.iter (fList tyTwo) tyW2 (.var 0) nbStep (ktmShift bOut)
  let recFn := recFnIn b
  let recCall := KTm.iter (fList tyTwo) tyW2 t nbStep b
  let m := KTm.map (fList tyTwo) [tyW2] consArg [recFn]
  let rhs := ktmSubst (scons m KTm.var) nbStep
  let prodBody := Ty.prod (tyShift tyTwo) (.var 0)
  let sumProdTy := Ty.sum .one (.prod tyTwo tyW2)
  let pSumR : KProof := .ax (.d5SumR .one prodBody [tyW2] [recFn] pairHT)
  let pProd : KProof := .ax (.d5Prod (tyShift tyTwo) (.var 0) [tyW2] [recFn] h t)
  let pTwoFF : KProof :=
    mkEqTrans tyTwo (.map tyTwo [tyW2] ktmFF [recFn])
      (.ax (.d5SumL .one .one [tyW2] [recFn] .unit))
      (mkCong tyTwo (.inl .one .one (.var 0)) (.map .one [tyW2] .unit [recFn]) (.ax (.d5One [tyW2] [recFn])))
  let pTwoTT : KProof :=
    mkEqTrans tyTwo (.map tyTwo [tyW2] ktmTT [recFn])
      (.ax (.d5SumR .one .one [tyW2] [recFn] .unit))
      (mkCong tyTwo (.inr .one .one (.var 0)) (.map .one [tyW2] .unit [recFn]) (.ax (.d5One [tyW2] [recFn])))
  let pMapTwo : KProof :=
    mkTwoCases h (.eq tyTwo (.map tyTwo [tyW2] (.var 0) [recFnIn (ktmShift b)]) (.var 0)) pTwoFF pTwoTT
  let pMapVar : KProof := .ax (.d5Var [tyW2] [recFn] 0 t)
  let pPairL : KProof :=
    mkCong (.prod tyTwo tyW2) (.pair (.var 0) (.map (.var 0) [tyW2] (ktmShift t) [recFnIn (ktmShift b)]))
      (.map tyTwo [tyW2] h [recFn]) pMapTwo
  let pPairR : KProof :=
    mkCong (.prod tyTwo tyW2) (.pair (ktmShift h) (.var 0))
      (.map (.var 0) [tyW2] t [recFn]) pMapVar
  let pPairEq : KProof :=
    mkEqTrans (.prod tyTwo tyW2) (.map prodBody [tyW2] pairHT [recFn]) pProd
      (mkEqTrans (.prod tyTwo tyW2) (.pair (.map tyTwo [tyW2] h [recFn]) (.map (.var 0) [tyW2] t [recFn])) pPairL pPairR)
  let pMapEq : KProof :=
    mkEqTrans sumProdTy m pSumR
      (mkCong sumProdTy (.inr .one (.prod tyTwo tyW2) (.var 0)) (.map prodBody [tyW2] pairHT [recFn]) pPairEq)
  let pRhsStep : KProof := mkCong tyW2 nbStep m pMapEq
  let pCaseBeta : KProof :=
    .ax (.d3BetaR .one (.pair h recCall) (ktmNil tyTwo) (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0))))
  let pFst : KProof := .ax (.d2Fst h recCall)
  let pSnd : KProof := .ax (.d2Snd h recCall)
  let pCongFst : KProof :=
    mkCong tyW2 (ktmCons tyTwo (flipBit (.var 0)) (.snd (.pair (ktmShift h) (ktmShift recCall))))
      (.fst (.pair h recCall)) pFst
  let pCongSnd : KProof :=
    mkCong tyW2 (ktmCons tyTwo (flipBit (ktmShift h)) (.var 0))
      (.snd (.pair h recCall)) pSnd
  let pRhsEq : KProof :=
    mkEqTrans tyW2 rhs pRhsStep
      (mkEqTrans tyW2 (.case (.inr .one (.prod tyTwo tyW2) (.pair h recCall)) (ktmNil tyTwo) (ktmCons tyTwo (flipBit (.fst (.var 0))) (.snd (.var 0)))) pCaseBeta
        (mkEqTrans tyW2 (ktmCons tyTwo (flipBit (.fst (.pair h recCall))) (.snd (.pair h recCall))) pCongFst pCongSnd))
  let pPrecRhs : KProof := .eqE (kfmPrec (.var 0) (ktmShift b)) (mkEqSym tyW2 rhs pRhsEq) pPrecResB
  let pI1 : KProof := .impE (.ax (.i1 (fList tyTwo) tyW2 consArg nbStep b)) pPrecRhs
  mkEqTrans tyW2 (.iter (fList tyTwo) tyW2 (ktmCons tyTwo h t) nbStep b) pI1 pRhsEq

private def pfIterIndCore : KProof :=
  let w := KTm.var 0
  let phiIter : KFm :=
    .forall_ tyW2
      (.imp (kfmPrec (.var 1) (.var 0))
        (.and (kfmPrec (.iter (fList tyTwo) tyW2 (.var 1) nbStep (.var 0)) (.var 1))
              (.eq tyW2 (.iter (fList tyTwo) tyW2 (.var 1) nbStep (.var 0)) (neg_bits (.var 1)))))
  -- Nil case: ctx = [tyW2]
  let bNil := KTm.var 0
  let iterNilB := KTm.iter (fList tyTwo) tyW2 (ktmNil tyTwo) nbStep bNil
  let pNilIter := pfIterNil bNil (.hyp 0)
  let pNilRefl := pfSubRefl tyN1 (.norm (ktmNil tyTwo))
  let pNilPrec := .eqE (kfmPrec (.var 0) (ktmNil tyTwo)) (mkEqSym tyW2 iterNilB pNilIter) pNilRefl
  let pNilSelf := pfIterNil (ktmNil tyTwo) pNilRefl
  let pNilEq := mkEqTrans tyW2 iterNilB pNilIter (mkEqSym tyW2 (neg_bits (ktmNil tyTwo)) pNilSelf)
  let pNil : KProof :=
    .forallI tyW2 (.impI (kfmPrec (ktmNil tyTwo) bNil) (.andI pNilPrec pNilEq))
  -- Cons case: after forallI tyW2 and impI, Var 0 = b, Var 1 = t, Var 2 = h; Hyp 0 = kfmPrec (cons h t) b, Hyp 1 = IH
  let b := KTm.var 0
  let t := KTm.var 1
  let h := KTm.var 2
  let consHT := ktmCons tyTwo h t
  let iterConsB := KTm.iter (fList tyTwo) tyW2 consHT nbStep b
  let pTLeCons := pfTSubCons h t
  let pTLeB := pfLeTrans (.norm t) (.norm consHT) (.norm b) pTLeCons (.hyp 0)
  let pIHB := .impE (.forallE (.hyp 1) b) pTLeB
  let pRecPrecB := KProof.andE1 pIHB
  let pRecEqB := KProof.andE2 pIHB
  let pConsPrecB := pfPrecConsMono (flipBit h) h (.iter (fList tyTwo) tyW2 t nbStep b) t pRecPrecB
  let pResLeB := pfLeTrans (.norm (ktmCons tyTwo (flipBit h) (.iter (fList tyTwo) tyW2 t nbStep b))) (.norm consHT) (.norm b) pConsPrecB (.hyp 0)
  let pUnfoldB := pfIterConsStep h t b pResLeB
  let pUnfoldB' :=
    mkEqTrans tyW2 iterConsB pUnfoldB
      (mkCong tyW2 (ktmCons tyTwo (flipBit (ktmShift h)) (.var 0)) (.iter (fList tyTwo) tyW2 t nbStep b) pRecEqB)
  let pIHC := .impE (.forallE (.hyp 1) consHT) pTLeCons
  let pConsPrecSelf := pfPrecConsMono (flipBit h) h (.iter (fList tyTwo) tyW2 t nbStep consHT) t (.andE1 pIHC)
  let pUnfoldSelf := pfIterConsStep h t consHT pConsPrecSelf
  let pUnfoldSelf' :=
    mkEqTrans tyW2 (neg_bits consHT) pUnfoldSelf
      (mkCong tyW2 (ktmCons tyTwo (flipBit (ktmShift h)) (.var 0)) (.iter (fList tyTwo) tyW2 t nbStep consHT) (.andE2 pIHC))
  let pGoalPrec : KProof :=
    .eqE (kfmPrec (.var 0) (ktmShift consHT)) (mkEqSym tyW2 iterConsB pUnfoldB) pConsPrecB
  let pGoalEq : KProof :=
    mkEqTrans tyW2 iterConsB pUnfoldB' (mkEqSym tyW2 (neg_bits consHT) pUnfoldSelf')
  let pCons : KProof :=
    .forallI tyW2 (.impI (kfmPrec consHT b) (.andI pGoalPrec pGoalEq))
  (mkListInd tyTwo w phiIter pNil pCons).getD (.eqI w)

private def pfClosedIterInd : KProof :=
  .forallI tyW2 pfIterIndCore

private def pfNegBitsNil : KProof :=
  pfIterNil (ktmNil tyTwo) (pfSubRefl tyN1 (.norm (ktmNil tyTwo)))

private def pfNegBitsCons : KProof :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let pTLeCons := pfTSubCons h t
  let pIHC := .impE (.forallE (.forallE pfClosedIterInd t) consHT) pTLeCons
  let pConsPrecSelf := pfPrecConsMono (flipBit h) h (.iter (fList tyTwo) tyW2 t nbStep consHT) t (.andE1 pIHC)
  let pUnfoldSelf := pfIterConsStep h t consHT pConsPrecSelf
  mkEqTrans tyW2 (neg_bits consHT) pUnfoldSelf
    (mkCong tyW2 (ktmCons tyTwo (flipBit (ktmShift h)) (.var 0)) (.iter (fList tyTwo) tyW2 t nbStep consHT) (.andE2 pIHC))

private def pfClosedNegBitsCons : KProof :=
  .forallI tyW2 (.forallI tyTwo pfNegBitsCons)

private def pfFlipFlip (h : KTm) : KProof :=
  let pL : KProof := .ax (.d3BetaL .one .unit ktmTT ktmFF)
  let pR : KProof := .ax (.d3BetaR .one .unit ktmTT ktmFF)
  let pFF : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmFF))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmFF) pL)
      pR
  let pTT : KProof :=
    mkEqTrans tyTwo (flipBit (flipBit ktmTT))
      (mkCong tyTwo (flipBit (.var 0)) (flipBit ktmTT) pR)
      pL
  mkTwoCases h (.eq tyTwo (flipBit (flipBit (.var 0))) (.var 0)) pFF pTT

private def pfD1Comp : KProof :=
  let pNil1 := pfNegBitsNil
  let pNilOuter := mkCong tyW2 (neg_bits (.var 0)) (neg_bits (ktmNil tyTwo)) pNil1
  let pNil := mkEqTrans tyW2 (neg_bits (neg_bits (ktmNil tyTwo))) pNilOuter pNil1
  -- Cons case: Var 0 = t, Var 1 = h, Hyp 0 = neg_bits (neg_bits t) = t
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
