import MuPVLean
open MuPVLean

#print EntryValid

def zcStep : KTm :=
  .case (.var 0)
    ktmZeroN1
    (.case (.fst (.var 0))
      (ktmSucc (.snd (.var 1)))
      (.snd (.var 1)))

def zero_count (w : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 w zcStep w

private def optPrf : Option KProof → KProof
  | some p => p
  | none => .topI

private def ktmTwoCase (scrut tFF tTT : KTm) : KTm :=
  .case scrut (ktmShift tFF) (ktmShift tTT)

private def zcIter (scrut bound : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 scrut zcStep bound

-- Entry 0: n1_le_succ : [tyN1] |- var 0 <= succ (var 0)
private def e0_n1_le_succ : KThmEntry :=
  let x := KTm.var 0
  let pRefl := optPrf (mkSubReflOfTy tyN1 x)
  let pInr := ((KProof.ax (.s3R Ty.one x x)).andE2).impE (KProof.orI2 KFm.bot pRefl)
  let pSucc := ((KProof.ax (.s4 fN1 x (.inr Ty.one tyN1 x))).andE2).impE
    (KProof.orI2 (KFm.eq tyN1 x (ktmSucc x)) pInr)
  { ctx := [tyN1]
    goal := KFm.sub tyN1 tyN1 x (ktmSucc x)
    budget := some .muIPV
    proof := pSucc }

-- Entry 1: n1_succ_le_mono : [tyN1, tyN1] |- var 0 <= var 1 -> succ (var 0) <= succ (var 1)
private def e1_n1_succ_le_mono : KThmEntry :=
  let phi : KFm := KFm.imp (KFm.sub tyN1 tyN1 (.var 1) (.var 0)) (KFm.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  let pBase : KProof :=
    let a := KTm.var 0
    let pS4 := (KProof.ax (.s4 fN1 a (.inl Ty.one tyN1 .unit))).andE1.impE (KProof.hyp 0)
    let pS3L := (KProof.ax (.s3L tyN1 a .unit)).andE1
    let pS1 := (KProof.ax (.s1 a)).andE1
    let pInlBot : KProof :=
      KProof.impI (KFm.sub tyN1 tyN1 a (.inl Ty.one tyN1 .unit))
        (KProof.orE (pS3L.impE (KProof.hyp 0)) (KProof.hyp 0) (pS1.impE (KProof.hyp 0)))
    let pAEq0 : KProof := KProof.orE pS4 (KProof.hyp 0) (KProof.botE (KFm.eq tyN1 a ktmZeroN1) (pInlBot.impE (KProof.hyp 0)))
    let pRefl0 := optPrf (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1))
    let pRes := KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1)) (mkEqSym tyN1 a pAEq0) pRefl0
    KProof.impI (KFm.sub tyN1 tyN1 a ktmZeroN1) pRes
  let pStep : KProof :=
    let y' := KTm.var 0
    let a := KTm.var 1
    let gStep := KFm.sub tyN1 tyN1 a (ktmSucc y')
    let pS4 := (KProof.ax (.s4 fN1 a (.inr Ty.one tyN1 y'))).andE1.impE (KProof.hyp 0)
    let pLeft : KProof :=
      let pReflSY := optPrf (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc y')))
      KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift y'))))
        (mkEqSym tyN1 a (KProof.hyp 0)) pReflSY
    let pRight : KProof :=
      let pS3R := (KProof.ax (.s3R Ty.one a y')).andE1.impE (KProof.hyp 0)
      let pBot := KProof.botE (KFm.sub tyN1 tyN1 (ktmSucc a) (ktmSucc (ktmSucc y'))) (KProof.hyp 0)
      let pSubY : KProof :=
        let pSuccLe := (KProof.hyp 3).impE (KProof.hyp 0)
        let pLeSucc := KProof.lemma 0 [ktmSucc y']
        (KProof.ax (.s5Trans (ktmSucc a) (ktmSucc y') (ktmSucc (ktmSucc y')))).impE (KProof.andI pSuccLe pLeSucc)
      KProof.orE pS3R pBot pSubY
    KProof.impI gStep (KProof.orE pS4 pLeft pRight)
  { ctx := [tyN1, tyN1]
    goal := KFm.imp (KFm.sub tyN1 tyN1 (.var 0) (.var 1)) (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
    budget := some .muIPV
    proof := optPrf (mkN1Ind (.var 1) phi pBase pStep) }

-- Entry 2: two_norm_eq : [tyTwo] |- (var 0).norm = ktmSucc (KTm.unit.norm)
private def e2_two_norm_eq : KThmEntry :=
  let motive : KFm := .eq tyN1 (.norm (.var 0)) (ktmSucc (.norm .unit))
  let pFF := KProof.ax (.n2Inl Ty.one .unit)
  let pTT := KProof.ax (.n2Inr Ty.one .unit)
  { ctx := [tyTwo]
    goal := .eq tyN1 (.norm (.var 0)) (ktmSucc (.norm .unit))
    budget := some .muIPV
    proof := mkTwoCases (.var 0) motive pFF pTT }

-- Entry 3: cons_norm_eq : [tyTwo, tyW2] |- (ktmCons tyTwo (var 0) (var 1)).norm = succ^5 ((var 1).norm)
private def e3_cons_norm_eq : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let c := ktmCons tyTwo h t
  let pIn := KProof.ax (.n2In (fList tyTwo) (.inr Ty.one (tyTwo.prod tyW2) (.pair h t)))
  let pInr := KProof.ax (.n2Inr Ty.one (.pair h t))
  let pPair := KProof.ax (.n2Pair h t)
  let pTwo := KProof.lemma 2 [h]
  let pUnit := KProof.ax .n2Unit
  let pH2 := mkEqTrans tyN1 (.norm h) pTwo (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) pUnit)
  let pAdd1 := mkCong tyN1 (.add (.var 0) (ktmShift (.norm t))) (.norm h) pH2
  let pAdd2 := KProof.ax (.n1AddSucc (ktmSucc ktmZeroN1) (.norm t))
  let pAdd3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmSucc ktmZeroN1) (.norm t)) (KProof.ax (.n1AddSucc ktmZeroN1 (.norm t)))
  let pAdd4 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.add ktmZeroN1 (.norm t)) (KProof.ax (.n1AddZero (.norm t)))
  let pHT := mkEqTrans tyN1 (.add (.norm h) (.norm t)) pAdd1
    (mkEqTrans tyN1 (.add (ktmSucc (ktmSucc ktmZeroN1)) (.norm t)) pAdd2
      (mkEqTrans tyN1 (ktmSucc (.add (ktmSucc ktmZeroN1) (.norm t))) pAdd3 pAdd4))
  let pPair2 := mkEqTrans tyN1 (.norm (.pair h t)) pPair (mkCong tyN1 (ktmSucc (.var 0)) (.add (.norm h) (.norm t)) pHT)
  let pInr2 := mkEqTrans tyN1 (.norm (.inr Ty.one (tyTwo.prod tyW2) (.pair h t))) pInr
    (mkCong tyN1 (ktmSucc (.var 0)) (.norm (.pair h t)) pPair2)
  let pFin := mkEqTrans tyN1 (.norm c) pIn
    (mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr Ty.one (tyTwo.prod tyW2) (.pair h t))) pInr2)
  { ctx := [tyTwo, tyW2]
    goal := .eq tyN1 (.norm c) (ktmSucc (ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t))))))
    budget := some .muIPV
    proof := pFin }

-- Entry 4: tl_norm_le_cons : [tyTwo, tyW2] |- (var 1).norm <= (ktmCons tyTwo (var 0) (var 1)).norm
private def e4_tl_norm_le_cons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let n0 := KTm.norm t
  let n1 := ktmSucc n0
  let n2 := ktmSucc n1
  let n3 := ktmSucc n2
  let n4 := ktmSucc n3
  let n5 := ktmSucc n4
  let stepTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
    (KProof.ax (.s5Trans a b c)).impE (.andI p1 p2)
  let p01 := KProof.lemma 0 [n0]
  let p12 := KProof.lemma 0 [n1]
  let p23 := KProof.lemma 0 [n2]
  let p34 := KProof.lemma 0 [n3]
  let p45 := KProof.lemma 0 [n4]
  let p05 := stepTrans n0 n4 n5 (stepTrans n0 n3 n4 (stepTrans n0 n2 n3 (stepTrans n0 n1 n2 p01 p12) p23) p34) p45
  let pEq := mkEqSym tyN1 (.norm (ktmCons tyTwo h t)) (KProof.lemma 3 [h, t])
  let pFin := KProof.eqE (.sub tyN1 tyN1 (ktmShift n0) (.var 0)) pEq p05
  { ctx := [tyTwo, tyW2]
    goal := .sub tyN1 tyN1 n0 (.norm (ktmCons tyTwo h t))
    budget := some .muIPV
    proof := pFin }

-- Entry 5: zero_norm_eq_nil_norm : [] |- ktmZeroN1.norm = (ktmNil tyTwo).norm
private def e5_zero_norm_eq_nil_norm : KThmEntry :=
  let pZ1 := KProof.ax (.n2In fN1 (.inl Ty.one tyN1 .unit))
  let pZ2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inl Ty.one tyN1 .unit)) (KProof.ax (.n2Inl tyN1 .unit))
  let pZ := mkEqTrans tyN1 (.norm ktmZeroN1) pZ1 pZ2
  let pN1 := KProof.ax (.n2In (fList tyTwo) (.inl Ty.one (tyTwo.prod tyW2) .unit))
  let pN2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inl Ty.one (tyTwo.prod tyW2) .unit))
    (KProof.ax (.n2Inl (tyTwo.prod tyW2) .unit))
  let pN := mkEqTrans tyN1 (.norm (ktmNil tyTwo)) pN1 pN2
  { ctx := []
    goal := .eq tyN1 (.norm ktmZeroN1) (.norm (ktmNil tyTwo))
    budget := some .muIPV
    proof := mkEqTrans tyN1 (.norm ktmZeroN1) pZ (mkEqSym tyN1 (.norm (ktmNil tyTwo)) pN) }

-- Entry 6: iter_nil_eq : [tyW2] |- (ktmNil tyTwo).norm <= (var 0).norm -> zcIter (ktmNil tyTwo) (var 0) = ktmZeroN1
private def e6_iter_nil_eq : KThmEntry :=
  let b := KTm.var 0
  let nil := ktmNil tyTwo
  let dNil := KTm.inl Ty.one (tyTwo.prod tyW2) .unit
  let iterBr := KTm.iter (fList tyTwo) tyN1 (.var 0) zcStep (ktmShift b)
  let mNil := KTm.map (fList tyTwo) [tyW2] dNil [iterBr]
  let cand := iterStepCand (fList tyTwo) tyN1 dNil zcStep b
  let pMapSum := KProof.ax (.d5SumL Ty.one (tyTwo.prod (.var 0)) [tyW2] [iterBr] .unit)
  let pMapOne := KProof.ax (.d5One [tyW2] [iterBr])
  let pMap := mkEqTrans (Ty.one.sum (tyTwo.prod tyN1)) mNil pMapSum
    (mkCong (Ty.one.sum (tyTwo.prod tyN1)) (.inl Ty.one (tyTwo.prod tyN1) (.var 0)) (.map Ty.one [tyW2] .unit [iterBr]) pMapOne)
  let pCand1 := mkCong tyN1 zcStep mNil pMap
  let pBetaL := KProof.ax (.d3BetaL (tyTwo.prod tyN1) .unit ktmZeroN1
    (.case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1))))
  let pCand := mkEqTrans tyN1 cand pCand1 pBetaL
  let pCandNorm : KProof :=
    let pCN := mkCong tyN1 (.norm (.var 0)) cand pCand
    mkEqTrans tyN1 (.norm cand) pCN (KProof.lemma 5 [])
  let pBnd : KProof :=
    KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm b))) (mkEqSym tyN1 (.norm cand) pCandNorm) (.hyp 0)
  let pIter := (KProof.ax (.i1 (fList tyTwo) tyN1 dNil zcStep b)).impE pBnd
  { ctx := [tyW2]
    goal := .imp (.sub tyN1 tyN1 (.norm nil) (.norm b)) (.eq tyN1 (zcIter nil b) ktmZeroN1)
    budget := some .muIPV
    proof := .impI (.sub tyN1 tyN1 (.norm nil) (.norm b)) (mkEqTrans tyN1 (zcIter nil b) pIter pCand) }

-- Entry 7: iter_cons_cand : [tyTwo, tyW2, tyW2] |- iterStepCand (fList tyTwo) tyN1 dCons zcStep (var 2) = rhs
private def e7_iter_cons_cand : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let b := KTm.var 2
  let dCons := KTm.inr Ty.one (tyTwo.prod tyW2) (.pair h t)
  let iterBr := KTm.iter (fList tyTwo) tyN1 (.var 0) zcStep (ktmShift b)
  let recB := zcIter t b
  let mCons := KTm.map (fList tyTwo) [tyW2] dCons [iterBr]
  let cand := iterStepCand (fList tyTwo) tyN1 dCons zcStep b
  let rhs := ktmTwoCase h (ktmSucc recB) recB
  let pSumR := KProof.ax (.d5SumR Ty.one (tyTwo.prod (.var 0)) [tyW2] [iterBr] (.pair h t))
  let pProd := KProof.ax (.d5Prod tyTwo (.var 0) [tyW2] [iterBr] h t)
  let pMapTwo : KProof :=
    let iterBrShift := KTm.iter (fList tyTwo) tyN1 (.var 0) zcStep (ktmShift (ktmShift b))
    let motive := KFm.eq tyTwo (.map tyTwo [tyW2] (.var 0) [iterBrShift]) (.var 0)
    let pFF0 := mkEqTrans tyTwo (.map tyTwo [tyW2] ktmFF [iterBr])
      (KProof.ax (.d5SumL Ty.one Ty.one [tyW2] [iterBr] .unit))
      (mkCong tyTwo (.inl Ty.one Ty.one (.var 0)) (.map Ty.one [tyW2] .unit [iterBr])
        (KProof.ax (.d5One [tyW2] [iterBr])))
    let pTT0 := mkEqTrans tyTwo (.map tyTwo [tyW2] ktmTT [iterBr])
      (KProof.ax (.d5SumR Ty.one Ty.one [tyW2] [iterBr] .unit))
      (mkCong tyTwo (.inr Ty.one Ty.one (.var 0)) (.map Ty.one [tyW2] .unit [iterBr])
        (KProof.ax (.d5One [tyW2] [iterBr])))
    mkTwoCases h motive pFF0 pTT0
  let pMapRec := KProof.ax (.d5Var [tyW2] [iterBr] 0 t)
  let pPair := mkEqTrans (tyTwo.prod tyN1) (.map (tyTwo.prod (.var 0)) [tyW2] (.pair h t) [iterBr]) pProd
    (mkEqTrans (tyTwo.prod tyN1) (.pair (.map tyTwo [tyW2] h [iterBr]) (.map (.var 0) [tyW2] t [iterBr]))
      (mkCong (tyTwo.prod tyN1) (.pair (.var 0) (ktmShift (.map (.var 0) [tyW2] t [iterBr])))
        (.map tyTwo [tyW2] h [iterBr]) pMapTwo)
      (mkCong (tyTwo.prod tyN1) (.pair (ktmShift h) (.var 0))
        (.map (.var 0) [tyW2] t [iterBr]) pMapRec))
  let pMap := mkEqTrans (Ty.one.sum (tyTwo.prod tyN1)) mCons pSumR
    (mkCong (Ty.one.sum (tyTwo.prod tyN1)) (.inr Ty.one (tyTwo.prod tyN1) (.var 0))
      (.map (tyTwo.prod (.var 0)) [tyW2] (.pair h t) [iterBr]) pPair)
  let pCand1 := mkCong tyN1 zcStep mCons pMap
  let pBetaR := KProof.ax (.d3BetaR Ty.one (.pair h recB) ktmZeroN1
    (.case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1))))
  let pCand2 := mkEqTrans tyN1 cand pCand1 pBetaR
  let mid (x : KTm) : KTm :=
    .case (.fst (.pair x recB)) (ktmSucc (.snd (ktmShift (.pair x recB)))) (.snd (ktmShift (.pair x recB)))
  let pMidEqRhs : KProof :=
    let recBS := ktmShift recB
    let midS (x : KTm) : KTm :=
      .case (.fst (.pair x recBS)) (ktmSucc (.snd (ktmShift (.pair x recBS)))) (.snd (ktmShift (.pair x recBS)))
    let motiveS := KFm.eq tyN1 (midS (.var 0)) (ktmTwoCase (.var 0) (ktmSucc recBS) recBS)
    let pL1 := mkCong tyN1
      (.case (.var 0) (ktmSucc (.snd (ktmShift (.pair ktmFF (ktmShift recB))))) (.snd (ktmShift (.pair ktmFF (ktmShift recB)))))
      (.fst (.pair ktmFF recB)) (KProof.ax (.d2Fst ktmFF recB))
    let pL2 := KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (.snd (ktmShift (.pair ktmFF recB)))) (.snd (ktmShift (.pair ktmFF recB))))
    let pL3 := mkCong tyN1 (ktmSucc (.var 0)) (.snd (.pair ktmFF recB)) (KProof.ax (.d2Snd ktmFF recB))
    let pLR := KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (ktmShift recB)) (ktmShift recB))
    let pFF := mkEqTrans tyN1 (mid ktmFF)
      (mkEqTrans tyN1 (mid ktmFF) pL1 (mkEqTrans tyN1 (.case ktmFF (ktmSucc (.snd (ktmShift (.pair ktmFF recB)))) (.snd (ktmShift (.pair ktmFF recB)))) pL2 pL3))
      (mkEqSym tyN1 (ktmTwoCase ktmFF (ktmSucc recB) recB) pLR)
    let pR1 := mkCong tyN1
      (.case (.var 0) (ktmSucc (.snd (ktmShift (.pair ktmTT (ktmShift recB))))) (.snd (ktmShift (.pair ktmTT (ktmShift recB)))))
      (.fst (.pair ktmTT recB)) (KProof.ax (.d2Fst ktmTT recB))
    let pR2 := KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (.snd (ktmShift (.pair ktmTT recB)))) (.snd (ktmShift (.pair ktmTT recB))))
    let pR3 := KProof.ax (.d2Snd ktmTT recB)
    let pRR := KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (ktmShift recB)) (ktmShift recB))
    let pTT := mkEqTrans tyN1 (mid ktmTT)
      (mkEqTrans tyN1 (mid ktmTT) pR1 (mkEqTrans tyN1 (.case ktmTT (ktmSucc (.snd (ktmShift (.pair ktmTT recB)))) (.snd (ktmShift (.pair ktmTT recB)))) pR2 pR3))
      (mkEqSym tyN1 (ktmTwoCase ktmTT (ktmSucc recB) recB) pRR)
    mkTwoCases h motiveS pFF pTT
  { ctx := [tyTwo, tyW2, tyW2]
    goal := .eq tyN1 cand rhs
    budget := some .muIPV
    proof := mkEqTrans tyN1 cand pCand2 pMidEqRhs }

-- Entry 8: iter_cons_norm_le : [tyTwo, tyW2, tyW2] |- recB.norm <= t.norm -> rhs.norm <= (cons h t).norm
private def e8_iter_cons_norm_le : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let b := KTm.var 2
  let recB := zcIter t b
  let rhs := ktmTwoCase h (ktmSucc recB) recB
  let consHT := ktmCons tyTwo h t
  let recBS := ktmShift recB
  let tS := ktmShift t
  let motive := KFm.sub tyN1 tyN1
    (.norm (ktmTwoCase (.var 0) (ktmSucc recBS) recBS))
    (.norm (ktmCons tyTwo (.var 0) tS))
  let pFF : KProof :=
    let pBeta := KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (ktmShift recB)) (ktmShift recB))
    let pN1 := KProof.ax (.n2In fN1 (.inr Ty.one tyN1 recB))
    let pN2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr Ty.one tyN1 recB)) (KProof.ax (.n2Inr Ty.one recB))
    let pNormEq := mkEqTrans tyN1 (.norm (ktmTwoCase ktmFF (ktmSucc recB) recB))
      (mkCong tyN1 (.norm (.var 0)) (ktmTwoCase ktmFF (ktmSucc recB) recB) pBeta)
      (mkEqTrans tyN1 (.norm (ktmSucc recB)) pN1 pN2)
    let pM1 := (KProof.lemma 1 [(.norm recB), (.norm t)]).impE (KProof.hyp 0)
    let pM2 := (KProof.lemma 1 [ktmSucc (.norm recB), ktmSucc (.norm t)]).impE pM1
    let pL1 := KProof.lemma 0 [ktmSucc (ktmSucc (.norm t))]
    let pL2 := KProof.lemma 0 [ktmSucc (ktmSucc (ktmSucc (.norm t)))]
    let pL3 := KProof.lemma 0 [ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t))))]
    let st (x y z : KTm) (p1 p2 : KProof) : KProof := (KProof.ax (.s5Trans x y z)).impE (KProof.andI p1 p2)
    let p25 := st (ktmSucc (ktmSucc (.norm t))) (ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t)))))
      (ktmSucc (ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t))))))
      (st (ktmSucc (ktmSucc (.norm t))) (ktmSucc (ktmSucc (ktmSucc (.norm t)))) (ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t))))) pL1 pL2)
      pL3
    let pSub1 := st (ktmSucc (ktmSucc (.norm recB))) (ktmSucc (ktmSucc (.norm t)))
      (ktmSucc (ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t)))))) pM2 p25
    let pSub2 := KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (ktmSucc (ktmShift (.norm recB)))) (.var 0))
      (mkEqSym tyN1 (.norm (ktmCons tyTwo ktmFF t)) (KProof.lemma 3 [ktmFF, t])) pSub1
    KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (ktmShift (.norm (ktmCons tyTwo ktmFF t))))
      (mkEqSym tyN1 (.norm (ktmTwoCase ktmFF (ktmSucc recB) recB)) pNormEq) pSub2
  let pTT : KProof :=
    let pBeta := KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (ktmShift recB)) (ktmShift recB))
    let pNormEq := mkCong tyN1 (.norm (.var 0)) (ktmTwoCase ktmTT (ktmSucc recB) recB) pBeta
    let pSub1 := (KProof.ax (.s5Trans (.norm recB) (.norm t) (.norm (ktmCons tyTwo ktmTT t)))).impE
      (KProof.andI (KProof.hyp 0) (KProof.lemma 4 [ktmTT, t]))
    KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (ktmShift (.norm (ktmCons tyTwo ktmTT t))))
      (mkEqSym tyN1 (.norm (ktmTwoCase ktmTT (ktmSucc recB) recB)) pNormEq) pSub1
  { ctx := [tyTwo, tyW2, tyW2]
    goal := KFm.imp (KFm.sub tyN1 tyN1 (.norm recB) (.norm t)) (KFm.sub tyN1 tyN1 (.norm rhs) (.norm consHT))
    budget := some .muIPV
    proof := KProof.impI (KFm.sub tyN1 tyN1 (.norm recB) (.norm t)) (mkTwoCases h motive pFF pTT) }

-- Entry 9: iter_cons_step : [tyTwo, tyW2, tyW2] |- (recB.norm <= t.norm /\ (cons h t).norm <= B.norm) -> zcIter (cons h t) B = rhs
private def e9_iter_cons_step : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let b := KTm.var 2
  let consHT := ktmCons tyTwo h t
  let dCons := KTm.inr Ty.one (tyTwo.prod tyW2) (.pair h t)
  let cand := iterStepCand (fList tyTwo) tyN1 dCons zcStep b
  let recB := zcIter t b
  let rhs := ktmTwoCase h (ktmSucc recB) recB
  let ante := KFm.and (KFm.sub tyN1 tyN1 (.norm recB) (.norm t)) (KFm.sub tyN1 tyN1 (.norm consHT) (.norm b))
  let pRhsLeCons := (KProof.lemma 8 [h, t, b]).impE (KProof.andE1 (KProof.hyp 0))
  let pRhsLeB := (KProof.ax (.s5Trans (.norm rhs) (.norm consHT) (.norm b))).impE
    (KProof.andI pRhsLeCons (KProof.andE2 (KProof.hyp 0)))
  let pCandEq := KProof.lemma 7 [h, t, b]
  let pCandLeB := KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (ktmShift (.norm b)))
    (mkCong tyN1 (.norm (.var 0)) rhs (mkEqSym tyN1 cand pCandEq)) pRhsLeB
  let pIter := (KProof.ax (.i1 (fList tyTwo) tyN1 dCons zcStep b)).impE pCandLeB
  { ctx := [tyTwo, tyW2, tyW2]
    goal := KFm.imp ante (KFm.eq tyN1 (zcIter consHT b) rhs)
    budget := some .muIPV
    proof := KProof.impI ante (mkEqTrans tyN1 (zcIter consHT b) pIter pCandEq) }

-- Entry 10: zero_count_inv : [tyW2, tyW2, tyW2] |- (u.norm <= B1.norm /\ u.norm <= B2.norm) -> (zcIter u B1 = zcIter u B2 /\ (zcIter u B1).norm <= u.norm)
private def e10_zero_count_inv : KThmEntry :=
  let invFm (x b1 b2 : KTm) : KFm :=
    KFm.imp (KFm.and (KFm.sub tyN1 tyN1 (.norm x) (.norm b1)) (KFm.sub tyN1 tyN1 (.norm x) (.norm b2)))
            (KFm.and (KFm.eq tyN1 (zcIter x b1) (zcIter x b2)) (KFm.sub tyN1 tyN1 (.norm (zcIter x b1)) (.norm x)))
  let phi := invFm (.var 0) (.var 2) (.var 3)
  let pBase : KProof :=
    let nil := ktmNil tyTwo
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    let ante := KFm.and (KFm.sub tyN1 tyN1 (.norm nil) (.norm b1)) (KFm.sub tyN1 tyN1 (.norm nil) (.norm b2))
    let p1 := (KProof.lemma 6 [b1]).impE (KProof.andE1 (KProof.hyp 0))
    let p2 := (KProof.lemma 6 [b2]).impE (KProof.andE2 (KProof.hyp 0))
    let pEq := mkEqTrans tyN1 (zcIter nil b1) p1 (mkEqSym tyN1 (zcIter nil b2) p2)
    let pZeroNorm := KProof.lemma 5 []
    let pIterNormEq := mkEqTrans tyN1 (.norm (zcIter nil b1)) (mkCong tyN1 (.norm (.var 0)) (zcIter nil b1) p1) pZeroNorm
    let pRefl := optPrf (mkSubReflOfTy tyN1 (.norm nil))
    let pNormLe := KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (.norm nil)) (mkEqSym tyN1 (.norm (zcIter nil b1)) pIterNormEq) pRefl
    KProof.impI ante (KProof.andI pEq pNormLe)
  let pStep : KProof :=
    let tl := KTm.var 0
    let hd := KTm.var 1
    let b1 := KTm.var 3
    let b2 := KTm.var 4
    let consHT := ktmCons tyTwo hd tl
    let ante := KFm.and (KFm.sub tyN1 tyN1 (.norm consHT) (.norm b1)) (KFm.sub tyN1 tyN1 (.norm consHT) (.norm b2))
    let pTlCons := KProof.lemma 4 [hd, tl]
    let pTlB1 := (KProof.ax (.s5Trans (.norm tl) (.norm consHT) (.norm b1))).impE (KProof.andI pTlCons (KProof.andE1 (KProof.hyp 0)))
    let pTlB2 := (KProof.ax (.s5Trans (.norm tl) (.norm consHT) (.norm b2))).impE (KProof.andI pTlCons (KProof.andE2 (KProof.hyp 0)))
    let pIH : KProof := (KProof.hyp 1).impE (KProof.andI pTlB1 pTlB2)
    let pRecEq := pIH.andE1
    let pRec1Le := pIH.andE2
    let pRec2Le := KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (ktmShift (.norm tl)))
      (mkCong tyN1 (.norm (.var 0)) (zcIter tl b1) pRecEq) pRec1Le
    let pIter1 := (KProof.lemma 9 [hd, tl, b1]).impE (KProof.andI pRec1Le (KProof.andE1 (KProof.hyp 0)))
    let pIter2 := (KProof.lemma 9 [hd, tl, b2]).impE (KProof.andI pRec2Le (KProof.andE2 (KProof.hyp 0)))
    let rhs1 := ktmTwoCase hd (ktmSucc (zcIter tl b1)) (zcIter tl b1)
    let rhs2 := ktmTwoCase hd (ktmSucc (zcIter tl b2)) (zcIter tl b2)
    let pRhsEq : KProof :=
      let rec1S := ktmShift (zcIter tl b1)
      let rec2S := ktmShift (zcIter tl b2)
      let motive := KFm.eq tyN1 (ktmTwoCase (.var 0) (ktmSucc rec1S) rec1S) (ktmTwoCase (.var 0) (ktmSucc rec2S) rec2S)
      let pFF := mkEqTrans tyN1 (ktmTwoCase ktmFF (ktmSucc (zcIter tl b1)) (zcIter tl b1))
        (KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (ktmShift (zcIter tl b1))) (ktmShift (zcIter tl b1))))
        (mkEqTrans tyN1 (ktmSucc (zcIter tl b1))
          (mkCong tyN1 (ktmSucc (.var 0)) (zcIter tl b1) pRecEq)
          (mkEqSym tyN1 (ktmTwoCase ktmFF (ktmSucc (zcIter tl b2)) (zcIter tl b2))
            (KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (ktmShift (zcIter tl b2))) (ktmShift (zcIter tl b2))))))
      let pTT := mkEqTrans tyN1 (ktmTwoCase ktmTT (ktmSucc (zcIter tl b1)) (zcIter tl b1))
        (KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (ktmShift (zcIter tl b1))) (ktmShift (zcIter tl b1))))
        (mkEqTrans tyN1 (zcIter tl b1) pRecEq
          (mkEqSym tyN1 (ktmTwoCase ktmTT (ktmSucc (zcIter tl b2)) (zcIter tl b2))
            (KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (ktmShift (zcIter tl b2))) (ktmShift (zcIter tl b2))))))
      mkTwoCases hd motive pFF pTT
    let pMainEq := mkEqTrans tyN1 (zcIter consHT b1) pIter1 (mkEqTrans tyN1 rhs1 pRhsEq (mkEqSym tyN1 (zcIter consHT b2) pIter2))
    let pRhs1Le := (KProof.lemma 8 [hd, tl, b1]).impE pRec1Le
    let pNormLe := KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consHT)))
      (mkEqSym tyN1 (.norm rhs1) (mkCong tyN1 (.norm (.var 0)) (zcIter consHT b1) pIter1)) pRhs1Le
    KProof.impI ante (KProof.andI pMainEq pNormLe)
  { ctx := [tyW2, tyW2, tyW2]
    goal := invFm (.var 0) (.var 1) (.var 2)
    budget := some .muIPV
    proof := optPrf (mkListInd tyTwo (.var 0) phi pBase pStep) }

-- Entry 11: zero_count_nil : [] |- zero_count (ktmNil tyTwo) = ktmZeroN1
private def e11_zero_count_nil : KThmEntry :=
  let nil := ktmNil tyTwo
  { ctx := []
    goal := KFm.eq tyN1 (zero_count nil) ktmZeroN1
    budget := some .muIPV
    proof := (KProof.lemma 6 [nil]).impE (optPrf (mkSubReflOfTy tyN1 (.norm nil))) }

-- Entry 12: zero_count_cons : [tyTwo, tyW2] |- zero_count (ktmCons tyTwo (var 0) (var 1)) = case (var 0) (succ (shift (zero_count (var 1)))) (shift (zero_count (var 1)))
private def e12_zero_count_cons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let pInv : KProof := (KProof.lemma 10 [t, consHT, t]).impE (KProof.andI (KProof.lemma 4 [h, t]) (optPrf (mkSubReflOfTy tyN1 (.norm t))))
  let pRecEq := pInv.andE1
  let pRecLe := pInv.andE2
  let pStep := (KProof.lemma 9 [h, t, consHT]).impE (KProof.andI pRecLe (optPrf (mkSubReflOfTy tyN1 (.norm consHT))))
  let targetRhs := ktmTwoCase h (ktmSucc (zero_count t)) (zero_count t)
  let pTwo : KProof :=
    let r1S := ktmShift (zcIter t consHT)
    let r2S := ktmShift (zero_count t)
    let motive := KFm.eq tyN1 (ktmTwoCase (.var 0) (ktmSucc r1S) r1S) (ktmTwoCase (.var 0) (ktmSucc r2S) r2S)
    let pFF := mkEqTrans tyN1 (ktmTwoCase ktmFF (ktmSucc (zcIter t consHT)) (zcIter t consHT))
      (KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (ktmShift (zcIter t consHT))) (ktmShift (zcIter t consHT))))
      (mkEqTrans tyN1 (ktmSucc (zcIter t consHT))
        (mkCong tyN1 (ktmSucc (.var 0)) (zcIter t consHT) pRecEq)
        (mkEqSym tyN1 (ktmTwoCase ktmFF (ktmSucc (zero_count t)) (zero_count t))
          (KProof.ax (.d3BetaL Ty.one .unit (ktmSucc (ktmShift (zero_count t))) (ktmShift (zero_count t))))))
    let pTT := mkEqTrans tyN1 (ktmTwoCase ktmTT (ktmSucc (zcIter t consHT)) (zcIter t consHT))
      (KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (ktmShift (zcIter t consHT))) (ktmShift (zcIter t consHT))))
      (mkEqTrans tyN1 (zcIter t consHT) pRecEq
        (mkEqSym tyN1 (ktmTwoCase ktmTT (ktmSucc (zero_count t)) (zero_count t))
          (KProof.ax (.d3BetaR Ty.one .unit (ktmSucc (ktmShift (zero_count t))) (ktmShift (zero_count t))))))
    mkTwoCases h motive pFF pTT
  { ctx := [tyTwo, tyW2]
    goal := KFm.eq tyN1 (zero_count consHT) targetRhs
    budget := some .muIPV
    proof := mkEqTrans tyN1 (zero_count consHT) pStep pTwo }

-- Entry 13: zero_count_hit_kpt
private def e13_zero_count_hit_kpt : KThmEntry :=
  let goalKpt : KFm := KFm.exists_ tyW2 (KFm.forall_ tyW2 (KFm.imp (KFm.eq tyN1 (zero_count (.var 0)) (.var 2)) (KFm.eq tyN1 (zero_count (.var 1)) (.var 2))))
  let exHit : KFm := KFm.exists_ tyW2 (KFm.eq tyN1 (zero_count (.var 0)) (.var 1))
  let pLem := KProof.lem exHit
  let kptBody (kIdx : Nat) : KFm := KFm.forall_ tyW2 (KFm.imp (KFm.eq tyN1 (zero_count (.var 0)) (.var (kIdx + 1))) (KFm.eq tyN1 (zero_count (.var 1)) (.var (kIdx + 1))))
  let pLeft : KProof :=
    let pBody : KProof :=
      let pForall : KProof :=
        KProof.impI (KFm.eq tyN1 (zero_count (.var 0)) (.var 2)) (KProof.hyp 1)
      KProof.existsI tyW2 (kptBody 2) (.var 0) (KProof.forallI tyW2 pForall)
    KProof.existsE goalKpt (KProof.hyp 0) pBody
  let pRight : KProof :=
    let nil := ktmNil tyTwo
    let pForall : KProof :=
      let pEx : KProof := KProof.existsI tyW2 (KFm.eq tyN1 (zero_count (.var 0)) (.var 2)) (.var 0) (KProof.hyp 0)
      let pBot : KProof := KProof.impE (KProof.hyp 1) pEx
      KProof.impI (KFm.eq tyN1 (zero_count (.var 0)) (.var 1)) (KProof.botE (KFm.eq tyN1 (zero_count nil) (.var 1)) pBot)
    KProof.existsI tyW2 (kptBody 1) nil (KProof.forallI tyW2 pForall)
  { ctx := [tyN1, tyW2]
    goal := goalKpt
    budget := some .muPV
    proof := KProof.orE pLem pLeft pRight }

private def allEntries : List KThmEntry :=
  [ e0_n1_le_succ, e1_n1_succ_le_mono, e2_two_norm_eq, e3_cons_norm_eq,
    e4_tl_norm_le_cons, e5_zero_norm_eq_nil_norm, e6_iter_nil_eq,
    e7_iter_cons_cand, e8_iter_cons_norm_le, e9_iter_cons_step,
    e10_zero_count_inv, e11_zero_count_nil, e12_zero_count_cons,
    e13_zero_count_hit_kpt ]

def diagEntries : List EnvEntry → List KThmEntry → Nat → List (Nat × Bool)
  | _, [], _ => []
  | env, e :: es, i =>
    match checkEntry env e with
    | some item => (i, true) :: diagEntries (env ++ [item]) es (i + 1)
    | none =>
      let dummy : EnvEntry := { ctx := e.ctx, goal := e.goal, fp := e.budget.getD .muIPV }
      (i, false) :: diagEntries (env ++ [dummy]) es (i + 1)

#eval diagEntries [] allEntries 0

-- Diagnostic for e1 subparts:
private def diagE1 : List (String × Bool) :=
  let env0 : List EnvEntry := [{ ctx := e0_n1_le_succ.ctx, goal := e0_n1_le_succ.goal, fp := .muIPV }]
  let phi : KFm := KFm.imp (KFm.sub tyN1 tyN1 (.var 1) (.var 0)) (KFm.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  let a0 := KTm.var 0
  let s4_0 := checkKAxiom [tyN1, tyN1] (.s4 fN1 a0 (.inl Ty.one tyN1 .unit))
  let s3L_0 := checkKAxiom [tyN1, tyN1] (.s3L tyN1 a0 .unit)
  let s1_0 := checkKAxiom [tyN1, tyN1] (.s1 a0)
  let pS4 := (KProof.ax (.s4 fN1 a0 (.inl Ty.one tyN1 .unit))).andE1.impE (KProof.hyp 0)
  let pS3L := (KProof.ax (.s3L tyN1 a0 .unit)).andE1
  let pS1 := (KProof.ax (.s1 a0)).andE1
  let pInlBot := KProof.impI (KFm.sub tyN1 tyN1 a0 (.inl Ty.one tyN1 .unit))
    (KProof.orE (pS3L.impE (KProof.hyp 0)) (KProof.hyp 0) (pS1.impE (KProof.hyp 0)))
  let pAEq0 := KProof.orE pS4 (KProof.hyp 0) (KProof.botE (KFm.eq tyN1 a0 ktmZeroN1) (pInlBot.impE (KProof.hyp 0)))
  let pRefl0 := optPrf (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1))
  let pRes := KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1)) (mkEqSym tyN1 a0 pAEq0) pRefl0
  let pBase := KProof.impI (KFm.sub tyN1 tyN1 a0 ktmZeroN1) pRes
  let y' := KTm.var 0
  let a1 := KTm.var 1
  let gStep := KFm.sub tyN1 tyN1 a1 (ktmSucc y')
  let pS4s := (KProof.ax (.s4 fN1 a1 (.inr Ty.one tyN1 y'))).andE1.impE (KProof.hyp 0)
  let pReflSY := optPrf (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc y')))
  let pLeft := KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift y')))) (mkEqSym tyN1 a1 (KProof.hyp 0)) pReflSY
  let pS3Rs := (KProof.ax (.s3R Ty.one a1 y')).andE1.impE (KProof.hyp 0)
  let pBot := KProof.botE (KFm.sub tyN1 tyN1 (ktmSucc a1) (ktmSucc (ktmSucc y'))) (KProof.hyp 0)
  let pSubY := (KProof.ax (.s5Trans (ktmSucc a1) (ktmSucc y') (ktmSucc (ktmSucc y')))).impE
    (KProof.andI ((KProof.hyp 3).impE (KProof.hyp 0)) (KProof.lemma 0 [ktmSucc y']))
  let pRight := KProof.orE pS3Rs pBot pSubY
  let pStep := KProof.impI gStep (KProof.orE pS4s pLeft pRight)
  [ ("s4_0", s4_0.isSome), ("s3L_0", s3L_0.isSome), ("s1_0", s1_0.isSome),
    ("pInlBot", (synthProof env0 [tyN1, tyN1] [KFm.sub tyN1 tyN1 a0 ktmZeroN1] pInlBot).isSome),
    ("pAEq0", (synthProof env0 [tyN1, tyN1] [KFm.sub tyN1 tyN1 a0 ktmZeroN1] pAEq0).isSome),
    ("pBase", (synthProof env0 [tyN1, tyN1] [] pBase).isSome),
    ("pLeft", (synthProof env0 [tyN1, tyN1, tyN1] [KFm.eq tyN1 a1 (ktmSucc y'), gStep, phi] pLeft).isSome),
    ("pSubY", (synthProof env0 [tyN1, tyN1, tyN1] [KFm.sub tyN1 tyN1 a1 y', KFm.sub tyN1 tyN1 a1 (.inr Ty.one tyN1 y'), gStep, phi] pSubY).isSome),
    ("pRight", (synthProof env0 [tyN1, tyN1, tyN1] [KFm.sub tyN1 tyN1 a1 (.inr Ty.one tyN1 y'), gStep, phi] pRight).isSome),
    ("pStep", (synthProof env0 [tyN1, tyN1, tyN1] [phi] pStep).isSome),
    ("mkN1Ind", (mkN1Ind (.var 1) phi pBase pStep).isSome) ]

#eval diagE1
def _probe_stop : Nat := "stop"
