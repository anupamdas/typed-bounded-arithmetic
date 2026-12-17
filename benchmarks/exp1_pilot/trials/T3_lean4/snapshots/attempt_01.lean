import MuPVLean
open MuPVLean

def bnot (x : KTm) : KTm :=
  .case x ktmTT ktmFF

def band (a b : KTm) : KTm :=
  .case a ktmFF (ktmShift b)

def bor (a b : KTm) : KTm :=
  .case a (ktmShift b) ktmTT

private def has_tt_step : KTm :=
  .case (.var 0) ktmFF (bor (.fst (.var 0)) (.snd (.var 0)))

def has_tt (w : KTm) : KTm :=
  .iter fW2 tyTwo w has_tt_step ktmTT

private def has_tt_iter_branch : KTm :=
  .iter fW2 tyTwo (.var 0) (ktmRen (upRen Nat.succ) has_tt_step) (ktmShift ktmTT)

-- Lemma 0: in [x : tyTwo], norm(x) <= norm(ktmTT)
private def entryTwoNormLe : KThmEntry :=
  let x := KTm.var 0
  let motive := KFm.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT)
  let pRefl := (mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI
  let pFFEqUnit := KProof.ax (.n2Inl .one .unit)
  let pTTEqUnit := KProof.ax (.n2Inr .one .unit)
  let pFFEqTT := mkEqTrans tyN1 (.norm ktmFF) pFFEqUnit (mkEqSym tyN1 (.norm ktmTT) pTTEqUnit)
  let pTTEqFF := mkEqSym tyN1 (.norm ktmFF) pFFEqTT
  let pFF := KProof.eqE (.sub tyN1 tyN1 (.var 0) (.norm ktmTT)) pTTEqFF pRefl
  let prf := mkTwoCases x motive pFF pRefl
  { ctx := [tyTwo]
  , goal := .sub tyN1 tyN1 (.norm x) (.norm ktmTT)
  , budget := some Footprint.muIPV
  , proof := prf }

-- Lemma 1: in [b : tyTwo], map tyTwo [tyW2] b [has_tt_iter_branch] = b
private def entryMapTwoId : KThmEntry :=
  let b := KTm.var 0
  let motive := KFm.eq tyTwo (.map tyTwo [tyW2] (.var 0) [has_tt_iter_branch]) (.var 0)
  let pOne := KProof.ax (.d5One [tyW2] [has_tt_iter_branch])
  let pFF1 := KProof.ax (.d5SumL .one .one [tyW2] [has_tt_iter_branch] .unit)
  let pFF2 := mkCong tyTwo (.inl .one .one (.var 0)) (.map .one [tyW2] .unit [has_tt_iter_branch]) pOne
  let pFF := mkEqTrans tyTwo (.map tyTwo [tyW2] ktmFF [has_tt_iter_branch]) pFF1 pFF2
  let pTT1 := KProof.ax (.d5SumR .one .one [tyW2] [has_tt_iter_branch] .unit)
  let pTT2 := mkCong tyTwo (.inr .one .one (.var 0)) (.map .one [tyW2] .unit [has_tt_iter_branch]) pOne
  let pTT := mkEqTrans tyTwo (.map tyTwo [tyW2] ktmTT [has_tt_iter_branch]) pTT1 pTT2
  let prf := mkTwoCases b motive pFF pTT
  { ctx := [tyTwo]
  , goal := .eq tyTwo (.map tyTwo [tyW2] b [has_tt_iter_branch]) b
  , budget := some Footprint.muIPV
  , proof := prf }

-- Lemma 2: has_tt_nil
private def entryHasTtNil : KThmEntry :=
  let prod22 := Ty.prod tyTwo tyTwo
  let sum22 := Ty.sum .one prod22
  let v := KTm.inl .one (.prod tyTwo tyW2) .unit
  let mapped := KTm.map fW2 [tyW2] v [has_tt_iter_branch]
  let cand := iterStepCand fW2 tyTwo v has_tt_step ktmTT
  let pMapSum := KProof.ax (.d5SumL .one (.prod tyTwo (.var 0)) [tyW2] [has_tt_iter_branch] .unit)
  let pMapOne := KProof.ax (.d5One [tyW2] [has_tt_iter_branch])
  let pInlEq := mkCong sum22 (.inl .one prod22 (.var 0)) (.map .one [tyW2] .unit [has_tt_iter_branch]) pMapOne
  let pMappedEq := mkEqTrans sum22 mapped pMapSum pInlEq
  let pCand1 := mkCong tyTwo (.case (.var 0) ktmFF (bor (.fst (.var 0)) (.snd (.var 0)))) mapped pMappedEq
  let pBetaL := KProof.ax (.d3BetaL prod22 .unit ktmFF (bor (.fst (.var 0)) (.snd (.var 0))))
  let pCandEqFF := mkEqTrans tyTwo cand pCand1 pBetaL
  let pBound := KProof.lemma 0 [cand]
  let pIter := KProof.impE (.ax (.i1 fW2 tyTwo v has_tt_step ktmTT)) pBound
  let prf := mkEqTrans tyTwo (has_tt (ktmNil tyTwo)) pIter pCandEqFF
  { ctx := []
  , goal := .eq tyTwo (has_tt (ktmNil tyTwo)) ktmFF
  , budget := some Footprint.muIPV
  , proof := prf }

-- Lemma 3: has_tt_cons
private def entryHasTtCons : KThmEntry :=
  let b := KTm.var 0
  let w := KTm.var 1
  let prod22 := Ty.prod tyTwo tyTwo
  let sum22 := Ty.sum .one prod22
  let pairBW := KTm.pair b w
  let v := KTm.inr .one (.prod tyTwo tyW2) pairBW
  let mapped := KTm.map fW2 [tyW2] v [has_tt_iter_branch]
  let cand := iterStepCand fW2 tyTwo v has_tt_step ktmTT
  let mapB := KTm.map tyTwo [tyW2] b [has_tt_iter_branch]
  let mapW := KTm.map (.var 0) [tyW2] w [has_tt_iter_branch]
  let mapPair := KTm.map (.prod tyTwo (.var 0)) [tyW2] pairBW [has_tt_iter_branch]
  let pMapSum := KProof.ax (.d5SumR .one (.prod tyTwo (.var 0)) [tyW2] [has_tt_iter_branch] pairBW)
  let pMapProd := KProof.ax (.d5Prod tyTwo (.var 0) [tyW2] [has_tt_iter_branch] b w)
  let pMapB := KProof.lemma 1 [b]
  let pMapW := KProof.ax (.d5Var [tyW2] [has_tt_iter_branch] 0 w)
  let pPairL := mkCong prod22 (.pair (.var 0) (ktmShift mapW)) mapB pMapB
  let pPairR := mkCong prod22 (.pair (ktmShift b) (.var 0)) mapW pMapW
  let pPairEq := mkEqTrans prod22 (.pair mapB mapW) pPairL pPairR
  let pProdEq := mkEqTrans prod22 mapPair pMapProd pPairEq
  let pInrEq := mkCong sum22 (.inr .one prod22 (.var 0)) mapPair pProdEq
  let pMappedEq := mkEqTrans sum22 mapped pMapSum pInrEq
  let pCand1 := mkCong tyTwo (.case (.var 0) ktmFF (bor (.fst (.var 0)) (.snd (.var 0)))) mapped pMappedEq
  let pairVal := KTm.pair b (has_tt w)
  let pBetaR := KProof.ax (.d3BetaR .one pairVal ktmFF (bor (.fst (.var 0)) (.snd (.var 0))))
  let pFst := KProof.ax (.d2Fst b (has_tt w))
  let pSnd := KProof.ax (.d2Snd b (has_tt w))
  let pBor1 := mkCong tyTwo (bor (.var 0) (ktmShift (.snd pairVal))) (.fst pairVal) pFst
  let pBor2 := mkCong tyTwo (bor (ktmShift b) (.var 0)) (.snd pairVal) pSnd
  let pBor := mkEqTrans tyTwo (bor (.fst pairVal) (.snd pairVal)) pBor1 pBor2
  let pCandEq := mkEqTrans tyTwo cand pCand1 (mkEqTrans tyTwo (.case (.inr .one prod22 pairVal) ktmFF (bor (.fst (.var 0)) (.snd (.var 0)))) pBetaR pBor)
  let pBound := KProof.lemma 0 [cand]
  let pIter := KProof.impE (.ax (.i1 fW2 tyTwo v has_tt_step ktmTT)) pBound
  let prf := mkEqTrans tyTwo (has_tt (ktmCons tyTwo b w)) pIter pCandEq
  { ctx := [tyTwo, tyW2]
  , goal := .eq tyTwo (has_tt (ktmCons tyTwo b w)) (bor b (has_tt w))
  , budget := some Footprint.muIPV
  , proof := prf }

-- Lemma 4: has_tt_kpt
private def entryHasTtKpt : KThmEntry :=
  let wWit := ktmCons tyTwo ktmTT (ktmNil tyTwo)
  let body := KFm.forall_ tyW2
    (.imp (.eq tyTwo (band (.var 3) (has_tt (.var 0))) ktmTT)
          (.eq tyTwo (band (.var 3) (has_tt (.var 1))) ktmTT))
  let motive := KFm.imp (.eq tyTwo (band (.var 0) (has_tt (.var 1))) ktmTT)
                        (.eq tyTwo (band (.var 0) (has_tt wWit)) ktmTT)
  -- In [w_star : tyW2, w_def : tyW2, mask : tyTwo]:
  let pFF : KProof :=
    let ante := KFm.eq tyTwo (band ktmFF (has_tt (.var 0))) ktmTT
    let consq := KFm.eq tyTwo (band ktmFF (has_tt wWit)) ktmTT
    let pBeta := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift (has_tt (.var 0))))
    let pSym := mkEqSym tyTwo (band ktmFF (has_tt (.var 0))) pBeta
    let pFFeqTT := mkEqTrans tyTwo ktmFF pSym (.hyp 0)
    let pBot := KProof.impE (.ax (.d3Disj .unit .unit)) pFFeqTT
    KProof.impI ante (KProof.botE consq pBot)
  let pTT : KProof :=
    let ante := KFm.eq tyTwo (band ktmTT (has_tt (.var 0))) ktmTT
    let pBandTT := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift (has_tt wWit)))
    let pHasTtCons := KProof.lemma 3 [ktmTT, ktmNil tyTwo]
    let pBorTT := KProof.ax (.d3BetaR .one .unit (ktmShift (has_tt (ktmNil tyTwo))) ktmTT)
    let pWitTT := mkEqTrans tyTwo (has_tt wWit) pHasTtCons pBorTT
    let pGoal := mkEqTrans tyTwo (band ktmTT (has_tt wWit)) pBandTT pWitTT
    KProof.impI ante pGoal
  let pCases := mkTwoCases (.var 2) motive pFF pTT
  let pForall := KProof.forallI tyW2 pCases
  let prf := KProof.existsI tyW2 body wWit pForall
  { ctx := [tyW2, tyTwo]
  , goal := .exists_ tyW2 body
  , budget := some Footprint.muPV
  , proof := prf }

private def solutionModule : List KThmEntry :=
  [entryTwoNormLe, entryMapTwoId, entryHasTtNil, entryHasTtCons, entryHasTtKpt]

private theorem solutionModuleValid : ModuleValid solutionModule :=
  checkModule_sound solutionModule rfl

theorem has_tt_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyTwo (has_tt (ktmNil tyTwo)) ktmFF) :=
  solutionModuleValid.2.2.1.2.2

theorem has_tt_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo (has_tt (ktmCons tyTwo (.var 0) (.var 1))) (bor (.var 0) (has_tt (.var 1)))) :=
  solutionModuleValid.2.2.2.1.2.2

theorem has_tt_kpt :
    NDPrv Footprint.muPV [tyW2, tyTwo] []
      (.exists_ tyW2 (.forall_ tyW2
        (.imp (.eq tyTwo (band (.var 3) (has_tt (.var 0))) ktmTT)
              (.eq tyTwo (band (.var 3) (has_tt (.var 1))) ktmTT)))) :=
  solutionModuleValid.2.2.2.2.1.2.2
