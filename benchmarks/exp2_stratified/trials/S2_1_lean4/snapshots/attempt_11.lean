import MuPVLean
open MuPVLean

-- Object-level Boolean helpers matching specification
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))

private def ktmTwoN1 : KTm := ktmSucc (ktmSucc ktmZeroN1)
private def fW2 : Ty := fList tyTwo
private def prodTwoW2 : Ty := tyTwo.prod tyW2
private def nilW2 : KTm := ktmNil tyTwo
private def consW2 (h t : KTm) : KTm := ktmCons tyTwo h t
private def vNilW2 : KTm := .inl .one prodTwoW2 .unit
private def vConsW2 (h t : KTm) : KTm := .inr .one prodTwoW2 (h.pair t)

private def stepWP : KTm :=
  .case (.var 0) ktmFF (_bxor (.fst (.var 0)) (.snd (.var 0)))

private def stepMB (m : KTm) : KTm :=
  .case (.var 0) nilW2 (consW2 (_band (ktmShift (ktmShift m)) (.fst (.var 0))) (.snd (.var 0)))

def word_parity (w : KTm) : KTm :=
  .iter fW2 tyTwo w stepWP ktmFF

private def mask_bits_bounded (m w b : KTm) : KTm :=
  .iter fW2 tyW2 w (stepMB m) b

def mask_bits (m w : KTm) : KTm :=
  mask_bits_bounded m w w

-- Sanity checks on macro substitution behavior
example (σ : Nat → KTm) : ktmSubst σ (word_parity (.var 0)) = word_parity (σ 0) := rfl
example (σ : Nat → KTm) : ktmSubst σ (mask_bits (.var 0) (.var 1)) = mask_bits (σ 0) (σ 1) := rfl

-- Proof construction helpers
private def subRefl (ty : Ty) (tm : KTm) : KProof :=
  (mkSubReflOfTy ty tm).getD KProof.topI

private def listInd (elemTy : Ty) (u : KTm) (phi : KFm) (pNil pCons : KProof) : KProof :=
  (mkListInd elemTy u phi pNil pCons).getD KProof.topI

private def n1Ind (u : KTm) (phi : KFm) (pBase pSucc : KProof) : KProof :=
  (mkN1Ind u phi pBase pSucc).getD KProof.topI

private def eqSym := mkEqSym
private def eqTrans := mkEqTrans
private def cong := mkCong

-- Proves (.map tyTwo [tyW2] h [step]) = h
private def mkMapTwoId (h step : KTm) : KProof :=
  let stepL := ktmRen (upRen Nat.succ) step
  let motive := KFm.eq tyTwo (.map tyTwo [tyW2] (.var 0) [stepL]) (.var 0)
  let pFF :=
    let pSum := KProof.ax (.d5SumL .one .one [tyW2] [step] .unit)
    let pOne := KProof.ax (.d5One [tyW2] [step])
    let pInl := cong tyTwo (.inl .one .one (.var 0)) (.map .one [tyW2] .unit [step]) pOne
    eqTrans tyTwo (.map tyTwo [tyW2] ktmFF [step]) pSum pInl
  let pTT :=
    let pSum := KProof.ax (.d5SumR .one .one [tyW2] [step] .unit)
    let pOne := KProof.ax (.d5One [tyW2] [step])
    let pInr := cong tyTwo (.inr .one .one (.var 0)) (.map .one [tyW2] .unit [step]) pOne
    eqTrans tyTwo (.map tyTwo [tyW2] ktmTT [step]) pSum pInr
  mkTwoCases h motive pFF pTT

-- Proves .norm ktmFF = ktmTwoN1
private def pNormFF : KProof :=
  let p1 := KProof.ax (.n2Inl .one .unit)
  let p2 := KProof.ax .n2Unit
  let p3 := cong tyN1 (ktmSucc (.var 0)) (.norm .unit) p2
  eqTrans tyN1 (.norm ktmFF) p1 p3

-- Proves .norm ktmTT = ktmTwoN1
private def pNormTT : KProof :=
  let p1 := KProof.ax (.n2Inr .one .unit)
  let p2 := KProof.ax .n2Unit
  let p3 := cong tyN1 (ktmSucc (.var 0)) (.norm .unit) p2
  eqTrans tyN1 (.norm ktmTT) p1 p3

-- Entry 0: [tyTwo] |- (.var 0).norm = ktmTwoN1
private def eNormTwoEq : KThmEntry :=
  { ctx := [tyTwo]
    goal := .eq tyN1 (.norm (.var 0)) ktmTwoN1
    budget := some Footprint.muIPV
    proof := mkTwoCases (.var 0) (.eq tyN1 (.norm (.var 0)) ktmTwoN1) pNormFF pNormTT }

-- Entry 1: [tyTwo, tyN1] |- (.var 0).norm.add (.var 1) = ktmSucc (ktmSucc (.var 1))
private def eNormTwoAddEq : KThmEntry :=
  let a := KTm.var 0
  let n := KTm.var 1
  let pA := KProof.lemma 0 [a]
  let pCong := cong tyN1 ((.var 0).add (ktmShift n)) (.norm a) pA
  let pS1 := KProof.ax (.n1AddSucc (ktmSucc ktmZeroN1) n)
  let pS2 := cong tyN1 (ktmSucc (.var 0)) ((ktmSucc ktmZeroN1).add n) (KProof.ax (.n1AddSucc ktmZeroN1 n))
  let pZ := cong tyN1 (ktmSucc (ktmSucc (.var 0))) (ktmZeroN1.add n) (KProof.ax (.n1AddZero n))
  { ctx := [tyTwo, tyN1]
    goal := .eq tyN1 ((.norm a).add n) (ktmSucc (ktmSucc n))
    budget := some Footprint.muIPV
    proof := eqTrans tyN1 ((.norm a).add n) pCong (eqTrans tyN1 (ktmTwoN1.add n) pS1 (eqTrans tyN1 (ktmSucc ((ktmSucc ktmZeroN1).add n)) pS2 pZ)) }

-- Entry 2: [] |- word_parity nilW2 = ktmFF
private def eWordParityNil : KThmEntry :=
  let iterBranch := KTm.iter fW2 tyTwo (.var 0) (ktmRen (upRen Nat.succ) stepWP) (ktmShift ktmFF)
  let mapped := KTm.map fW2 [tyW2] vNilW2 [iterBranch]
  let cand := iterStepCand fW2 tyTwo vNilW2 stepWP ktmFF
  let pMap :=
    let pSum := KProof.ax (.d5SumL .one ((tyShift tyTwo).prod (.var 0)) [tyW2] [iterBranch] .unit)
    let pOne := KProof.ax (.d5One [tyW2] [iterBranch])
    let pInl := cong (tyOne.sum prodTwoW2) (.inl .one prodTwoW2 (.var 0)) (.map .one [tyW2] .unit [iterBranch]) pOne
    eqTrans (tyOne.sum prodTwoW2) mapped pSum pInl
  let pCandCase := cong tyTwo stepWP mapped pMap
  let pBeta := KProof.ax (.d3BetaL prodTwoW2 .unit ktmFF (_bxor (.fst (.var 0)) (.snd (.var 0))))
  let pCand := eqTrans tyTwo cand pCandCase pBeta
  let pNormLe :=
    let pNormEq := cong tyN1 (.norm (.var 0)) cand pCand
    let pRefl := subRefl tyN1 (.norm ktmFF)
    KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm ktmFF))) (eqSym tyN1 (.norm cand) pNormEq) pRefl
  let pIter := (KProof.ax (.i1 fW2 tyTwo vNilW2 stepWP ktmFF)).impE pNormLe
  { ctx := []
    goal := .eq tyTwo (word_parity nilW2) ktmFF
    budget := some Footprint.muIPV
    proof := eqTrans tyTwo (word_parity nilW2) pIter pCand }

-- Proves (_bxor a b).norm <= ktmFF.norm in any context G where a, b : tyTwo
private def mkBxorNormLe (a b : KTm) : KProof :=
  let goalFF := KFm.sub tyN1 tyN1 (.norm (_bxor (.var 0) (ktmShift b))) (.norm ktmFF)
  let pBranch (res : KTm) (pRes : KProof) (pNormRes : KProof) : KProof :=
    let pNormEq := cong tyN1 (.norm (.var 0)) res pRes
    let pNormFF := eqTrans tyN1 (.norm res) pNormEq (eqTrans tyN1 (.norm ktmFF) pNormRes (eqSym tyN1 (.norm ktmFF) pNormFF))
    let pRefl := subRefl tyN1 (.norm ktmFF)
    KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm ktmFF))) (eqSym tyN1 (.norm res) pNormFF) pRefl
  -- Case a = FF: _bxor FF b = b
  let pAFF :=
    let mB := KFm.sub tyN1 tyN1 (.norm (_bxor ktmFF (.var 0))) (.norm ktmFF)
    let pBFF :=
      let pBeta := KProof.ax (.d3BetaL .one .unit (ktmShift ktmFF) (ktmShift (_bnot ktmFF)))
      pBranch (_bxor ktmFF ktmFF) pBeta pNormFF
    let pBTT :=
      let pBeta := KProof.ax (.d3BetaL .one .unit (ktmShift ktmTT) (ktmShift (_bnot ktmTT)))
      pBranch (_bxor ktmFF ktmTT) pBeta pNormTT
    mkTwoCases b mB pBFF pBTT
  -- Case a = TT: _bxor TT b = _bnot b
  let pATT :=
    let mB := KFm.sub tyN1 tyN1 (.norm (_bxor ktmTT (.var 0))) (.norm ktmFF)
    let pBFF :=
      let p1 := KProof.ax (.d3BetaR .one .unit (ktmShift ktmFF) (ktmShift (_bnot ktmFF)))
      let p2 := KProof.ax (.d3BetaL .one .unit ktmTT ktmFF)
      pBranch (_bxor ktmTT ktmFF) (eqTrans tyTwo (_bxor ktmTT ktmFF) p1 p2) pNormTT
    let pBTT :=
      let p1 := KProof.ax (.d3BetaR .one .unit (ktmShift ktmTT) (ktmShift (_bnot ktmTT)))
      let p2 := KProof.ax (.d3BetaR .one .unit ktmTT ktmFF)
      pBranch (_bxor ktmTT ktmTT) (eqTrans tyTwo (_bxor ktmTT ktmTT) p1 p2) pNormFF
    mkTwoCases b mB pBFF pBTT
  mkTwoCases a goalFF pAFF pATT

-- Wait: fix pBranch above (it confused `lhs` and `res`): let's write it cleanly inline in Entry 3!
private def mkBxorNormLeClean (a b : KTm) : KProof :=
  let pFromEq (expr target : KTm) (pEq : KProof) (pTargetNorm : KProof) : KProof :=
    let pN1 := cong tyN1 (.norm (.var 0)) expr pEq
    let pN2 := eqTrans tyN1 (.norm expr) pN1 (eqTrans tyN1 (.norm target) pTargetNorm (eqSym tyN1 (.norm ktmFF) pNormFF))
    let pRefl := subRefl tyN1 (.norm ktmFF)
    KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm ktmFF))) (eqSym tyN1 (.norm expr) pN2) pRefl
  let pAFF :=
    let pBFF := pFromEq (_bxor ktmFF ktmFF) ktmFF (KProof.ax (.d3BetaL .one .unit (ktmShift ktmFF) (ktmShift (_bnot ktmFF)))) pNormFF
    let pBTT := pFromEq (_bxor ktmFF ktmTT) ktmTT (KProof.ax (.d3BetaL .one .unit (ktmShift ktmTT) (ktmShift (_bnot ktmTT)))) pNormTT
    mkTwoCases b (KFm.sub tyN1 tyN1 (.norm (_bxor ktmFF (.var 0))) (.norm ktmFF)) pBFF pBTT
  let pATT :=
    let pBFF :=
      let p1 := KProof.ax (.d3BetaR .one .unit (ktmShift ktmFF) (ktmShift (_bnot ktmFF)))
      let p2 := KProof.ax (.d3BetaL .one .unit ktmTT ktmFF)
      pFromEq (_bxor ktmTT ktmFF) ktmTT (eqTrans tyTwo (_bxor ktmTT ktmFF) p1 p2) pNormTT
    let pBTT :=
      let p1 := KProof.ax (.d3BetaR .one .unit (ktmShift ktmTT) (ktmShift (_bnot ktmTT)))
      let p2 := KProof.ax (.d3BetaR .one .unit ktmTT ktmFF)
      pFromEq (_bxor ktmTT ktmTT) ktmFF (eqTrans tyTwo (_bxor ktmTT ktmTT) p1 p2) pNormFF
    mkTwoCases b (KFm.sub tyN1 tyN1 (.norm (_bxor ktmTT (.var 0))) (.norm ktmFF)) pBFF pBTT
  mkTwoCases a (KFm.sub tyN1 tyN1 (.norm (_bxor (.var 0) (ktmShift b))) (.norm ktmFF)) pAFF pATT

-- Entry 3: [tyTwo, tyW2] |- word_parity (consW2 (.var 0) (.var 1)) = _bxor (.var 0) (word_parity (.var 1))
private def eWordParityCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let vCons := vConsW2 h t
  let iterBranch := KTm.iter fW2 tyTwo (.var 0) (ktmRen (upRen Nat.succ) stepWP) (ktmShift ktmFF)
  let mapped := KTm.map fW2 [tyW2] vCons [iterBranch]
  let cand := iterStepCand fW2 tyTwo vCons stepWP ktmFF
  let pMapSum := KProof.ax (.d5SumR .one ((tyShift tyTwo).prod (.var 0)) [tyW2] [iterBranch] (h.pair t))
  let pMapProd := KProof.ax (.d5Prod (tyShift tyTwo) (.var 0) [tyW2] [iterBranch] h t)
  let pLeft := mkMapTwoId h iterBranch
  let pRight := KProof.ax (.d5Var [tyW2] [iterBranch] 0 t)
  let pPairL := cong (tyTwo.prod tyTwo) ((.var 0).pair (.map (.var 0) [tyW2] t [iterBranch])) (.map tyTwo [tyW2] h [iterBranch]) pLeft
  let pPairR := cong (tyTwo.prod tyTwo) (h.pair (.var 0)) (.map (.var 0) [tyW2] t [iterBranch]) pRight
  let pPair := eqTrans (tyTwo.prod tyTwo) (.map ((tyShift tyTwo).prod (.var 0)) [tyW2] (h.pair t) [iterBranch]) pMapProd (eqTrans (tyTwo.prod tyTwo) ((.map tyTwo [tyW2] h [iterBranch]).pair (.map (.var 0) [tyW2] t [iterBranch])) pPairL pPairR)
  let pInr := cong (tyOne.sum (tyTwo.prod tyTwo)) (.inr .one (tyTwo.prod tyTwo) (.var 0)) (.map ((tyShift tyTwo).prod (.var 0)) [tyW2] (h.pair t) [iterBranch]) pPair
  let pMap := eqTrans (tyOne.sum (tyTwo.prod tyTwo)) mapped pMapSum pInr
  let pCandCase := cong tyTwo stepWP mapped pMap
  let pBeta := KProof.ax (.d3BetaR .one (h.pair (word_parity t)) ktmFF (_bxor (.fst (.var 0)) (.snd (.var 0))))
  let pFst := KProof.ax (.d2Fst h (word_parity t))
  let pSnd := KProof.ax (.d2Snd h (word_parity t))
  let pXorL := cong tyTwo (_bxor (.var 0) (ktmShift (.snd (h.pair (word_parity t))))) (.fst (h.pair (word_parity t))) pFst
  let pXorR := cong tyTwo (_bxor (ktmShift h) (.var 0)) (.snd (h.pair (word_parity t))) pSnd
  -- Wait: inside cong template for _bxor, `.var 0` is hole. Check `_bxor h (.var 0)`!
  -- `_bxor h (.var 0)` = `.case h (ktmShift (.var 0)) (ktmShift (_bnot (.var 0)))` where `h` is outer (in `tyTwo :: G`), so `h` must be `ktmShift h`!
  -- Let's double check `_bxor (.var 0) (ktmShift (...))`: `_bxor (.var 0) X` has `.case (.var 0) (ktmShift X) ...`, so `X` is already shifted by `ktmShift` inside `_bxor`! Thus `X` in `tyTwo :: G` needs `ktmShift` relative to `G`!
  let pXor := eqTrans tyTwo (_bxor (.fst (h.pair (word_parity t))) (.snd (h.pair (word_parity t)))) pXorL pXorR
  let pCand := eqTrans tyTwo cand pCandCase (eqTrans tyTwo (.case (.inr .one (tyTwo.prod tyTwo) (h.pair (word_parity t))) ktmFF (_bxor (.fst (.var 0)) (.snd (.var 0)))) pBeta pXor)
  let pNormBxor := mkBxorNormLeClean h (word_parity t)
  let pNormCand := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm ktmFF))) (eqSym tyTwo cand pCand) pNormBxor
  let pIter := (KProof.ax (.i1 fW2 tyTwo vCons stepWP ktmFF)).impE pNormCand
  { ctx := [tyTwo, tyW2]
    goal := .eq tyTwo (word_parity (consW2 h t)) (_bxor h (word_parity t))
    budget := some Footprint.muIPV
    proof := eqTrans tyTwo (word_parity (consW2 h t)) pIter pCand }

-- Entry 4: [tyN1, tyN1] |- (.var 0 <= .var 1) -> (ktmSucc (.var 0) <= ktmSucc (.var 1))
private def eN1SuccLeMono : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  let pBase :=
    let a := KTm.var 0
    let pS4 := (KProof.ax (.s4 fN1 a (.inl .one tyN1 .unit))).andE1.impE (KProof.hyp 0)
    let pL :=
      let pRefl := subRefl tyN1 (ktmSucc ktmZeroN1)
      KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmShift (ktmSucc ktmZeroN1))) (KProof.hyp 0) pRefl
    let pR :=
      let pS3 := (KProof.ax (.s3L tyN1 a .unit)).andE1.impE (KProof.hyp 0)
      let pUnit := (KProof.ax (.s1 a)).andE1.impE (KProof.hyp 0)
      let pBot := KProof.botE (.sub tyN1 tyN1 (ktmSucc a) (ktmSucc ktmZeroN1)) (KProof.hyp 0)
      let pUnitBot := KProof.botE (.sub tyN1 tyN1 (ktmSucc a) (ktmSucc ktmZeroN1)) pUnit
      KProof.orE pS3 pBot pUnitBot
    KProof.impI (.sub tyN1 tyN1 a ktmZeroN1) (KProof.orE pS4 pL pR)
  let pSucc :=
    let k := KTm.var 0
    let a := KTm.var 1
    let goalSucc := KFm.sub tyN1 tyN1 (ktmSucc a) (ktmSucc (ktmSucc k))
    let pS4 := (KProof.ax (.s4 fN1 a (.inr .one tyN1 k))).andE1.impE (KProof.hyp 0)
    let pL :=
      let pRefl := subRefl tyN1 (ktmSucc (ktmSucc k))
      KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmShift (ktmSucc (ktmSucc k)))) (KProof.hyp 0) pRefl
    let pR :=
      let pS3 := (KProof.ax (.s3R .one a k)).andE1.impE (KProof.hyp 0)
      let pBot := KProof.botE goalSucc (KProof.hyp 0)
      let pK :=
        let pIH := (KProof.hyp 3).impE (KProof.hyp 0)
        let pKRefl := subRefl tyN1 (ktmSucc k)
        let pInr := (KProof.ax (.s3R .one (ktmSucc k) (ktmSucc k))).andE2.impE (KProof.orI2 .bot pKRefl)
        let pStep := (KProof.ax (.s4 fN1 (ktmSucc k) (.inr .one tyN1 (ktmSucc k)))).andE2.impE (KProof.orI2 (.eq tyN1 (ktmSucc k) (ktmSucc (ktmSucc k))) pInr)
        (KProof.ax (.s5Trans (ktmSucc a) (ktmSucc k) (ktmSucc (ktmSucc k)))).impE (pIH.andI pStep)
      KProof.orE pS3 pBot pK
    KProof.impI (.sub tyN1 tyN1 a (ktmSucc k)) (KProof.orE pS4 pL pR)
  { ctx := [tyN1, tyN1]
    goal := .imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
    budget := some Footprint.muIPV
    proof := n1Ind (.var 1) phi pBase pSucc }

-- Entry 5: [tyTwo, tyW2] |- (.var 1).norm <= (consW2 (.var 0) (.var 1)).norm
private def eConsTailNormLe : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let pRefl := subRefl tyW2 t
  let pPair := (KProof.ax (.s2 t h t)).andE2.impE (KProof.orI2 ((KFm.eq prodTwoW2 t (h.pair t)).or (.sub tyW2 tyTwo t h)) pRefl)
  let pInr := (KProof.ax (.s3R .one t (h.pair t))).andE2.impE (KProof.orI2 (.sub tyW2 .one t (h.pair t)) pPair)
  let pIn := (KProof.ax (.s4 fW2 t (.inr .one prodTwoW2 (h.pair t)))).andE2.impE (KProof.orI2 (.eq tyW2 t (consW2 h t)) pInr)
  { ctx := [tyTwo, tyW2]
    goal := .sub tyN1 tyN1 (.norm t) (.norm (consW2 h t))
    budget := some Footprint.muIPV
    proof := (KProof.ax (.s5NormMono t (consW2 h t))).impE pIn }

-- Helper: prove r1 <= r2 -> ktmSucc^5 r1 <= ktmSucc^5 r2 using lemma 4
private def mkSucc5Mono (r1 r2 : KTm) (pLe : KProof) : KProof :=
  let p1 := (KProof.lemma 4 [r1, r2]).impE pLe
  let p2 := (KProof.lemma 4 [ktmSucc r1, ktmSucc r2]).impE p1
  let p3 := (KProof.lemma 4 [ktmSucc (ktmSucc r1), ktmSucc (ktmSucc r2)]).impE p2
  let p4 := (KProof.lemma 4 [ktmSucc (ktmSucc (ktmSucc r1)), ktmSucc (ktmSucc (ktmSucc r2))]).impE p3
  (KProof.lemma 4 [ktmSucc (ktmSucc (ktmSucc (ktmSucc r1))), ktmSucc (ktmSucc (ktmSucc (ktmSucc r2)))]).impE p4

-- Helper: prove (consW2 h t).norm = ktmSucc^5 (.norm t) for h : tyTwo, t : tyW2
private def mkConsNormSucc5 (h t : KTm) : KProof :=
  let pIn := KProof.ax (.n2In fW2 (vConsW2 h t))
  let pInr := cong tyN1 (ktmSucc (.var 0)) (.norm (vConsW2 h t)) (KProof.ax (.n2Inr .one (h.pair t)))
  let pPair := cong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm (h.pair t)) (KProof.ax (.n2Pair h t))
  let pAdd := cong tyN1 (ktmSucc (ktmSucc (ktmSucc (.var 0)))) ((.norm h).add (.norm t)) (KProof.lemma 1 [h, .norm t])
  eqTrans tyN1 (.norm (consW2 h t)) pIn (eqTrans tyN1 (ktmSucc (.norm (vConsW2 h t))) pInr (eqTrans tyN1 (ktmSucc (ktmSucc (.norm (h.pair t)))) pPair pAdd))

-- Entry 6: [tyTwo] |- mask_bits (.var 0) nilW2 = nilW2
private def eMaskBitsNil : KThmEntry :=
  let m := KTm.var 0
  let iterBranch := KTm.iter fW2 tyW2 (.var 0) (ktmRen (upRen Nat.succ) (stepMB m)) (ktmShift nilW2)
  let mapped := KTm.map fW2 [tyW2] vNilW2 [iterBranch]
  let cand := iterStepCand fW2 tyW2 vNilW2 (stepMB m) nilW2
  let pMap :=
    let pSum := KProof.ax (.d5SumL .one ((tyShift tyTwo).prod (.var 0)) [tyW2] [iterBranch] .unit)
    let pOne := KProof.ax (.d5One [tyW2] [iterBranch])
    let pInl := cong (tyOne.sum prodTwoW2) (.inl .one prodTwoW2 (.var 0)) (.map .one [tyW2] .unit [iterBranch]) pOne
    eqTrans (tyOne.sum prodTwoW2) mapped pSum pInl
  let pCandCase := cong tyW2 (stepMB m) mapped pMap
  let pBeta := KProof.ax (.d3BetaL prodTwoW2 .unit nilW2 (consW2 (_band (ktmShift (ktmShift m)) (.fst (.var 0))) (.snd (.var 0))))
  let pCand := eqTrans tyW2 cand pCandCase pBeta
  let pNormLe :=
    let pNormEq := cong tyN1 (.norm (.var 0)) cand pCand
    let pRefl := subRefl tyN1 (.norm nilW2)
    KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm nilW2))) (eqSym tyN1 (.norm cand) pNormEq) pRefl
  let pIter := (KProof.ax (.i1 fW2 tyW2 vNilW2 (stepMB m) nilW2)).impE pNormLe
  { ctx := [tyTwo]
    goal := .eq tyW2 (mask_bits m nilW2) nilW2
    budget := some Footprint.muIPV
    proof := eqTrans tyW2 (mask_bits m nilW2) pIter pCand }

-- Entry 7: [tyTwo, tyTwo, tyW2, tyW2] (m, h, t, r) |- (r.norm <= t.norm) -> (consW2 (_band m h) r).norm <= (consW2 h t).norm
private def eConsNormMono : KThmEntry :=
  let m := KTm.var 0
  let h := KTm.var 1
  let t := KTm.var 2
  let r := KTm.var 3
  let lhs := consW2 (_band m h) r
  let rhs := consW2 h t
  let pSucc5 := mkSucc5Mono (.norm r) (.norm t) (KProof.hyp 0)
  let pLHS := mkConsNormSucc5 (_band m h) r
  let pRHS := mkConsNormSucc5 h t
  let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (ktmSucc (ktmSucc (ktmSucc (ktmSucc (.norm t)))))))) (eqSym tyN1 (.norm lhs) pLHS) pSucc5
  let p2 := KProof.eqE (.sub tyN1 tyN1 (ktmShift (.norm lhs)) (.var 0)) (eqSym tyN1 (.norm rhs) pRHS) p1
  { ctx := [tyTwo, tyTwo, tyW2, tyW2]
    goal := .imp (.sub tyN1 tyN1 (.norm r) (.norm t)) (.sub tyN1 tyN1 (.norm lhs) (.norm rhs))
    budget := some Footprint.muIPV
    proof := KProof.impI (.sub tyN1 tyN1 (.norm r) (.norm t)) p2 }

-- Entry 8: [tyTwo, tyW2, tyTwo, tyW2] (m, b, h, t) |-
--   ((consW2 h t).norm <= b.norm) -> ((mask_bits_bounded m t b).norm <= t.norm) ->
--   (mask_bits_bounded m (consW2 h t) b = consW2 (_band m h) (mask_bits_bounded m t b))
private def eMaskBitsBoundedConsUnfold : KThmEntry :=
  let m := KTm.var 0
  let b := KTm.var 1
  let h := KTm.var 2
  let t := KTm.var 3
  let recT := mask_bits_bounded m t b
  let vCons := vConsW2 h t
  let iterBranch := KTm.iter fW2 tyW2 (.var 0) (ktmRen (upRen Nat.succ) (stepMB m)) (ktmShift b)
  let mapped := KTm.map fW2 [tyW2] vCons [iterBranch]
  let cand := iterStepCand fW2 tyW2 vCons (stepMB m) b
  let cand' := consW2 (_band m h) recT
  let pMapSum := KProof.ax (.d5SumR .one ((tyShift tyTwo).prod (.var 0)) [tyW2] [iterBranch] (h.pair t))
  let pMapProd := KProof.ax (.d5Prod (tyShift tyTwo) (.var 0) [tyW2] [iterBranch] h t)
  let pLeft := mkMapTwoId h iterBranch
  let pRight := KProof.ax (.d5Var [tyW2] [iterBranch] 0 t)
  let pPairL := cong prodTwoW2 ((.var 0).pair (.map (.var 0) [tyW2] t [iterBranch])) (.map tyTwo [tyW2] h [iterBranch]) pLeft
  let pPairR := cong prodTwoW2 (h.pair (.var 0)) (.map (.var 0) [tyW2] t [iterBranch]) pRight
  let pPair := eqTrans prodTwoW2 (.map ((tyShift tyTwo).prod (.var 0)) [tyW2] (h.pair t) [iterBranch]) pMapProd (eqTrans prodTwoW2 ((.map tyTwo [tyW2] h [iterBranch]).pair (.map (.var 0) [tyW2] t [iterBranch])) pPairL pPairR)
  let pInr := cong (tyOne.sum prodTwoW2) (.inr .one prodTwoW2 (.var 0)) (.map ((tyShift tyTwo).prod (.var 0)) [tyW2] (h.pair t) [iterBranch]) pPair
  let pMap := eqTrans (tyOne.sum prodTwoW2) mapped pMapSum pInr
  let pCandCase := cong tyW2 (stepMB m) mapped pMap
  let pBeta := KProof.ax (.d3BetaR .one (h.pair recT) nilW2 (consW2 (_band (ktmShift (ktmShift m)) (.fst (.var 0))) (.snd (.var 0))))
  let pFst := KProof.ax (.d2Fst h recT)
  let pSnd := KProof.ax (.d2Snd h recT)
  let pCongL := cong tyW2 (consW2 (_band (ktmShift m) (.var 0)) (ktmShift (.snd (h.pair recT)))) (.fst (h.pair recT)) pFst
  let pCongR := cong tyW2 (consW2 (_band (ktmShift m) (ktmShift h)) (.var 0)) (.snd (h.pair recT)) pSnd
  let pCand := eqTrans tyW2 cand pCandCase (eqTrans tyW2 (.case (.inr .one prodTwoW2 (h.pair recT)) nilW2 (consW2 (_band (ktmShift (ktmShift m)) (.fst (.var 0))) (.snd (.var 0)))) pBeta (eqTrans tyW2 (consW2 (_band m (.fst (h.pair recT))) (.snd (h.pair recT))) pCongL pCongR))
  -- Hyp 1 is (consW2 h t).norm <= b.norm, Hyp 0 is recT.norm <= t.norm
  let pCand'LeCons := (KProof.lemma 7 [m, h, t, recT]).impE (KProof.hyp 0)
  let pCand'LeB := (KProof.ax (.s5Trans (.norm cand') (.norm (consW2 h t)) (.norm b))).impE (pCand'LeCons.andI (KProof.hyp 1))
  let pCandLeB := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm b))) (eqSym tyW2 cand pCand) pCand'LeB
  let pIter := (KProof.ax (.i1 fW2 tyW2 vCons (stepMB m) b)).impE pCandLeB
  let pRes := eqTrans tyW2 (mask_bits_bounded m (consW2 h t) b) pIter pCand
  { ctx := [tyTwo, tyW2, tyTwo, tyW2]
    goal := .imp (.sub tyN1 tyN1 (.norm (consW2 h t)) (.norm b))
              (.imp (.sub tyN1 tyN1 (.norm recT) (.norm t))
                (.eq tyW2 (mask_bits_bounded m (consW2 h t) b) cand'))
    budget := some Footprint.muIPV
    proof := KProof.impI (.sub tyN1 tyN1 (.norm (consW2 h t)) (.norm b)) (KProof.impI (.sub tyN1 tyN1 (.norm recT) (.norm t)) pRes) }

-- Entry 9: [tyTwo, tyW2, tyW2] (m, b, x) |- (x.norm <= b.norm) -> ((mask_bits_bounded m x b).norm <= x.norm)
private def eMaskBitsBoundNormLe : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 2)))
               (.sub tyN1 tyN1 (.norm (mask_bits_bounded (.var 1) (.var 0) (.var 2))) (.norm (.var 0)))
  let pNil :=
    let m := KTm.var 0
    let b := KTm.var 1
    let iterBranch := KTm.iter fW2 tyW2 (.var 0) (ktmRen (upRen Nat.succ) (stepMB m)) (ktmShift b)
    let mapped := KTm.map fW2 [tyW2] vNilW2 [iterBranch]
    let cand := iterStepCand fW2 tyW2 vNilW2 (stepMB m) b
    let pMap :=
      let pSum := KProof.ax (.d5SumL .one ((tyShift tyTwo).prod (.var 0)) [tyW2] [iterBranch] .unit)
      let pOne := KProof.ax (.d5One [tyW2] [iterBranch])
      let pInl := cong (tyOne.sum prodTwoW2) (.inl .one prodTwoW2 (.var 0)) (.map .one [tyW2] .unit [iterBranch]) pOne
      eqTrans (tyOne.sum prodTwoW2) mapped pSum pInl
    let pCandCase := cong tyW2 (stepMB m) mapped pMap
    let pBeta := KProof.ax (.d3BetaL prodTwoW2 .unit nilW2 (consW2 (_band (ktmShift (ktmShift m)) (.fst (.var 0))) (.snd (.var 0))))
    let pCand := eqTrans tyW2 cand pCandCase pBeta
    let pCandLeB := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm b))) (eqSym tyW2 cand pCand) (KProof.hyp 0)
    let pIter := (KProof.ax (.i1 fW2 tyW2 vNilW2 (stepMB m) b)).impE pCandLeB
    let pEqNil := eqTrans tyW2 (mask_bits_bounded m nilW2 b) pIter pCand
    let pRefl := subRefl tyN1 (.norm nilW2)
    KProof.impI (.sub tyN1 tyN1 (.norm nilW2) (.norm b)) (KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm nilW2))) (eqSym tyW2 (mask_bits_bounded m nilW2 b) pEqNil) pRefl)
  let pCons :=
    -- ctx: t = 0, h = 1, m = 2, b = 3, outer_x = 4; hyp 0 = IH(t)
    let t := KTm.var 0
    let h := KTm.var 1
    let m := KTm.var 2
    let b := KTm.var 3
    let w := consW2 h t
    let pTLeW := KProof.lemma 5 [h, t]
    let pTLeB := (KProof.ax (.s5Trans (.norm t) (.norm w) (.norm b))).impE (pTLeW.andI (KProof.hyp 0))
    let pRecLeT := (KProof.hyp 1).impE pTLeB
    let pUnfold := ((KProof.lemma 8 [m, b, h, t]).impE (KProof.hyp 0)).impE pRecLeT
    let pConsLe := (KProof.lemma 7 [m, h, t, mask_bits_bounded m t b]).impE pRecLeT
    let pGoal := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm w))) (eqSym tyW2 (mask_bits_bounded m w b) pUnfold) pConsLe
    KProof.impI (.sub tyN1 tyN1 (.norm w) (.norm b)) pGoal
  { ctx := [tyTwo, tyW2, tyW2]
    goal := .imp (.sub tyN1 tyN1 (.norm (.var 2)) (.norm (.var 1)))
              (.sub tyN1 tyN1 (.norm (mask_bits_bounded (.var 0) (.var 2) (.var 1))) (.norm (.var 2)))
    budget := some Footprint.muIPV
    proof := listInd tyTwo (.var 2) phi pNil pCons }

-- Helper: prove mask_bits_bounded m nilW2 b = nilW2 from nilW2.norm <= b.norm (hypIdx)
private def mkMaskNilBounded (m b : KTm) (pNilLeB : KProof) : KProof :=
  let iterBranch := KTm.iter fW2 tyW2 (.var 0) (ktmRen (upRen Nat.succ) (stepMB m)) (ktmShift b)
  let mapped := KTm.map fW2 [tyW2] vNilW2 [iterBranch]
  let cand := iterStepCand fW2 tyW2 vNilW2 (stepMB m) b
  let pMap :=
    let pSum := KProof.ax (.d5SumL .one ((tyShift tyTwo).prod (.var 0)) [tyW2] [iterBranch] .unit)
    let pOne := KProof.ax (.d5One [tyW2] [iterBranch])
    let pInl := cong (tyOne.sum prodTwoW2) (.inl .one prodTwoW2 (.var 0)) (.map .one [tyW2] .unit [iterBranch]) pOne
    eqTrans (tyOne.sum prodTwoW2) mapped pSum pInl
  let pCandCase := cong tyW2 (stepMB m) mapped pMap
  let pBeta := KProof.ax (.d3BetaL prodTwoW2 .unit nilW2 (consW2 (_band (ktmShift (ktmShift m)) (.fst (.var 0))) (.snd (.var 0))))
  let pCand := eqTrans tyW2 cand pCandCase pBeta
  let pCandLeB := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm b))) (eqSym tyW2 cand pCand) pNilLeB
  let pIter := (KProof.ax (.i1 fW2 tyW2 vNilW2 (stepMB m) b)).impE pCandLeB
  eqTrans tyW2 (mask_bits_bounded m nilW2 b) pIter pCand

-- Entry 10: [tyTwo, tyW2, tyW2, tyW2] (m, b1, b2, x) |-
--   (x.norm <= b1.norm) -> (x.norm <= b2.norm) -> (mask_bits_bounded m x b1 = mask_bits_bounded m x b2)
private def eMaskBitsBoundIrrel : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 2)))
               (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 3)))
                 (.eq tyW2 (mask_bits_bounded (.var 1) (.var 0) (.var 2)) (mask_bits_bounded (.var 1) (.var 0) (.var 3))))
  let pNil :=
    let m := KTm.var 0
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    -- hyp 1 : nil.norm <= b1.norm, hyp 0 : nil.norm <= b2.norm
    let p1 := mkMaskNilBounded m b1 (KProof.hyp 1)
    let p2 := mkMaskNilBounded m b2 (KProof.hyp 0)
    let pGoal := eqTrans tyW2 (mask_bits_bounded m nilW2 b1) p1 (eqSym tyW2 (mask_bits_bounded m nilW2 b2) p2)
    KProof.impI (.sub tyN1 tyN1 (.norm nilW2) (.norm b1)) (KProof.impI (.sub tyN1 tyN1 (.norm nilW2) (.norm b2)) pGoal)
  let pCons :=
    -- ctx: t = 0, h = 1, m = 2, b1 = 3, b2 = 4, outer_x = 5
    -- hyp 2 = IH(t), hyp 1 : w.norm <= b1.norm, hyp 0 : w.norm <= b2.norm
    let t := KTm.var 0
    let h := KTm.var 1
    let m := KTm.var 2
    let b1 := KTm.var 3
    let b2 := KTm.var 4
    let w := consW2 h t
    let pTLeW := KProof.lemma 5 [h, t]
    let pTLeB1 := (KProof.ax (.s5Trans (.norm t) (.norm w) (.norm b1))).impE (pTLeW.andI (KProof.hyp 1))
    let pTLeB2 := (KProof.ax (.s5Trans (.norm t) (.norm w) (.norm b2))).impE (pTLeW.andI (KProof.hyp 0))
    let pRec1 := (KProof.lemma 9 [m, b1, t]).impE pTLeB1
    let pRec2 := (KProof.lemma 9 [m, b2, t]).impE pTLeB2
    let pUnf1 := ((KProof.lemma 8 [m, b1, h, t]).impE (KProof.hyp 1)).impE pRec1
    let pUnf2 := ((KProof.lemma 8 [m, b2, h, t]).impE (KProof.hyp 0)).impE pRec2
    let pIH := ((KProof.hyp 2).impE pTLeB1).impE pTLeB2
    let pCongCons := cong tyW2 (consW2 (_band (ktmShift m) (ktmShift h)) (.var 0)) (mask_bits_bounded m t b1) pIH
    let pGoal := eqTrans tyW2 (mask_bits_bounded m w b1) pUnf1 (eqTrans tyW2 (consW2 (_band m h) (mask_bits_bounded m t b1)) pCongCons (eqSym tyW2 (mask_bits_bounded m w b2) pUnf2))
    KProof.impI (.sub tyN1 tyN1 (.norm w) (.norm b1)) (KProof.impI (.sub tyN1 tyN1 (.norm w) (.norm b2)) pGoal)
  { ctx := [tyTwo, tyW2, tyW2, tyW2]
    goal := .imp (.sub tyN1 tyN1 (.norm (.var 3)) (.norm (.var 1)))
              (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.norm (.var 2)))
                (.eq tyW2 (mask_bits_bounded (.var 0) (.var 3) (.var 1)) (mask_bits_bounded (.var 0) (.var 3) (.var 2))))
    budget := some Footprint.muIPV
    proof := listInd tyTwo (.var 3) phi pNil pCons }

-- Entry 11: [tyTwo, tyTwo, tyW2] |- mask_bits (.var 0) (consW2 (.var 1) (.var 2)) = consW2 (_band (.var 0) (.var 1)) (mask_bits (.var 0) (.var 2))
private def eMaskBitsCons : KThmEntry :=
  let m := KTm.var 0
  let h := KTm.var 1
  let t := KTm.var 2
  let w := consW2 h t
  let pTLeW := KProof.lemma 5 [h, t]
  let pWRefl := subRefl tyN1 (.norm w)
  let pTRefl := subRefl tyN1 (.norm t)
  let pRecLeT := (KProof.lemma 9 [m, w, t]).impE pTLeW
  let pUnf := ((KProof.lemma 8 [m, w, h, t]).impE pWRefl).impE pRecLeT
  let pIrrel := ((KProof.lemma 10 [m, w, t, t]).impE pTLeW).impE pTRefl
  let pCong := cong tyW2 (consW2 (_band (ktmShift m) (ktmShift h)) (.var 0)) (mask_bits_bounded m t w) pIrrel
  { ctx := [tyTwo, tyTwo, tyW2]
    goal := .eq tyW2 (mask_bits m w) (consW2 (_band m h) (mask_bits m t))
    budget := some Footprint.muIPV
    proof := eqTrans tyW2 (mask_bits m w) pUnf pCong }

-- Helper: prove _bxor (_band m h) (_band m p) = _band m (_bxor h p) in any G where m, h, p : tyTwo
private def mkBandBxorDistrib (m h p : KTm) : KProof :=
  let motive := KFm.eq tyTwo (_bxor (_band (.var 0) (ktmShift h)) (_band (.var 0) (ktmShift p))) (_band (.var 0) (_bxor (ktmShift h) (ktmShift p)))
  let pFF :=
    let pL1 := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift h))
    let pL2 := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift p))
    let pXorL := cong tyTwo (_bxor (.var 0) (ktmShift (_band ktmFF p))) (_band ktmFF h) pL1
    let pXorR := cong tyTwo (_bxor ktmFF (.var 0)) (_band ktmFF p) pL2
    let pXorFF := KProof.ax (.d3BetaL .one .unit (ktmShift ktmFF) (ktmShift (_bnot ktmFF)))
    let pLHS := eqTrans tyTwo (_bxor (_band ktmFF h) (_band ktmFF p)) pXorL (eqTrans tyTwo (_bxor ktmFF (_band ktmFF p)) pXorR pXorFF)
    let pRHS := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift (_bxor h p)))
    eqTrans tyTwo (_bxor (_band ktmFF h) (_band ktmFF p)) pLHS (eqSym tyTwo (_band ktmFF (_bxor h p)) pRHS)
  let pTT :=
    let pL1 := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift h))
    let pL2 := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift p))
    let pXorL := cong tyTwo (_bxor (.var 0) (ktmShift (_band ktmTT p))) (_band ktmTT h) pL1
    let pXorR := cong tyTwo (_bxor (ktmShift h) (.var 0)) (_band ktmTT p) pL2
    let pLHS := eqTrans tyTwo (_bxor (_band ktmTT h) (_band ktmTT p)) pXorL pXorR
    let pRHS := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift (_bxor h p)))
    eqTrans tyTwo (_bxor (_band ktmTT h) (_band ktmTT p)) pLHS (eqSym tyTwo (_band ktmTT (_bxor h p)) pRHS)
  mkTwoCases m motive pFF pTT

-- Entry 12: [tyTwo, tyW2] |- word_parity (mask_bits (.var 0) (.var 1)) = _band (.var 0) (word_parity (.var 1))
private def eWordParityMask : KThmEntry :=
  let phi := KFm.eq tyTwo (word_parity (mask_bits (.var 1) (.var 0))) (_band (.var 1) (word_parity (.var 0)))
  let pNil :=
    let m := KTm.var 0
    let pMBNil := KProof.lemma 6 [m]
    let pCong1 := cong tyTwo (word_parity (.var 0)) (mask_bits m nilW2) pMBNil
    let pWPNil := KProof.lemma 2 []
    let pLHS := eqTrans tyTwo (word_parity (mask_bits m nilW2)) pCong1 pWPNil
    let pBandNil :=
      let pFF := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift (word_parity nilW2)))
      let pTT := eqTrans tyTwo (_band ktmTT (word_parity nilW2)) (KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift (word_parity nilW2)))) pWPNil
      mkTwoCases m (KFm.eq tyTwo (_band (.var 0) (ktmShift (word_parity nilW2))) ktmFF) pFF pTT
    eqTrans tyTwo (word_parity (mask_bits m nilW2)) pLHS (eqSym tyTwo (_band m (word_parity nilW2)) pBandNil)
  let pCons :=
    -- ctx: t = 0, h = 1, m = 2, outer_w = 3; hyp 0 = IH(t)
    let t := KTm.var 0
    let h := KTm.var 1
    let m := KTm.var 2
    let w := consW2 h t
    let pMBCons := KProof.lemma 11 [m, h, t]
    let p1 := cong tyTwo (word_parity (.var 0)) (mask_bits m w) pMBCons
    let p2 := KProof.lemma 3 [_band m h, mask_bits m t]
    let p3 := cong tyTwo (_bxor (ktmShift (_band m h)) (.var 0)) (word_parity (mask_bits m t)) (KProof.hyp 0)
    let p4 := mkBandBxorDistrib m h (word_parity t)
    let p5 := KProof.lemma 3 [h, t]
    let p6 := cong tyTwo (_band (ktmShift m) (.var 0)) (word_parity w) p5
    let pLHS := eqTrans tyTwo (word_parity (mask_bits m w)) p1 (eqTrans tyTwo (word_parity (consW2 (_band m h) (mask_bits m t))) p2 (eqTrans tyTwo (_bxor (_band m h) (word_parity (mask_bits m t))) p3 p4))
    eqTrans tyTwo (word_parity (mask_bits m w)) pLHS (eqSym tyTwo (_band m (word_parity w)) p6)
  { ctx := [tyTwo, tyW2]
    goal := .eq tyTwo (word_parity (mask_bits (.var 0) (.var 1))) (_band (.var 0) (word_parity (.var 1)))
    budget := some Footprint.muIPV
    proof := listInd tyTwo (.var 1) phi pNil pCons }

private def allEntries : List KThmEntry :=
  [ eNormTwoEq,                 -- 0
    eNormTwoAddEq,              -- 1
    eWordParityNil,             -- 2
    eWordParityCons,            -- 3
    eN1SuccLeMono,              -- 4
    eConsTailNormLe,            -- 5
    eMaskBitsNil,               -- 6
    eConsNormMono,              -- 7
    eMaskBitsBoundedConsUnfold, -- 8
    eMaskBitsBoundNormLe,       -- 9
    eMaskBitsBoundIrrel,        -- 10
    eMaskBitsCons,              -- 11
    eWordParityMask ]           -- 12

private theorem allEntries_valid : ModuleValid allEntries :=
  checkModule_sound allEntries rfl

def word_parity_nil : NDPrv Footprint.muIPV [] [] (.eq tyTwo (word_parity (ktmNil tyTwo)) ktmFF) :=
  allEntries_valid.right.right.left.right.right

def word_parity_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (word_parity (ktmCons tyTwo (.var 0) (.var 1))) (_bxor (.var 0) (word_parity (.var 1)))) :=
  allEntries_valid.right.right.right.left.right.right

def mask_bits_nil : NDPrv Footprint.muIPV [tyTwo] [] (.eq tyW2 (mask_bits (.var 0) (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  allEntries_valid.right.right.right.right.right.right.left.right.right

def mask_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyW2] [] (.eq tyW2 (mask_bits (.var 0) (ktmCons tyTwo (.var 1) (.var 2))) (ktmCons tyTwo (_band (.var 0) (.var 1)) (mask_bits (.var 0) (.var 2)))) :=
  allEntries_valid.right.right.right.right.right.right.right.right.right.right.right.left.right.right

def word_parity_mask : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (word_parity (mask_bits (.var 0) (.var 1))) (_band (.var 0) (word_parity (.var 1)))) :=
  allEntries_valid.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right
