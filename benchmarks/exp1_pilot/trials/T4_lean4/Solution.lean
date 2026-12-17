import MuPVLean
open MuPVLean

def ones_count_step : KTm :=
  .case (.var 0)
    ktmZeroN1
    (.case (.fst (.var 0))
      (.snd (.var 1))
      (ktmSucc (.snd (.var 1))))

def ones_count (w : KTm) : KTm :=
  .iter fW2 tyN1 w ones_count_step w

private def iterOnes (w b : KTm) : KTm :=
  .iter fW2 tyN1 w ones_count_step b

private def onesCand (v b : KTm) : KTm :=
  iterStepCand fW2 tyN1 v ones_count_step b

private def onesCandNil (b : KTm) : KTm :=
  onesCand (.inl .one (.prod tyTwo tyW2) .unit) b

private def onesCandCons (bit t b : KTm) : KTm :=
  onesCand (.inr .one (.prod tyTwo tyW2) (.pair bit t)) b

private def ktmSuccN : Nat → KTm → KTm
  | 0, t     => t
  | k + 1, t => ktmSucc (ktmSuccN k t)

private def eqChain (sig : Ty) (start : KTm) : List (KTm × KProof) → KProof
  | [] => .eqI start
  | [(_, p)] => p
  | (mid, p) :: rest => mkEqTrans sig start p (eqChain sig mid rest)

private def mkLeTrans (x y z : KTm) (p1 p2 : KProof) : KProof :=
  .impE (.ax (.s5Trans x y z)) (.andI p1 p2)

private def mkSubRewriteL (rhs : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift rhs)) pEq pSub

private def mkSubRewriteR (lhs : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (ktmShift lhs) (.var 0)) pEq pSub

private def lidLeSucc : Nat := 0
private def lidAddSuccR : Nat := 1
private def lidSuccLeMonoSwapped : Nat := 2
private def lidSuccLeMono : Nat := 3
private def lidNormZero : Nat := 4
private def lidNormSucc : Nat := 5
private def lidNormTwo : Nat := 6
private def lidNormNil : Nat := 7
private def lidNormCons : Nat := 8
private def lidSubCons : Nat := 9
private def lidNormTripleZero : Nat := 10
private def lidNormTripleSucc : Nat := 11
private def lidIterBoundInv : Nat := 12
private def lidOnesCountNil : Nat := 13
private def lidOnesCountConsFF : Nat := 14
private def lidOnesCountConsTT : Nat := 15

private def mkLeAddSucc : Nat → KTm → KProof
  | 0, x => (mkSubReflOfTy tyN1 x).getD .topI
  | 1, x => .lemma lidLeSucc [x]
  | k + 1, x =>
      mkLeTrans x (ktmSuccN k x) (ktmSucc (ktmSuccN k x))
        (mkLeAddSucc k x) (.lemma lidLeSucc [ktmSuccN k x])

private def mkSuccNLeMono : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, pLe => pLe
  | k + 1, x, y, pLe =>
      .impE (.lemma lidSuccLeMono [ktmSuccN k x, ktmSuccN k y]) (mkSuccNLeMono k x y pLe)

private def mkAddSuccLeftN : Nat → KTm → KTm → KProof
  | 0, a, b => .eqI (.add a b)
  | k + 1, a, b =>
      let p1 := KProof.ax (.n1AddSucc (ktmSuccN k a) b)
      let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmSuccN k a) b) (mkAddSuccLeftN k a b)
      mkEqTrans tyN1 (.add (ktmSucc (ktmSuccN k a)) b) p1 p2

private def mkAddSuccRightN : Nat → KTm → KTm → KProof
  | 0, a, b => .eqI (.add a b)
  | k + 1, a, b =>
      let p1 := KProof.lemma lidAddSuccR [a, ktmSuccN k b]
      let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add a (ktmSuccN k b)) (mkAddSuccRightN k a b)
      mkEqTrans tyN1 (.add a (ktmSucc (ktmSuccN k b))) p1 p2

private def mkAddNat (k : Nat) (b : KTm) : KProof :=
  let p1 := mkAddSuccLeftN k ktmZeroN1 b
  let p2 := mkCong tyN1 (ktmSuccN k (.var 0)) (.add ktmZeroN1 b) (.ax (.n1AddZero b))
  mkEqTrans tyN1 (.add (ktmNat k) b) p1 p2

private def mkCandNil (b : KTm) : KProof :=
  let iterBr := KTm.iter fW2 tyN1 (.var 0) ones_count_step (ktmShift b)
  let prodTy := Ty.prod tyTwo tyN1
  let unfW2 := Ty.sum .one prodTy
  let mapped := KTm.map fW2 [tyW2] (.inl .one (.prod tyTwo tyW2) .unit) [iterBr]
  let oneMap := KTm.map .one [tyW2] .unit [iterBr]
  let p1 := KProof.ax (.d5SumL .one (.prod tyTwo (.var 0)) [tyW2] [iterBr] .unit)
  let p2 := mkCong unfW2 (.inl .one prodTy (.var 0)) oneMap (.ax (.d5One [tyW2] [iterBr]))
  let pMapped := mkEqTrans unfW2 mapped p1 p2
  let stepCase := KTm.case (.fst (.var 0)) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let pCand1 := mkCong tyN1 (.case (.var 0) ktmZeroN1 stepCase) mapped pMapped
  let pBeta := KProof.ax (.d3BetaL prodTy .unit ktmZeroN1 stepCase)
  mkEqTrans tyN1 (onesCandNil b) pCand1 pBeta

private def mkCandConsFF (t b : KTm) : KProof :=
  let iterBr := KTm.iter fW2 tyN1 (.var 0) ones_count_step (ktmShift b)
  let prodTy := Ty.prod tyTwo tyN1
  let unfW2 := Ty.sum .one prodTy
  let v := KTm.inr .one (.prod tyTwo tyW2) (.pair ktmFF t)
  let mapped := KTm.map fW2 [tyW2] v [iterBr]
  let pairMap := KTm.map (.prod tyTwo (.var 0)) [tyW2] (.pair ktmFF t) [iterBr]
  let ffMap := KTm.map tyTwo [tyW2] ktmFF [iterBr]
  let tMap := KTm.map (.var 0) [tyW2] t [iterBr]
  let recRes := iterOnes t b
  let p1 := KProof.ax (.d5SumR .one (.prod tyTwo (.var 0)) [tyW2] [iterBr] (.pair ktmFF t))
  let p2 := KProof.ax (.d5Prod tyTwo (.var 0) [tyW2] [iterBr] ktmFF t)
  let pa := KProof.ax (.d5SumL .one .one [tyW2] [iterBr] .unit)
  let pb := mkCong tyTwo (.inl .one .one (.var 0)) (.map .one [tyW2] .unit [iterBr]) (.ax (.d5One [tyW2] [iterBr]))
  let pFFMap := mkEqTrans tyTwo ffMap pa pb
  let pTMap := KProof.ax (.d5Var [tyW2] [iterBr] 0 t)
  let pPair1 := mkCong prodTy (.pair (.var 0) (ktmShift tMap)) ffMap pFFMap
  let pPair2 := mkCong prodTy (.pair ktmFF (.var 0)) tMap pTMap
  let pPairAll := eqChain prodTy pairMap [(.pair ffMap tMap, p2), (.pair ktmFF tMap, pPair1), (.pair ktmFF recRes, pPair2)]
  let pMapped := mkEqTrans unfW2 mapped p1 (mkCong unfW2 (.inr .one prodTy (.var 0)) pairMap pPairAll)
  let stepCase := KTm.case (.fst (.var 0)) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let pCand1 := mkCong tyN1 (.case (.var 0) ktmZeroN1 stepCase) mapped pMapped
  let pKT := KTm.pair ktmFF recRes
  let pBeta1 := KProof.ax (.d3BetaR .one pKT ktmZeroN1 stepCase)
  let pFst := KProof.ax (.d2Fst ktmFF recRes)
  let innerTmpl := KTm.case (.var 0) (.snd (ktmShift (ktmShift pKT))) (ktmSucc (.snd (ktmShift (ktmShift pKT))))
  let pCaseFst := mkCong tyN1 innerTmpl (.fst pKT) pFst
  let pBeta2 := KProof.ax (.d3BetaL .one .unit (.snd (ktmShift pKT)) (ktmSucc (.snd (ktmShift pKT))))
  let pSnd := KProof.ax (.d2Snd ktmFF recRes)
  eqChain tyN1 (onesCandCons ktmFF t b)
    [ (.case (.inr .one prodTy pKT) ktmZeroN1 stepCase, pCand1)
    , (.case (.fst pKT) (.snd (ktmShift pKT)) (ktmSucc (.snd (ktmShift pKT))), pBeta1)
    , (.case ktmFF (.snd (ktmShift pKT)) (ktmSucc (.snd (ktmShift pKT))), pCaseFst)
    , (.snd pKT, pBeta2)
    , (recRes, pSnd) ]

private def mkCandConsTT (t b : KTm) : KProof :=
  let iterBr := KTm.iter fW2 tyN1 (.var 0) ones_count_step (ktmShift b)
  let prodTy := Ty.prod tyTwo tyN1
  let unfW2 := Ty.sum .one prodTy
  let v := KTm.inr .one (.prod tyTwo tyW2) (.pair ktmTT t)
  let mapped := KTm.map fW2 [tyW2] v [iterBr]
  let pairMap := KTm.map (.prod tyTwo (.var 0)) [tyW2] (.pair ktmTT t) [iterBr]
  let ttMap := KTm.map tyTwo [tyW2] ktmTT [iterBr]
  let tMap := KTm.map (.var 0) [tyW2] t [iterBr]
  let recRes := iterOnes t b
  let p1 := KProof.ax (.d5SumR .one (.prod tyTwo (.var 0)) [tyW2] [iterBr] (.pair ktmTT t))
  let p2 := KProof.ax (.d5Prod tyTwo (.var 0) [tyW2] [iterBr] ktmTT t)
  let pa := KProof.ax (.d5SumR .one .one [tyW2] [iterBr] .unit)
  let pb := mkCong tyTwo (.inr .one .one (.var 0)) (.map .one [tyW2] .unit [iterBr]) (.ax (.d5One [tyW2] [iterBr]))
  let pTTMap := mkEqTrans tyTwo ttMap pa pb
  let pTMap := KProof.ax (.d5Var [tyW2] [iterBr] 0 t)
  let pPair1 := mkCong prodTy (.pair (.var 0) (ktmShift tMap)) ttMap pTTMap
  let pPair2 := mkCong prodTy (.pair ktmTT (.var 0)) tMap pTMap
  let pPairAll := eqChain prodTy pairMap [(.pair ttMap tMap, p2), (.pair ktmTT tMap, pPair1), (.pair ktmTT recRes, pPair2)]
  let pMapped := mkEqTrans unfW2 mapped p1 (mkCong unfW2 (.inr .one prodTy (.var 0)) pairMap pPairAll)
  let stepCase := KTm.case (.fst (.var 0)) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let pCand1 := mkCong tyN1 (.case (.var 0) ktmZeroN1 stepCase) mapped pMapped
  let pKT := KTm.pair ktmTT recRes
  let pBeta1 := KProof.ax (.d3BetaR .one pKT ktmZeroN1 stepCase)
  let pFst := KProof.ax (.d2Fst ktmTT recRes)
  let innerTmpl := KTm.case (.var 0) (.snd (ktmShift (ktmShift pKT))) (ktmSucc (.snd (ktmShift (ktmShift pKT))))
  let pCaseFst := mkCong tyN1 innerTmpl (.fst pKT) pFst
  let pBeta2 := KProof.ax (.d3BetaR .one .unit (.snd (ktmShift pKT)) (ktmSucc (.snd (ktmShift pKT))))
  let pSnd := mkCong tyN1 (ktmSucc (.var 0)) (.snd pKT) (.ax (.d2Snd ktmTT recRes))
  eqChain tyN1 (onesCandCons ktmTT t b)
    [ (.case (.inr .one prodTy pKT) ktmZeroN1 stepCase, pCand1)
    , (.case (.fst pKT) (.snd (ktmShift pKT)) (ktmSucc (.snd (ktmShift pKT))), pBeta1)
    , (.case ktmTT (.snd (ktmShift pKT)) (ktmSucc (.snd (ktmShift pKT))), pCaseFst)
    , (ktmSucc (.snd pKT), pBeta2)
    , (ktmSucc recRes, pSnd) ]

private def mkN1IndISi2 (i : Nat) (u : KTm) (phi : KFm) (pBase pStepBody : KProof) : Option KProof := do
  let indAx := KAxiom.isi2Ind i tyN1 u phi
  let unfN1 := unfoldMu fN1
  let outX := KTm.out (.var 0)
  let eqMotiveSum := KFm.imp (.eq unfN1 (ktmShift outX) (.var 0)) (kfmShift phi)
  let phiMotiveG2 := kfmLiftN phi 2

  let eqGuardL := KFm.eq unfN1 (.out (.var 1)) (.inl .one tyN1 (.var 0))
  let pBaseG2 := kproofRen (· + 2) (· + 3) pBase
  let zeroEqInl := mkEqSym tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0)))
    (mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) (.var 0) (.ax (.d1One (.var 0))))
  let inlEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) (.inl .one tyN1 (.var 0))
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0))
  let inlEqX := mkEqTrans tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) inlEqOut (.ax (.d4Eta (.var 1)))
  let zeroEqX := mkEqTrans tyN1 ktmZeroN1 zeroEqInl inlEqX
  let leftBody := KProof.eqE phiMotiveG2 zeroEqX pBaseG2
  let leftBranch := KProof.impI eqGuardL leftBody

  let eqGuardR := KFm.eq unfN1 (.out (.var 1)) (.inr .one tyN1 (.var 0))
  let yG2 := KTm.var 0
  let inrY := KTm.inr .one tyN1 yG2
  let s3rAx := KProof.ax (.s3R .one yG2 yG2)
  let ySubRefl ← mkSubReflOfTy tyN1 yG2
  let ySubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot ySubRefl)
  let ySubOut := KProof.eqE (.sub tyN1 unfN1 (ktmShift yG2) (.var 0))
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0)) ySubInr
  let ihInstY := KProof.impE (.forallE (.hyp 1) yG2) ySubOut
  let phiYG2r := kfmRen (fun j => if j == 0 then 0 else j + 1) phi
  let pStepG2r := kproofRen (fun j => if j == 0 then 0 else j + 1) (fun h => if h == 0 then 0 else h + 3) pStepBody
  let phiSuccY := KProof.impE (.impI phiYG2r pStepG2r) ihInstY
  let inrEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) inrY
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0))
  let succEqX := mkEqTrans tyN1 (ktmSucc yG2) inrEqOut (.ax (.d4Eta (.var 1)))
  let rightBody := KProof.eqE phiMotiveG2 succEqX phiSuccY
  let rightBranch := KProof.impI eqGuardR rightBody

  let casesPrf := mkSumCases .one tyN1 outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := KProof.impE casesPrf (.eqI outX)
  let ihFm := indHypAnte .intuitionistic tyN1 phi
  let bndFm := KFm.sub tyN1 tyN1 (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI tyN1 (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax indAx) stepPrf
  let subReflU ← mkSubReflOfTy tyN1 u
  some (.impE (.forallE allSubPhi u) subReflU)

-- Entry 0: x <= succ(x)
private def eLeSucc : KThmEntry :=
  let x := KTm.var 0
  let s3r := KProof.ax (.s3R .one x x)
  let xRefl := (mkSubReflOfTy tyN1 x).getD .topI
  let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot xRefl)
  let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
  let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
  { ctx := [tyN1], goal := .sub tyN1 tyN1 x (ktmSucc x), budget := some Footprint.muIPV, proof := prf }

-- Entry 1: m + succ(n) = succ(m + n)
private def eAddSuccR : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nShifted := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc nShifted)) (ktmSucc (.add (.var 0) nShifted))
  let pBase : KProof :=
    let p1 := KProof.ax (.n1AddZero (ktmSucc (.var 1)))
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.var 1)
      (mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (.ax (.n1AddZero (.var 1))))
    mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc (.var 1))) p1 p2
  let k := KTm.var 0
  let nInStep := KTm.var 2
  let pSucc : KProof :=
    let p1 := KProof.ax (.n1AddSucc k (ktmSucc nInStep))
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k (ktmSucc nInStep)) (.hyp 0)
    let p3 := mkCong tyN1 (ktmSucc (.var 0)) (ktmSucc (.add k nInStep))
      (mkEqSym tyN1 (.add (ktmSucc k) nInStep) (.ax (.n1AddSucc k nInStep)))
    mkEqTrans tyN1 (.add (ktmSucc k) (ktmSucc nInStep)) p1 (mkEqTrans tyN1 (ktmSucc (.add k (ktmSucc nInStep))) p2 p3)
  let prf := (mkN1Ind m phi pBase pSucc).getD .topI
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n))
  , budget := some Footprint.muIPV
  , proof := prf }

-- Entry 2: m <= n -> succ(m) <= succ(n) (swapped args [n, m])
private def eSuccLeMonoSwapped : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 2)) (ktmSucc (.var 0)))
  let pBase : KProof :=
    let m0 := KTm.var 1
    let s4 := KProof.ax (.s4 fN1 m0 (.inl .one tyN1 .unit))
    let hMSubInlOr := KProof.impE (.andE1 s4) (.hyp 0)
    let refl0 := (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1)).getD .topI
    let eqCase := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1))
      (mkEqSym tyN1 m0 (.hyp 0)) refl0
    let hS3L := KProof.ax (.s3L tyN1 m0 .unit)
    let hS1 := KProof.ax (.s1 m0)
    let goalBase := KFm.sub tyN1 tyN1 (ktmSucc m0) (ktmSucc ktmZeroN1)
    let hBotOrSub1 := KProof.impE (.andE1 hS3L) (.hyp 0)
    let br1 := KProof.botE goalBase (.hyp 0)
    let br2 := KProof.botE goalBase (KProof.impE (.andE1 hS1) (.hyp 0))
    let subCase := KProof.orE hBotOrSub1 br1 br2
    .impI (.sub tyN1 tyN1 m0 ktmZeroN1) (.orE hMSubInlOr eqCase subCase)
  let pSucc : KProof :=
    let k := KTm.var 0
    let mS := KTm.var 2
    let goalS := KFm.sub tyN1 tyN1 (ktmSucc mS) (ktmSucc (ktmSucc k))
    let s4 := KProof.ax (.s4 fN1 mS (.inr .one tyN1 k))
    let hOr := KProof.impE (.andE1 s4) (.hyp 0)
    let reflSucc := (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc k))).getD .topI
    let brEq := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k))))
      (mkEqSym tyN1 mS (.hyp 0)) reflSucc
    let s3r := KProof.ax (.s3R .one mS k)
    let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0)
    let brBot := KProof.botE goalS (.hyp 0)
    let succKLeSuccSuccK := KProof.lemma lidLeSucc [ktmSucc k]
    let brSub := KProof.impE (.ax (.s5Trans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))))
      (.andI (.impE (.hyp 3) (.hyp 0)) succKLeSuccSuccK)
    let brSum := KProof.orE hOr2 brBot brSub
    .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq brSum)
  let prfSwapped := (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
  let swappedGoal := KFm.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  { ctx := [tyN1, tyN1], goal := swappedGoal, budget := some Footprint.muIPV, proof := prfSwapped }

-- Entry 3: m <= n -> succ(m) <= succ(n)
private def eSuccLeMono : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
  , budget := some Footprint.muIPV
  , proof := .lemma lidSuccLeMonoSwapped [.var 1, .var 0] }

-- Entry 4: norm(0) = 3
private def eNormZero : KThmEntry :=
  let p1 := KProof.ax (.n2In fN1 (.inl .one tyN1 .unit))
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inl .one tyN1 .unit)) (.ax (.n2Inl tyN1 .unit))
  let p3 := mkCong tyN1 (ktmSuccN 2 (.var 0)) (.norm .unit) (.ax .n2Unit)
  let prf := eqChain tyN1 (.norm ktmZeroN1)
    [ (ktmSucc (.norm (.inl .one tyN1 .unit)), p1)
    , (ktmSuccN 2 (.norm .unit), p2)
    , (ktmNat 3, p3) ]
  { ctx := [], goal := .eq tyN1 (.norm ktmZeroN1) (ktmNat 3), budget := some Footprint.muIPV, proof := prf }

-- Entry 5: norm(succ(x)) = succ^2(norm(x))
private def eNormSucc : KThmEntry :=
  let x := KTm.var 0
  let p1 := KProof.ax (.n2In fN1 (.inr .one tyN1 x))
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr .one tyN1 x)) (.ax (.n2Inr .one x))
  let prf := eqChain tyN1 (.norm (ktmSucc x))
    [ (ktmSucc (.norm (.inr .one tyN1 x)), p1)
    , (ktmSuccN 2 (.norm x), p2) ]
  { ctx := [tyN1], goal := .eq tyN1 (.norm (ktmSucc x)) (ktmSuccN 2 (.norm x)), budget := some Footprint.muIPV, proof := prf }

-- Entry 6: norm(b : Two) = 2
private def eNormTwo : KThmEntry :=
  let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
  let pFF := eqChain tyN1 (.norm ktmFF)
    [ (ktmSucc (.norm .unit), .ax (.n2Inl .one .unit))
    , (ktmNat 2, mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit)) ]
  let pTT := eqChain tyN1 (.norm ktmTT)
    [ (ktmSucc (.norm .unit), .ax (.n2Inr .one .unit))
    , (ktmNat 2, mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit)) ]
  { ctx := [tyTwo], goal := motive, budget := some Footprint.muIPV, proof := mkTwoCases (.var 0) motive pFF pTT }

-- Entry 7: norm(nil[Two]) = 3
private def eNormNil : KThmEntry :=
  let p1 := KProof.ax (.n2In fW2 (.inl .one (.prod tyTwo tyW2) .unit))
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inl .one (.prod tyTwo tyW2) .unit)) (.ax (.n2Inl (.prod tyTwo tyW2) .unit))
  let p3 := mkCong tyN1 (ktmSuccN 2 (.var 0)) (.norm .unit) (.ax .n2Unit)
  let prf := eqChain tyN1 (.norm (ktmNil tyTwo))
    [ (ktmSucc (.norm (.inl .one (.prod tyTwo tyW2) .unit)), p1)
    , (ktmSuccN 2 (.norm .unit), p2)
    , (ktmNat 3, p3) ]
  { ctx := [], goal := .eq tyN1 (.norm (ktmNil tyTwo)) (ktmNat 3), budget := some Footprint.muIPV, proof := prf }

-- Entry 8: norm(cons(b, t)) = succ^5(norm(t))
private def eNormCons : KThmEntry :=
  let b := KTm.var 0
  let t := KTm.var 1
  let c := ktmCons tyTwo b t
  let p1 := KProof.ax (.n2In fW2 (.inr .one (.prod tyTwo tyW2) (.pair b t)))
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr .one (.prod tyTwo tyW2) (.pair b t))) (.ax (.n2Inr .one (.pair b t)))
  let p3 := mkCong tyN1 (ktmSuccN 2 (.var 0)) (.norm (.pair b t)) (.ax (.n2Pair b t))
  let p4 := mkCong tyN1 (ktmSuccN 3 (.add (.var 0) (.norm (ktmShift t)))) (.norm b) (.lemma lidNormTwo [b])
  let p5 := mkCong tyN1 (ktmSuccN 3 (.var 0)) (.add (ktmNat 2) (.norm t)) (mkAddNat 2 (.norm t))
  let prf := eqChain tyN1 (.norm c)
    [ (ktmSucc (.norm (.inr .one (.prod tyTwo tyW2) (.pair b t))), p1)
    , (ktmSuccN 2 (.norm (.pair b t)), p2)
    , (ktmSuccN 3 (.add (.norm b) (.norm t)), p3)
    , (ktmSuccN 3 (.add (ktmNat 2) (.norm t)), p4)
    , (ktmSuccN 5 (.norm t), p5) ]
  { ctx := [tyTwo, tyW2], goal := .eq tyN1 (.norm c) (ktmSuccN 5 (.norm t)), budget := some Footprint.muIPV, proof := prf }

-- Entry 9: t <= cons(b, t)
private def eSubCons : KThmEntry :=
  let b := KTm.var 0
  let t := KTm.var 1
  let c := ktmCons tyTwo b t
  let tRefl := (mkSubReflOfTy tyW2 t).getD .topI
  let s2 := KProof.ax (.s2 t b t)
  let tSubPair := KProof.impE (.andE2 s2) (.orI2 (.or .bot (.sub tyW2 tyTwo t b)) tRefl)
  let s3r := KProof.ax (.s3R .one t (.pair b t))
  let tSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot tSubPair)
  let s4 := KProof.ax (.s4 fW2 t (.inr .one (.prod tyTwo tyW2) (.pair b t)))
  let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyW2 t c) tSubInr)
  { ctx := [tyTwo, tyW2], goal := .sub tyW2 tyW2 t c, budget := some Footprint.muIPV, proof := prf }

-- Entry 10: norm(((0, 0), 0)) = 11
private def eNormTripleZero : KThmEntry :=
  let z := ktmZeroN1
  let nz := KTm.norm z
  let pZ := KProof.lemma lidNormZero []
  let pPair00 := eqChain tyN1 (.norm (.pair z z))
    [ (ktmSucc (.add nz nz), .ax (.n2Pair z z))
    , (ktmSucc (.add (ktmNat 3) nz), mkCong tyN1 (ktmSucc (.add (.var 0) nz)) nz pZ)
    , (ktmSucc (.add (ktmNat 3) (ktmNat 3)), mkCong tyN1 (ktmSucc (.add (ktmNat 3) (.var 0))) nz pZ)
    , (ktmNat 7, mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat 3) (ktmNat 3)) (mkAddNat 3 (ktmNat 3))) ]
  let pTriple := eqChain tyN1 (.norm (.pair (.pair z z) z))
    [ (ktmSucc (.add (.norm (.pair z z)) nz), .ax (.n2Pair (.pair z z) z))
    , (ktmSucc (.add (ktmNat 7) nz), mkCong tyN1 (ktmSucc (.add (.var 0) nz)) (.norm (.pair z z)) pPair00)
    , (ktmSucc (.add (ktmNat 7) (ktmNat 3)), mkCong tyN1 (ktmSucc (.add (ktmNat 7) (.var 0))) nz pZ)
    , (ktmNat 11, mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat 7) (ktmNat 3)) (mkAddNat 7 (ktmNat 3))) ]
  { ctx := [], goal := .eq tyN1 (.norm (.pair (.pair z z) z)) (ktmNat 11), budget := some Footprint.muIPV, proof := pTriple }

-- Entry 11: norm(((succ k, succ k), succ k)) = succ^6(norm(((k, k), k)))
private def eNormTripleSucc : KThmEntry :=
  let k := KTm.var 0
  let s := ktmSucc k
  let nk := KTm.norm k
  let ns := KTm.norm s
  let sumKK := KTm.add nk nk
  let sumKKK := KTm.add sumKK nk
  let pNs := KProof.lemma lidNormSucc [k]
  let pAddSS := eqChain tyN1 (.add ns ns)
    [ (.add (ktmSuccN 2 nk) ns, mkCong tyN1 (.add (.var 0) (ktmShift ns)) ns pNs)
    , (ktmSuccN 2 (.add nk ns), mkAddSuccLeftN 2 nk ns)
    , (ktmSuccN 2 (.add nk (ktmSuccN 2 nk)), mkCong tyN1 (ktmSuccN 2 (.add (ktmShift nk) (.var 0))) ns pNs)
    , (ktmSuccN 4 sumKK, mkCong tyN1 (ktmSuccN 2 (.var 0)) (.add nk (ktmSuccN 2 nk)) (mkAddSuccRightN 2 nk nk)) ]
  let pPairSS := eqChain tyN1 (.norm (.pair s s))
    [ (ktmSucc (.add ns ns), .ax (.n2Pair s s))
    , (ktmSuccN 5 sumKK, mkCong tyN1 (ktmSucc (.var 0)) (.add ns ns) pAddSS) ]
  let pLHS := eqChain tyN1 (.norm (.pair (.pair s s) s))
    [ (ktmSucc (.add (.norm (.pair s s)) ns), .ax (.n2Pair (.pair s s) s))
    , (ktmSucc (.add (ktmSuccN 5 sumKK) ns), mkCong tyN1 (ktmSucc (.add (.var 0) (ktmShift ns))) (.norm (.pair s s)) pPairSS)
    , (ktmSucc (.add (ktmSuccN 5 sumKK) (ktmSuccN 2 nk)), mkCong tyN1 (ktmSucc (.add (ktmSuccN 5 (ktmShift sumKK)) (.var 0))) ns pNs)
    , (ktmSuccN 6 (.add sumKK (ktmSuccN 2 nk)), mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmSuccN 5 sumKK) (ktmSuccN 2 nk)) (mkAddSuccLeftN 5 sumKK (ktmSuccN 2 nk)))
    , (ktmSuccN 8 sumKKK, mkCong tyN1 (ktmSuccN 6 (.var 0)) (.add sumKK (ktmSuccN 2 nk)) (mkAddSuccRightN 2 sumKK nk)) ]
  let pK3 := eqChain tyN1 (.norm (.pair (.pair k k) k))
    [ (ktmSucc (.add (.norm (.pair k k)) nk), .ax (.n2Pair (.pair k k) k))
    , (ktmSucc (.add (ktmSucc sumKK) nk), mkCong tyN1 (ktmSucc (.add (.var 0) (ktmShift nk))) (.norm (.pair k k)) (.ax (.n2Pair k k)))
    , (ktmSuccN 2 sumKKK, mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmSucc sumKK) nk) (.ax (.n1AddSucc sumKK nk))) ]
  let pRHS := mkCong tyN1 (ktmSuccN 6 (.var 0)) (.norm (.pair (.pair k k) k)) pK3
  let prf := mkEqTrans tyN1 (.norm (.pair (.pair s s) s)) pLHS (mkEqSym tyN1 (ktmSuccN 6 (.norm (.pair (.pair k k) k))) pRHS)
  { ctx := [tyN1]
  , goal := .eq tyN1 (.norm (.pair (.pair s s) s)) (ktmSuccN 6 (.norm (.pair (.pair k k) k)))
  , budget := some Footprint.muIPV
  , proof := prf }

-- Entry 12: Bound invariance for iterOnes
private def boundInvBody (w b1 b2 : KTm) : KFm :=
  .imp (.and (kfmPrec w b1) (kfmPrec w b2))
       (.and (.eq tyN1 (iterOnes w b1) (iterOnes w b2))
             (kfmPrec (iterOnes w b1) w))

private def eIterBoundInv : KThmEntry :=
  let w0 := KTm.var 0
  let b1_0 := KTm.var 1
  let b2_0 := KTm.var 2
  let phi := boundInvBody (.var 0) (.var 2) (.var 3)

  -- Nil branch in [tyW2, tyW2, tyW2]:
  let pNil : KProof :=
    let nilTm := ktmNil tyTwo
    let c1 := onesCandNil b1_0
    let c2 := onesCandNil b2_0
    let pCand1 := mkCandNil b1_0
    let pCand2 := mkCandNil b2_0
    let pNormZero := KProof.lemma lidNormZero []
    let pNormNil := KProof.lemma lidNormNil []
    let pNormZeroEqNil := mkEqTrans tyN1 (.norm ktmZeroN1) pNormZero (mkEqSym tyN1 (.norm nilTm) pNormNil)
    let pNormC1EqNil := mkEqTrans tyN1 (.norm c1) (mkCong tyN1 (.norm (.var 0)) c1 pCand1) pNormZeroEqNil
    let pNormC2EqNil := mkEqTrans tyN1 (.norm c2) (mkCong tyN1 (.norm (.var 0)) c2 pCand2) pNormZeroEqNil
    let pNormC1B1 := mkSubRewriteL (.norm b1_0) (mkEqSym tyN1 (.norm c1) pNormC1EqNil) (.andE1 (.hyp 0))
    let pNormC2B2 := mkSubRewriteL (.norm b2_0) (mkEqSym tyN1 (.norm c2) pNormC2EqNil) (.andE2 (.hyp 0))
    let vNil := KTm.inl .one (.prod tyTwo tyW2) .unit
    let pI1 := KProof.impE (.ax (.i1 fW2 tyN1 vNil ones_count_step b1_0)) pNormC1B1
    let pI2 := KProof.impE (.ax (.i1 fW2 tyN1 vNil ones_count_step b2_0)) pNormC2B2
    let p1Zero := mkEqTrans tyN1 (iterOnes nilTm b1_0) pI1 pCand1
    let p2Zero := mkEqTrans tyN1 (iterOnes nilTm b2_0) pI2 pCand2
    let pEq12 := mkEqTrans tyN1 (iterOnes nilTm b1_0) p1Zero (mkEqSym tyN1 (iterOnes nilTm b2_0) p2Zero)
    let pNorm1EqNil := mkEqTrans tyN1 (.norm (iterOnes nilTm b1_0))
      (mkCong tyN1 (.norm (.var 0)) (iterOnes nilTm b1_0) p1Zero) pNormZeroEqNil
    let pNormRefl := (mkSubReflOfTy tyN1 (.norm nilTm)).getD .topI
    let pNormBound := mkSubRewriteL (.norm nilTm) (mkEqSym tyN1 (.norm (iterOnes nilTm b1_0)) pNorm1EqNil) pNormRefl
    .impI (.and (kfmPrec nilTm b1_0) (kfmPrec nilTm b2_0)) (.andI pEq12 pNormBound)

  -- Cons branch in [tyW2, tyTwo, tyW2, tyW2, tyW2] (t = var 0, h = var 1, b1 = var 3, b2 = var 4):
  let pCons : KProof :=
    let t := KTm.var 0
    let b1 := KTm.var 3
    let b2 := KTm.var 4
    let motive := boundInvBody (ktmCons tyTwo (.var 0) (.var 1)) (.var 4) (.var 5)
    let pFF : KProof :=
      let cw := ktmCons tyTwo ktmFF t
      let v := KTm.inr .one (.prod tyTwo tyW2) (.pair ktmFF t)
      let pTLeC := KProof.ax (.s5NormMono t cw)
      let pSubT := KProof.impE pTLeC (.lemma lidSubCons [ktmFF, t])
      let pTLeB1 := mkLeTrans (.norm t) (.norm cw) (.norm b1) pSubT (.andE1 (.hyp 0))
      let pTLeB2 := mkLeTrans (.norm t) (.norm cw) (.norm b2) pSubT (.andE2 (.hyp 0))
      let pIH := KProof.impE (.hyp 1) (.andI pTLeB1 pTLeB2)
      let pRecEq := KProof.andE1 pIH
      let pRecNorm := KProof.andE2 pIH
      let c1 := onesCandCons ktmFF t b1
      let c2 := onesCandCons ktmFF t b2
      let pCand1 := mkCandConsFF t b1
      let pCand2 := mkCandConsFF t b2
      let pC1LeT := mkSubRewriteL (.norm t) (mkEqSym tyN1 (.norm c1) (mkCong tyN1 (.norm (.var 0)) c1 pCand1)) pRecNorm
      let pC1LeCw := mkLeTrans (.norm c1) (.norm t) (.norm cw) pC1LeT pSubT
      let pC1LeB1 := mkLeTrans (.norm c1) (.norm cw) (.norm b1) pC1LeCw (.andE1 (.hyp 0))
      let pC1EqC2 := eqChain tyN1 c1
        [ (iterOnes t b1, pCand1)
        , (iterOnes t b2, pRecEq)
        , (c2, mkEqSym tyN1 c2 pCand2) ]
      let pC2LeB2 := mkLeTrans (.norm c2) (.norm cw) (.norm b2)
        (mkSubRewriteL (.norm cw) (mkCong tyN1 (.norm (.var 0)) c1 pC1EqC2) pC1LeCw)
        (.andE2 (.hyp 0))
      let pI1 := KProof.impE (.ax (.i1 fW2 tyN1 v ones_count_step b1)) pC1LeB1
      let pI2 := KProof.impE (.ax (.i1 fW2 tyN1 v ones_count_step b2)) pC2LeB2
      let pEq12 := eqChain tyN1 (iterOnes cw b1)
        [ (c1, pI1)
        , (c2, pC1EqC2)
        , (iterOnes cw b2, mkEqSym tyN1 (iterOnes cw b2) pI2) ]
      let pIterLeCw := mkSubRewriteL (.norm cw)
        (mkEqSym tyN1 (.norm (iterOnes cw b1)) (mkCong tyN1 (.norm (.var 0)) (iterOnes cw b1) pI1))
        pC1LeCw
      .impI (.and (kfmPrec cw b1) (kfmPrec cw b2)) (.andI pEq12 pIterLeCw)

    let pTT : KProof :=
      let cw := ktmCons tyTwo ktmTT t
      let v := KTm.inr .one (.prod tyTwo tyW2) (.pair ktmTT t)
      let pSubT := KProof.impE (.ax (.s5NormMono t cw)) (.lemma lidSubCons [ktmTT, t])
      let pTLeB1 := mkLeTrans (.norm t) (.norm cw) (.norm b1) pSubT (.andE1 (.hyp 0))
      let pTLeB2 := mkLeTrans (.norm t) (.norm cw) (.norm b2) pSubT (.andE2 (.hyp 0))
      let pIH := KProof.impE (.hyp 1) (.andI pTLeB1 pTLeB2)
      let pRecEq := KProof.andE1 pIH
      let pRecNorm := KProof.andE2 pIH
      let c1 := onesCandCons ktmTT t b1
      let c2 := onesCandCons ktmTT t b2
      let pCand1 := mkCandConsTT t b1
      let pCand2 := mkCandConsTT t b2
      let pNormSuccRec := eqChain tyN1 (.norm c1)
        [ (.norm (ktmSucc (iterOnes t b1)), mkCong tyN1 (.norm (.var 0)) c1 pCand1)
        , (ktmSuccN 2 (.norm (iterOnes t b1)), .lemma lidNormSucc [iterOnes t b1]) ]
      let pLeSucc2T := mkSuccNLeMono 2 (.norm (iterOnes t b1)) (.norm t) pRecNorm
      let pLeSucc5T := mkLeTrans (ktmSuccN 2 (.norm (iterOnes t b1))) (ktmSuccN 2 (.norm t)) (ktmSuccN 5 (.norm t))
        pLeSucc2T (mkLeAddSucc 3 (ktmSuccN 2 (.norm t)))
      let pNormCw := KProof.lemma lidNormCons [ktmTT, t]
      let pC1LeCw := mkSubRewriteL (.norm cw)
        (mkEqSym tyN1 (.norm c1) pNormSuccRec)
        (mkSubRewriteR (ktmSuccN 2 (.norm (iterOnes t b1))) (mkEqSym tyN1 (.norm cw) pNormCw) pLeSucc5T)
      let pC1LeB1 := mkLeTrans (.norm c1) (.norm cw) (.norm b1) pC1LeCw (.andE1 (.hyp 0))
      let pC1EqC2 := eqChain tyN1 c1
        [ (ktmSucc (iterOnes t b1), pCand1)
        , (ktmSucc (iterOnes t b2), mkCong tyN1 (ktmSucc (.var 0)) (iterOnes t b1) pRecEq)
        , (c2, mkEqSym tyN1 c2 pCand2) ]
      let pC2LeB2 := mkLeTrans (.norm c2) (.norm cw) (.norm b2)
        (mkSubRewriteL (.norm cw) (mkCong tyN1 (.norm (.var 0)) c1 pC1EqC2) pC1LeCw)
        (.andE2 (.hyp 0))
      let pI1 := KProof.impE (.ax (.i1 fW2 tyN1 v ones_count_step b1)) pC1LeB1
      let pI2 := KProof.impE (.ax (.i1 fW2 tyN1 v ones_count_step b2)) pC2LeB2
      let pEq12 := eqChain tyN1 (iterOnes cw b1)
        [ (c1, pI1)
        , (c2, pC1EqC2)
        , (iterOnes cw b2, mkEqSym tyN1 (iterOnes cw b2) pI2) ]
      let pIterLeCw := mkSubRewriteL (.norm cw)
        (mkEqSym tyN1 (.norm (iterOnes cw b1)) (mkCong tyN1 (.norm (.var 0)) (iterOnes cw b1) pI1))
        pC1LeCw
      .impI (.and (kfmPrec cw b1) (kfmPrec cw b2)) (.andI pEq12 pIterLeCw)

    mkTwoCases (.var 1) motive pFF pTT

  let prf := (mkListInd tyTwo w0 phi pNil pCons).getD .topI
  { ctx := [tyW2, tyW2, tyW2]
  , goal := boundInvBody w0 b1_0 b2_0
  , budget := some Footprint.muIPV
  , proof := prf }

-- Entry 13: ones_count(nil[Two]) = 0
private def eOnesCountNil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let vNil := KTm.inl .one (.prod tyTwo tyW2) .unit
  let c := onesCandNil nilTm
  let pCand := mkCandNil nilTm
  let pNormZero := KProof.lemma lidNormZero []
  let pNormNil := KProof.lemma lidNormNil []
  let pNormCEqNil := eqChain tyN1 (.norm c)
    [ (.norm ktmZeroN1, mkCong tyN1 (.norm (.var 0)) c pCand)
    , (ktmNat 3, pNormZero)
    , (.norm nilTm, mkEqSym tyN1 (.norm nilTm) pNormNil) ]
  let pNormRefl := (mkSubReflOfTy tyN1 (.norm nilTm)).getD .topI
  let pNormBound := mkSubRewriteL (.norm nilTm) (mkEqSym tyN1 (.norm c) pNormCEqNil) pNormRefl
  let pI1 := KProof.impE (.ax (.i1 fW2 tyN1 vNil ones_count_step nilTm)) pNormBound
  let prf := mkEqTrans tyN1 (ones_count nilTm) pI1 pCand
  { ctx := [], goal := .eq tyN1 (ones_count nilTm) ktmZeroN1, budget := some Footprint.muIPV, proof := prf }

-- Entry 14: ones_count(cons(ff, w)) = ones_count(w)
private def eOnesCountConsFF : KThmEntry :=
  let w := KTm.var 0
  let cw := ktmCons tyTwo ktmFF w
  let v := KTm.inr .one (.prod tyTwo tyW2) (.pair ktmFF w)
  let pWLeCw := KProof.impE (.ax (.s5NormMono w cw)) (.lemma lidSubCons [ktmFF, w])
  let pWLeW := (mkSubReflOfTy tyN1 (.norm w)).getD .topI
  let pInv := KProof.impE (.lemma lidIterBoundInv [w, cw, w]) (.andI pWLeCw pWLeW)
  let pRecEq := KProof.andE1 pInv
  let pRecNorm := KProof.andE2 pInv
  let c := onesCandCons ktmFF w cw
  let pCand := mkCandConsFF w cw
  let pCLeW := mkSubRewriteL (.norm w) (mkEqSym tyN1 (.norm c) (mkCong tyN1 (.norm (.var 0)) c pCand)) pRecNorm
  let pCLeCw := mkLeTrans (.norm c) (.norm w) (.norm cw) pCLeW pWLeCw
  let pI1 := KProof.impE (.ax (.i1 fW2 tyN1 v ones_count_step cw)) pCLeCw
  let prf := eqChain tyN1 (ones_count cw)
    [ (c, pI1)
    , (iterOnes w cw, pCand)
    , (ones_count w, pRecEq) ]
  { ctx := [tyW2], goal := .eq tyN1 (ones_count cw) (ones_count w), budget := some Footprint.muIPV, proof := prf }

-- Entry 15: ones_count(cons(tt, w)) = succ(ones_count(w))
private def eOnesCountConsTT : KThmEntry :=
  let w := KTm.var 0
  let cw := ktmCons tyTwo ktmTT w
  let v := KTm.inr .one (.prod tyTwo tyW2) (.pair ktmTT w)
  let pWLeCw := KProof.impE (.ax (.s5NormMono w cw)) (.lemma lidSubCons [ktmTT, w])
  let pWLeW := (mkSubReflOfTy tyN1 (.norm w)).getD .topI
  let pInv := KProof.impE (.lemma lidIterBoundInv [w, cw, w]) (.andI pWLeCw pWLeW)
  let pRecEq := KProof.andE1 pInv
  let pRecNorm := KProof.andE2 pInv
  let c := onesCandCons ktmTT w cw
  let pCand := mkCandConsTT w cw
  let pNormSuccRec := eqChain tyN1 (.norm c)
    [ (.norm (ktmSucc (iterOnes w cw)), mkCong tyN1 (.norm (.var 0)) c pCand)
    , (ktmSuccN 2 (.norm (iterOnes w cw)), .lemma lidNormSucc [iterOnes w cw]) ]
  let pLeSucc2W := mkSuccNLeMono 2 (.norm (iterOnes w cw)) (.norm w) pRecNorm
  let pLeSucc5W := mkLeTrans (ktmSuccN 2 (.norm (iterOnes w cw))) (ktmSuccN 2 (.norm w)) (ktmSuccN 5 (.norm w))
    pLeSucc2W (mkLeAddSucc 3 (ktmSuccN 2 (.norm w)))
  let pNormCw := KProof.lemma lidNormCons [ktmTT, w]
  let pCLeCw := mkSubRewriteL (.norm cw)
    (mkEqSym tyN1 (.norm c) pNormSuccRec)
    (mkSubRewriteR (ktmSuccN 2 (.norm (iterOnes w cw))) (mkEqSym tyN1 (.norm cw) pNormCw) pLeSucc5W)
  let pI1 := KProof.impE (.ax (.i1 fW2 tyN1 v ones_count_step cw)) pCLeCw
  let prf := eqChain tyN1 (ones_count cw)
    [ (c, pI1)
    , (ktmSucc (iterOnes w cw), pCand)
    , (ktmSucc (ones_count w), mkCong tyN1 (ktmSucc (.var 0)) (iterOnes w cw) pRecEq) ]
  { ctx := [tyW2], goal := .eq tyN1 (ones_count cw) (ktmSucc (ones_count w)), budget := some Footprint.muIPV, proof := prf }

-- Entry 16: exists (w : W2 <=_norm ((n, n), n)), ones_count(w) = n
private def wordExistsGoal (n : KTm) : KFm :=
  kfmBExistsPrec tyW2 (.pair (.pair n n) n) (.eq tyN1 (ones_count (.var 0)) (ktmShift n))

private def eWordWithOnesExists : KThmEntry :=
  let phi := wordExistsGoal (.var 0)
  let z := ktmZeroN1
  let tripleZ := KTm.pair (.pair z z) z
  let bodyZ := KFm.and (kfmPrec (.var 0) tripleZ) (.eq tyN1 (ones_count (.var 0)) z)
  let pNilNorm := KProof.lemma lidNormNil []
  let pTripleZeroNorm := KProof.lemma lidNormTripleZero []
  let p3Le11 := mkLeAddSucc 8 (ktmNat 3)
  let pNilLeTripleZ := mkSubRewriteL (.norm tripleZ) (mkEqSym tyN1 (.norm (ktmNil tyTwo)) pNilNorm)
    (mkSubRewriteR (ktmNat 3) (mkEqSym tyN1 (.norm tripleZ) pTripleZeroNorm) p3Le11)
  let pBase := KProof.existsI tyW2 bodyZ (ktmNil tyTwo) (.andI pNilLeTripleZ (.lemma lidOnesCountNil []))

  let pSucc : KProof :=
    let k0 := KTm.var 0
    let sk0 := ktmSucc k0
    let pBody : KProof :=
      let w := KTm.var 0
      let k := KTm.var 1
      let sk := ktmSucc k
      let cw := ktmCons tyTwo ktmTT w
      let tripleK := KTm.pair (.pair k k) k
      let tripleSK := KTm.pair (.pair sk sk) sk
      let bodySK := KFm.and (kfmPrec (.var 0) (ktmShift tripleSK)) (.eq tyN1 (ones_count (.var 0)) (ktmShift sk))
      let pNormIH := KProof.andE1 (.hyp 0)
      let pOnesIH := KProof.andE2 (.hyp 0)
      let pOnesCW := mkEqTrans tyN1 (ones_count cw)
        (.lemma lidOnesCountConsTT [w])
        (mkCong tyN1 (ktmSucc (.var 0)) (ones_count w) pOnesIH)
      let pNC := KProof.lemma lidNormCons [ktmTT, w]
      let pSucc5Le := mkSuccNLeMono 5 (.norm w) (.norm tripleK) pNormIH
      let pStep6 := mkLeAddSucc 1 (ktmSuccN 5 (.norm tripleK))
      let pLeSucc6 := mkLeTrans (ktmSuccN 5 (.norm w)) (ktmSuccN 5 (.norm tripleK)) (ktmSuccN 6 (.norm tripleK)) pSucc5Le pStep6
      let pNTS := KProof.lemma lidNormTripleSucc [k]
      let pNormCW := mkSubRewriteL (.norm tripleSK) (mkEqSym tyN1 (.norm cw) pNC)
        (mkSubRewriteR (ktmSuccN 5 (.norm w)) (mkEqSym tyN1 (.norm tripleSK) pNTS) pLeSucc6)
      KProof.existsI tyW2 bodySK cw (.andI pNormCW pOnesCW)
    KProof.existsE (wordExistsGoal sk0) (.hyp 0) pBody

  let prf := (mkN1IndISi2 1 (.var 0) phi pBase pSucc).getD .topI
  { ctx := [tyN1]
  , goal := kfmBExistsPrec tyW2 (.pair (.pair (.var 0) (.var 0)) (.var 0)) (.eq tyN1 (ones_count (.var 0)) (.var 1))
  , budget := some (Footprint.muISi2 1)
  , proof := prf }

private abbrev StepRes (env : List EnvEntry) (e : KThmEntry) (b : Footprint) : Prop :=
  NDPrv b e.ctx [] e.goal ∧ EnvValid (env ++ [⟨e.ctx, e.goal, b⟩])

private theorem stepValid (env : List EnvEntry) (e : KThmEntry) (b : Footprint)
    (henv : EnvValid env) (hb : e.budget = some b)
    (hchk : checkEntry env e = some ⟨e.ctx, e.goal, b⟩) :
    StepRes env e b := by
  have h := checkEntry_sound henv hchk
  have hnd := h.2
  simp only [hb] at hnd
  exact ⟨hnd.2.2, envValid_append_one henv h.1⟩

private def addEnv (env : List EnvEntry) (e : KThmEntry) (b : Footprint) : List EnvEntry :=
  env ++ [⟨e.ctx, e.goal, b⟩]

private def env0 : List EnvEntry := []
private theorem henv0 : EnvValid env0 := fun _ h => False.elim (List.not_mem_nil h)

private theorem v0 : StepRes env0 eLeSucc Footprint.muIPV := stepValid env0 eLeSucc Footprint.muIPV henv0 rfl rfl
private def env1 : List EnvEntry := addEnv env0 eLeSucc Footprint.muIPV
private theorem v1 : StepRes env1 eAddSuccR Footprint.muIPV := stepValid env1 eAddSuccR Footprint.muIPV v0.2 rfl rfl
private def env2 : List EnvEntry := addEnv env1 eAddSuccR Footprint.muIPV
private theorem v2 : StepRes env2 eSuccLeMonoSwapped Footprint.muIPV := stepValid env2 eSuccLeMonoSwapped Footprint.muIPV v1.2 rfl rfl
private def env3 : List EnvEntry := addEnv env2 eSuccLeMonoSwapped Footprint.muIPV
private theorem v3 : StepRes env3 eSuccLeMono Footprint.muIPV := stepValid env3 eSuccLeMono Footprint.muIPV v2.2 rfl rfl
private def env4 : List EnvEntry := addEnv env3 eSuccLeMono Footprint.muIPV
private theorem v4 : StepRes env4 eNormZero Footprint.muIPV := stepValid env4 eNormZero Footprint.muIPV v3.2 rfl rfl
private def env5 : List EnvEntry := addEnv env4 eNormZero Footprint.muIPV
private theorem v5 : StepRes env5 eNormSucc Footprint.muIPV := stepValid env5 eNormSucc Footprint.muIPV v4.2 rfl rfl
private def env6 : List EnvEntry := addEnv env5 eNormSucc Footprint.muIPV
private theorem v6 : StepRes env6 eNormTwo Footprint.muIPV := stepValid env6 eNormTwo Footprint.muIPV v5.2 rfl rfl
private def env7 : List EnvEntry := addEnv env6 eNormTwo Footprint.muIPV
private theorem v7 : StepRes env7 eNormNil Footprint.muIPV := stepValid env7 eNormNil Footprint.muIPV v6.2 rfl rfl
private def env8 : List EnvEntry := addEnv env7 eNormNil Footprint.muIPV
private theorem v8 : StepRes env8 eNormCons Footprint.muIPV := stepValid env8 eNormCons Footprint.muIPV v7.2 rfl rfl
private def env9 : List EnvEntry := addEnv env8 eNormCons Footprint.muIPV
private theorem v9 : StepRes env9 eSubCons Footprint.muIPV := stepValid env9 eSubCons Footprint.muIPV v8.2 rfl rfl
private def env10 : List EnvEntry := addEnv env9 eSubCons Footprint.muIPV
private theorem v10 : StepRes env10 eNormTripleZero Footprint.muIPV := stepValid env10 eNormTripleZero Footprint.muIPV v9.2 rfl rfl
private def env11 : List EnvEntry := addEnv env10 eNormTripleZero Footprint.muIPV
private theorem v11 : StepRes env11 eNormTripleSucc Footprint.muIPV := stepValid env11 eNormTripleSucc Footprint.muIPV v10.2 rfl rfl
private def env12 : List EnvEntry := addEnv env11 eNormTripleSucc Footprint.muIPV
private theorem v12 : StepRes env12 eIterBoundInv Footprint.muIPV := stepValid env12 eIterBoundInv Footprint.muIPV v11.2 rfl rfl
private def env13 : List EnvEntry := addEnv env12 eIterBoundInv Footprint.muIPV
private theorem v13 : StepRes env13 eOnesCountNil Footprint.muIPV := stepValid env13 eOnesCountNil Footprint.muIPV v12.2 rfl rfl
private def env14 : List EnvEntry := addEnv env13 eOnesCountNil Footprint.muIPV
private theorem v14 : StepRes env14 eOnesCountConsFF Footprint.muIPV := stepValid env14 eOnesCountConsFF Footprint.muIPV v13.2 rfl rfl
private def env15 : List EnvEntry := addEnv env14 eOnesCountConsFF Footprint.muIPV
private theorem v15 : StepRes env15 eOnesCountConsTT Footprint.muIPV := stepValid env15 eOnesCountConsTT Footprint.muIPV v14.2 rfl rfl
private def env16 : List EnvEntry := addEnv env15 eOnesCountConsTT Footprint.muIPV
private theorem v16 : StepRes env16 eWordWithOnesExists (Footprint.muISi2 1) := stepValid env16 eWordWithOnesExists (Footprint.muISi2 1) v15.2 rfl rfl

theorem ones_count_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (ones_count (ktmNil tyTwo)) ktmZeroN1) :=
  v13.1

theorem ones_count_cons_ff :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyN1 (ones_count (ktmCons tyTwo ktmFF (.var 0))) (ones_count (.var 0))) :=
  v14.1

theorem ones_count_cons_tt :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyN1 (ones_count (ktmCons tyTwo ktmTT (.var 0))) (ktmSucc (ones_count (.var 0)))) :=
  v15.1

theorem word_with_ones_exists :
    NDPrv (Footprint.muISi2 1) [tyN1] []
      (kfmBExistsPrec tyW2 (.pair (.pair (.var 0) (.var 0)) (.var 0)) (.eq tyN1 (ones_count (.var 0)) (.var 1))) :=
  v16.1

