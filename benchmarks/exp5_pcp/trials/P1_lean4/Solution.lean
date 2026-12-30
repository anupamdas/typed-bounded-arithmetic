import MuPVLean
open MuPVLean

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Shared list/boolean helpers matching the specification checker
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
private def _beq  (a b : KTm) : KTm := .case a (ktmShift (_bnot b)) (ktmShift b)

private def _listHead (_elt : Ty) (dflt xs : KTm) : KTm :=
  .case (.out xs) (ktmShift dflt) (.fst (.var 0))
private def _listTail (elt : Ty) (xs : KTm) : KTm :=
  .case (.out xs) (ktmNil elt) (.snd (.var 0))
private def _listDrop (elt : Ty) (xs k : KTm) : KTm :=
  .iter fN1 (tyList elt) k
    (.case (.var 0) (ktmShift (ktmShift xs)) (_listTail elt (.var 0)))
    xs
private def _listNth (elt : Ty) (dflt xs idx : KTm) : KTm :=
  _listHead elt dflt (_listDrop elt xs idx)
private def _w2Nth (w idx : KTm) : KTm := _listNth tyTwo ktmFF w idx

-- Fixed object-level types & macros matching the specification checker
private def tyTbl2 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def tyCoin2 : Ty := .prod (.prod tyN1 tyN1) tyTbl2
private def tyPCPVerifier : Ty := tyList tyCoin2

private def _evalTbl2 (tbl b1 b2 : KTm) : KTm :=
  .case b1
    (.case (ktmShift b2) (.fst (.fst (ktmShift (ktmShift tbl)))) (.snd (.fst (ktmShift (ktmShift tbl)))))
    (.case (ktmShift b2) (.fst (.snd (ktmShift (ktmShift tbl)))) (.snd (.snd (ktmShift (ktmShift tbl)))))
private def _evalCoin (pi c : KTm) : KTm :=
  _evalTbl2 (.snd c) (_w2Nth pi (.fst (.fst c))) (_w2Nth pi (.snd (.fst c)))

def extract_transcript_at (cap pi v : KTm) : KTm :=
  .iter (fList tyCoin2) tyW2 v
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalCoin (ktmShift (ktmShift pi)) (.fst (.var 0))) (.snd (.var 0))))
    cap
def extract_transcript (pi v : KTm) : KTm :=
  extract_transcript_at (.norm v) pi v

def coin_count_at (cap v : KTm) : KTm :=
  .iter (fList tyCoin2) tyN1 v
    (.case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0))))
    cap
def coin_count (v : KTm) : KTm :=
  coin_count_at (.norm v) v

-- Exported transcript macros
def check_transcript (t : KTm) : KTm :=
  .iter (fList tyTwo) tyTwo t
    (.case (.var 0) ktmTT (_band (.fst (.var 0)) (.snd (.var 0))))
    ktmTT

private def w2_len_at (cap t : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 t
    (.case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0))))
    cap
def w2_len (t : KTm) : KTm :=
  w2_len_at (.norm t) t

private def count_tt_at (cap t : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 t
    (.case (.var 0) ktmZeroN1
      (.case (.fst (.var 0)) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))))
    cap
def count_tt (t : KTm) : KTm :=
  count_tt_at (.norm t) t

-- ============================================================================
-- Incremental Per-Lemma Verification Bridge (O(1) RAM per Lemma)
-- ============================================================================

private structure VerifiedLemma where
  item  : EnvEntry
  valid : wfCtx item.ctx = true ∧ checkKFm item.ctx item.goal = true ∧ NDPrv item.fp item.ctx [] item.goal

private def mkEnv : List VerifiedLemma → List EnvEntry
  | []      => []
  | l :: ls => l.item :: mkEnv ls

private theorem mkEnv_valid : ∀ (ls : List VerifiedLemma), EnvValid (mkEnv ls)
  | [] => fun _ h => False.elim (List.not_mem_nil h)
  | l :: ls => fun e he => by
      rcases List.mem_cons.mp he with rfl | hmem
      · exact l.valid
      · exact mkEnv_valid ls e hmem

private theorem verifyLemma (deps : List VerifiedLemma)
    (ctx : Ctx) (goal : KFm) (fp : Footprint) (proof : KProof)
    (hchk : checkEntry (mkEnv deps) { ctx := ctx, goal := goal, budget := some fp, proof := proof } =
            some { ctx := ctx, goal := goal, fp := fp }) :
    wfCtx ctx = true ∧ checkKFm ctx goal = true ∧ NDPrv fp ctx [] goal :=
  (checkEntry_sound (mkEnv_valid deps) hchk).1

-- ============================================================================
-- Internal KProof Combinators
-- ============================================================================

private def _n1Pred (x : KTm) : KTm :=
  .case (.out x) ktmZeroN1 (.var 0)

private def mkEqChain (sig : Ty) (start : KTm) : List KProof → KProof
  | []      => .eqI start
  | p :: ps => ps.foldl (fun acc next => mkEqTrans sig start acc next) p

private def mkLeTrans (x y z : KTm) (p1 p2 : KProof) : KProof :=
  .impE (.ax (.s5Trans x y z)) (.andI p1 p2)

private def mkLeChain (start : KTm) : KProof → List (KTm × KTm × KProof) → KProof
  | p, [] => p
  | p, (mid, dst, pNext) :: rest =>
      mkLeChain start (mkLeTrans start mid dst p pNext) rest

private def mkNormNilEq3 (elemTy : Ty) : KProof :=
  let prodTy := Ty.prod elemTy (tyList elemTy)
  let inlUnit := KTm.inl .one prodTy .unit
  let p1 := KProof.ax (.n2In (fList elemTy) inlUnit)
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inlUnit) (.ax (.n2Inl prodTy .unit))
  let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm .unit) (.ax .n2Unit)
  mkEqChain tyN1 (.norm (ktmNil elemTy)) [p1, p2, p3]

private def mkNormConsEq (elemTy : Ty) (h t : KTm) : KProof :=
  let prodTy := Ty.prod elemTy (tyList elemTy)
  let pr := KTm.pair h t
  let inrPr := KTm.inr .one prodTy pr
  let p1 := KProof.ax (.n2In (fList elemTy) inrPr)
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inrPr) (.ax (.n2Inr .one pr))
  let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm pr) (.ax (.n2Pair h t))
  mkEqChain tyN1 (.norm (ktmCons elemTy h t)) [p1, p2, p3]

private def shiftHypsOnly (depth byN : Nat) : KProof → KProof
  | .ax a => .ax a
  | .hyp idx => .hyp (if idx < depth then idx else idx + byN)
  | .lemma lid args => .lemma lid args
  | .topI => .topI
  | .botE phi p0 => .botE phi (shiftHypsOnly depth byN p0)
  | .andI p1 p2 => .andI (shiftHypsOnly depth byN p1) (shiftHypsOnly depth byN p2)
  | .andE1 p0 => .andE1 (shiftHypsOnly depth byN p0)
  | .andE2 p0 => .andE2 (shiftHypsOnly depth byN p0)
  | .orI1 p0 psi => .orI1 (shiftHypsOnly depth byN p0) psi
  | .orI2 phi p0 => .orI2 phi (shiftHypsOnly depth byN p0)
  | .orE por pl pr => .orE (shiftHypsOnly depth byN por) (shiftHypsOnly (depth + 1) byN pl) (shiftHypsOnly (depth + 1) byN pr)
  | .impI phi p0 => .impI phi (shiftHypsOnly (depth + 1) byN p0)
  | .impE p1 p2 => .impE (shiftHypsOnly depth byN p1) (shiftHypsOnly depth byN p2)
  | .forallI sig p0 => .forallI sig (shiftHypsOnly depth byN p0)
  | .forallE p0 t => .forallE (shiftHypsOnly depth byN p0) t
  | .existsI sig phi t p0 => .existsI sig phi t (shiftHypsOnly depth byN p0)
  | .existsE psi pex pbody => .existsE psi (shiftHypsOnly depth byN pex) (shiftHypsOnly (depth + 1) byN pbody)
  | .eqI t => .eqI t
  | .eqE phi peq psub => .eqE phi (shiftHypsOnly depth byN peq) (shiftHypsOnly depth byN psub)
  | .lem phi => .lem phi

private def mkSumCasesFast (sig tau : Ty) (scrut : KTm) (motive : KFm)
    (leftBranch rightBranch : KProof) : KProof :=
  let sumTy := Ty.sum sig tau
  let goal := kfmSubst0 scrut motive
  let motiveLifted := kfmLift1 motive
  let scrutShift := ktmShift scrut
  let pEqL := mkEqSym sumTy scrutShift (.andE2 (.hyp 0))
  let bodyL := .eqE motiveLifted pEqL (shiftHypsOnly 0 2 leftBranch)
  let caseL := .existsE goal (.hyp 0) bodyL
  let pEqR := mkEqSym sumTy scrutShift (.andE2 (.hyp 0))
  let bodyR := .eqE motiveLifted pEqR (shiftHypsOnly 0 2 rightBranch)
  let caseR := .existsE goal (.hyp 0) bodyR
  .orE (.ax (.d3Exhaust scrut)) caseL caseR

private def mkTwoCasesFast (scrut : KTm) (motive : KFm) (pFF pTT : KProof) : KProof :=
  let motiveLifted := kfmLift1 motive
  let motiveOneL := kfmSubst0 (.inl .one .one (.var 0)) (kfmRen (upRen (· + 1)) motiveLifted)
  let pUnitEqVar := mkEqSym .one (.var 0) (.ax (.d1One (.var 0)))
  let leftBranch := .eqE motiveOneL pUnitEqVar (kproofRen (· + 1) id pFF)
  let motiveOneR := kfmSubst0 (.inr .one .one (.var 0)) (kfmRen (upRen (· + 1)) motiveLifted)
  let rightBranch := .eqE motiveOneR pUnitEqVar (kproofRen (· + 1) id pTT)
  mkSumCasesFast .one .one scrut motive leftBranch rightBranch

private def mkN1IndFast (u : KTm) (phi : KFm) (pBase pStepBody : KProof) : KProof :=
  let indAx := KAxiom.subInd .intuitionistic tyN1 u phi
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
  let leftBranch := KProof.impI eqGuardL (.eqE phiMotiveG2 zeroEqX pBaseG2)

  let eqGuardR := KFm.eq unfN1 (.out (.var 1)) (.inr .one tyN1 (.var 0))
  let yG2 := KTm.var 0
  let inrY := KTm.inr .one tyN1 yG2
  let s3rAx := KProof.ax (.s3R .one yG2 yG2)
  let ySubRefl := (mkSubReflOfTy tyN1 yG2).getD .topI
  let ySubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot ySubRefl)
  let ySubOut := KProof.eqE (.sub tyN1 unfN1 (ktmShift yG2) (.var 0))
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0)) ySubInr
  let ihInstY := KProof.impE (.forallE (.hyp 1) yG2) ySubOut
  let phiYG2r := kfmRen (fun i => if i == 0 then 0 else i + 1) phi
  let pStepG2r := kproofRen (fun i => if i == 0 then 0 else i + 1) (fun h => if h == 0 then 0 else h + 3) pStepBody
  let phiSuccY := KProof.impE (.impI phiYG2r pStepG2r) ihInstY
  let inrEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) inrY
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0))
  let succEqX := mkEqTrans tyN1 (ktmSucc yG2) inrEqOut (.ax (.d4Eta (.var 1)))
  let rightBranch := KProof.impI eqGuardR (.eqE phiMotiveG2 succEqX phiSuccY)

  let casesPrf := mkSumCasesFast .one tyN1 outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := KProof.impE casesPrf (.eqI outX)
  let ihFm := indHypAnte .intuitionistic tyN1 phi
  let bndFm := KFm.sub tyN1 tyN1 (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI tyN1 (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax indAx) stepPrf
  let subReflU := (mkSubReflOfTy tyN1 u).getD .topI
  .impE (.forallE allSubPhi u) subReflU

private def mkMapTwoId (alphas : List Ty) (bs : List KTm) (tm : KTm) : KProof :=
  let liftedBs := ktmRenList (upRen Nat.succ) bs
  let motive := KFm.eq tyTwo (.map tyTwo alphas (.var 0) liftedBs) (.var 0)
  let pFF :=
    let q1 := KProof.ax (.d5SumL .one .one alphas bs .unit)
    let q2 := mkCong tyTwo (.inl .one .one (.var 0)) (.map .one alphas .unit bs) (.ax (.d5One alphas bs))
    mkEqTrans tyTwo (.map tyTwo alphas ktmFF bs) q1 q2
  let pTT :=
    let q1 := KProof.ax (.d5SumR .one .one alphas bs .unit)
    let q2 := mkCong tyTwo (.inr .one .one (.var 0)) (.map .one alphas .unit bs) (.ax (.d5One alphas bs))
    mkEqTrans tyTwo (.map tyTwo alphas ktmTT bs) q1 q2
  mkTwoCasesFast tm motive pFF pTT

private def mkMapN1Id (alphas : List Ty) (bs : List KTm) (tm : KTm) : KProof :=
  let bs1 := ktmRenList (upRen Nat.succ) bs
  let phi := KFm.eq tyN1 (.map tyN1 alphas (.var 0) bs1) (.var 0)
  let oAlphas := tyN1 :: alphas
  let pBase : KProof :=
    let recMap0 := KTm.map tyN1 alphas (.var 0) bs1
    let oBs0 := recMap0 :: bs
    let q1 := KProof.ax (.d5Mu fN1 alphas bs (.inl .one tyN1 .unit))
    let q2 := mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 oAlphas (.inl .one tyN1 .unit) oBs0)
      (.ax (.d5SumL .one (.var 0) oAlphas oBs0 .unit))
    let q3 := mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) (.map .one oAlphas .unit oBs0)
      (.ax (.d5One oAlphas oBs0))
    mkEqChain tyN1 (.map tyN1 alphas ktmZeroN1 bs) [q1, q2, q3]
  let pSucc : KProof :=
    let k := KTm.var 0
    let bs2 := ktmRenList (upRen Nat.succ) bs1
    let recMap1 := KTm.map tyN1 alphas (.var 0) bs2
    let oBs1 := recMap1 :: bs1
    let q1 := KProof.ax (.d5Mu fN1 alphas bs1 (.inr .one tyN1 k))
    let q2 := mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 oAlphas (.inr .one tyN1 k) oBs1)
      (.ax (.d5SumR .one (.var 0) oAlphas oBs1 k))
    let q3 := mkCong tyN1 (ktmSucc (.var 0)) (.map (.var 0) oAlphas k oBs1)
      (.ax (.d5Var oAlphas oBs1 0 k))
    let q4 := mkCong tyN1 (ktmSucc (.var 0)) (.map tyN1 alphas k bs1) (.hyp 0)
    mkEqChain tyN1 (.map tyN1 alphas (ktmSucc k) bs1) [q1, q2, q3, q4]
  mkN1IndFast tm phi pBase pSucc

private def mkClosedMapIdWith (pN1 pTwo : KTm → KProof) :
    Ty → List Ty → List KTm → KTm → KProof
  | .sum .one .one, _, _, tm => pTwo tm
  | .mu _, _, _, tm => pN1 tm
  | .prod s1 s2, alphas, bs, tm =>
      let liftedBs := ktmRenList (upRen Nat.succ) bs
      let pEta := KProof.ax (.d2Eta tm)
      let p1 := mkCong (.prod s1 s2) (.map (.prod s1 s2) alphas (.var 0) liftedBs) tm pEta
      let p2 := KProof.ax (.d5Prod s1 s2 alphas bs (.fst tm) (.snd tm))
      let pId1 := mkClosedMapIdWith pN1 pTwo s1 alphas bs (.fst tm)
      let pId2 := mkClosedMapIdWith pN1 pTwo s2 alphas bs (.snd tm)
      let p3 := mkCong (.prod s1 s2) (.pair (.var 0) (ktmShift (.map s2 alphas (.snd tm) bs))) (.map s1 alphas (.fst tm) bs) pId1
      let p4 := mkCong (.prod s1 s2) (.pair (ktmShift (.fst tm)) (.var 0)) (.map s2 alphas (.snd tm) bs) pId2
      let p5 := mkEqSym (.prod s1 s2) tm pEta
      mkEqChain (.prod s1 s2) (.map (.prod s1 s2) alphas tm bs) [p1, p2, p3, p4, p5]
  | _, _, _, tm => .eqI tm

private def mkIterListNilEq (elemTy sig : Ty) (branchNil branchCons bound : KTm)
    (pBound : KProof) : KProof :=
  let step := KTm.case (.var 0) branchNil branchCons
  let prodIn := Ty.prod elemTy (tyList elemTy)
  let prodOut := Ty.prod elemTy sig
  let sumOut := Ty.sum .one prodOut
  let vNil := KTm.inl .one prodIn .unit
  let iterBr := KTm.iter (fList elemTy) sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  let alphas := [tyList elemTy]
  let bs := [iterBr]
  let mapped := KTm.map (fList elemTy) alphas vNil bs
  let pMap1 := KProof.ax (.d5SumL .one (.prod (tyShift elemTy) (.var 0)) alphas bs .unit)
  let pMap2 := mkCong sumOut (.inl .one prodOut (.var 0)) (.map .one alphas .unit bs) (.ax (.d5One alphas bs))
  let pMap := mkEqTrans sumOut mapped pMap1 pMap2
  let cand := iterStepCand (fList elemTy) sig vNil step bound
  let pSubst := mkCong sig step mapped pMap
  let inlOut := KTm.inl .one prodOut .unit
  let subSigma := upKtm (scons inlOut KTm.var)
  let brNil' := ktmSubst subSigma branchNil
  let brCons' := ktmSubst subSigma branchCons
  let pBeta := KProof.ax (.d3BetaL prodOut .unit brNil' brCons')
  let pCandEq := mkEqTrans sig cand pSubst pBeta
  let pCandBound := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))
    (mkEqSym sig cand pCandEq) pBound
  let pI1 := KProof.impE (.ax (.i1 (fList elemTy) sig vNil step bound)) pCandBound
  mkEqTrans sig (.iter (fList elemTy) sig (ktmNil elemTy) step bound) pI1 pCandEq

private def mkIterListConsCandBaseWith (elemTy sig : Ty) (h t branchNil branchCons bound : KTm)
    (pIdH : KProof) : KProof :=
  let step := KTm.case (.var 0) branchNil branchCons
  let prodIn := Ty.prod elemTy (tyList elemTy)
  let prodOut := Ty.prod elemTy sig
  let sumOut := Ty.sum .one prodOut
  let vCons := KTm.inr .one prodIn (.pair h t)
  let iterBr := KTm.iter (fList elemTy) sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  let recCall := KTm.iter (fList elemTy) sig t step bound
  let alphas := [tyList elemTy]
  let bs := [iterBr]
  let mapped := KTm.map (fList elemTy) alphas vCons bs
  let p1 := KProof.ax (.d5SumR .one (.prod (tyShift elemTy) (.var 0)) alphas bs (.pair h t))
  let p2 := KProof.ax (.d5Prod (tyShift elemTy) (.var 0) alphas bs h t)
  let pVarT := KProof.ax (.d5Var alphas bs 0 t)
  let pPair1 := mkCong prodOut (.pair (.var 0) (ktmShift (.map (.var 0) alphas t bs))) (.map elemTy alphas h bs) pIdH
  let pPair2 := mkCong prodOut (.pair (ktmShift h) (.var 0)) (.map (.var 0) alphas t bs) pVarT
  let pProdEq := mkEqChain prodOut (.map (.prod (tyShift elemTy) (.var 0)) alphas (.pair h t) bs) [p2, pPair1, pPair2]
  let pInrCong := mkCong sumOut (.inr .one prodOut (.var 0))
    (.map (.prod (tyShift elemTy) (.var 0)) alphas (.pair h t) bs) pProdEq
  let pMap := mkEqTrans sumOut mapped p1 pInrCong
  let cand := iterStepCand (fList elemTy) sig vCons step bound
  let pSubst := mkCong sig step mapped pMap
  let inrOut := KTm.inr .one prodOut (.pair h recCall)
  let subSigma := upKtm (scons inrOut KTm.var)
  let brNil' := ktmSubst subSigma branchNil
  let brCons' := ktmSubst subSigma branchCons
  let pBeta := KProof.ax (.d3BetaR .one (.pair h recCall) brNil' brCons')
  mkEqTrans sig cand pSubst pBeta

private def mkFinishIterCons (elemTy sig : Ty) (h t branchNil branchCons bound : KTm)
    (pCandToRhs pRhsBound : KProof) : KProof :=
  let step := KTm.case (.var 0) branchNil branchCons
  let prodIn := Ty.prod elemTy (tyList elemTy)
  let vCons := KTm.inr .one prodIn (.pair h t)
  let cand := iterStepCand (fList elemTy) sig vCons step bound
  let pCandBound := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))
    (mkEqSym sig cand pCandToRhs) pRhsBound
  let pI1 := KProof.impE (.ax (.i1 (fList elemTy) sig vCons step bound)) pCandBound
  mkEqTrans sig (.iter (fList elemTy) sig (ktmCons elemTy h t) step bound) pI1 pCandToRhs

-- ============================================================================
-- Part 1: N1 Arithmetic, Order, and Norm Lemmas
-- ============================================================================

private def v_le_succ : VerifiedLemma :=
  { item := ⟨[tyN1], .sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0)), Footprint.muIPV⟩
  , valid := ⟨rfl, rfl, n1_le_succ⟩ }

private def v_le_zero : VerifiedLemma :=
  { item := ⟨[tyN1], .sub tyN1 tyN1 ktmZeroN1 (.var 0), Footprint.muIPV⟩
  , valid := ⟨rfl, rfl, n1_le_zero⟩ }

private def v_succ_le_mono : VerifiedLemma :=
  { item := ⟨[tyN1, tyN1], .imp (.sub tyN1 tyN1 (.var 0) (.var 1))
                                (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))), Footprint.muIPV⟩
  , valid := ⟨rfl, rfl, n1_succ_le_mono⟩ }

-- deps: [0: v_le_succ]
private def v_le_add_l : VerifiedLemma :=
  let ctx := [tyN1, tyN1]
  let goal := KFm.sub tyN1 tyN1 (.var 1) (.add (.var 0) (.var 1))
  let prf : KProof :=
    let m := KTm.var 0
    let nShifted := KTm.var 2
    let phi := KFm.sub tyN1 tyN1 nShifted (.add (.var 0) nShifted)
    let pBase : KProof :=
      let pRefl := (mkSubReflOfTy tyN1 (.var 1)).getD .topI
      let pEq := mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (.ax (.n1AddZero (.var 1)))
      .eqE (.sub tyN1 tyN1 (.var 2) (.var 0)) pEq pRefl
    let pSucc : KProof :=
      let k := KTm.var 0
      let nS := KTm.var 2
      let pStep := mkLeTrans nS (.add k nS) (ktmSucc (.add k nS)) (.hyp 0) (.lemma 0 [.add k nS])
      let pEq := mkEqSym tyN1 (.add (ktmSucc k) nS) (.ax (.n1AddSucc k nS))
      .eqE (.sub tyN1 tyN1 (.var 3) (.var 0)) pEq pStep
    (mkN1Ind m phi pBase pSucc).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_succ] ctx goal Footprint.muIPV prf rfl }

private def v_succ_inj : VerifiedLemma :=
  let ctx := [tyN1, tyN1]
  let goal := KFm.imp (.eq tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))) (.eq tyN1 (.var 0) (.var 1))
  let mkPredSucc := fun (x : KTm) =>
    let pOut := KProof.ax (.d4Beta fN1 (.inr .one tyN1 x))
    let pCong := mkCong tyN1 (.case (.var 0) ktmZeroN1 (.var 0)) (.out (ktmSucc x)) pOut
    let pBeta := KProof.ax (.d3BetaR .one x ktmZeroN1 (.var 0))
    mkEqTrans tyN1 (_n1Pred (ktmSucc x)) pCong pBeta
  let prf : KProof :=
    let m := KTm.var 0
    let n := KTm.var 1
    .impI (.eq tyN1 (ktmSucc m) (ktmSucc n)) (
      let p1 := mkEqSym tyN1 (_n1Pred (ktmSucc m)) (mkPredSucc m)
      let p2 := mkCong tyN1 (_n1Pred (.var 0)) (ktmSucc m) (.hyp 0)
      let p3 := mkPredSucc n
      mkEqChain tyN1 m [p1, p2, p3]
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_succ_inj, 1: v_le_succ]
private def v_succ_le_cancel : VerifiedLemma :=
  let ctx := [tyN1, tyN1]
  let goal := KFm.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))) (.sub tyN1 tyN1 (.var 0) (.var 1))
  let prf : KProof :=
    let m := KTm.var 0
    let n := KTm.var 1
    let g := KFm.sub tyN1 tyN1 m n
    .impI (.sub tyN1 tyN1 (ktmSucc m) (ktmSucc n)) (
      let s4 := KProof.ax (.s4 fN1 (ktmSucc m) (.inr .one tyN1 n))
      let hOr1 := KProof.impE (.andE1 s4) (.hyp 0)
      let brEq :=
        let pEqMN := KProof.impE (.lemma 0 [m, n]) (.hyp 0)
        let pReflM := (mkSubReflOfTy tyN1 m).getD .topI
        KProof.eqE (.sub tyN1 tyN1 (.var 1) (.var 0)) pEqMN pReflM
      let s3r := KProof.ax (.s3R .one (ktmSucc m) n)
      let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0)
      let brSub := KProof.orE hOr2
        (.botE g (.hyp 0))
        (mkLeTrans m (ktmSucc m) n (.lemma 1 [m]) (.hyp 0))
      .orE hOr1 brEq brSub
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_succ_inj, v_le_succ] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_succ_le_cancel]
private def v_not_succ_le_self : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := kfmNot (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 0))
  let prf : KProof :=
    let n := KTm.var 0
    let phi := kfmNot (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 0))
    let pBase : KProof :=
      let z := ktmZeroN1
      let sz := ktmSucc z
      let unf := unfoldMu fN1
      .impI (.sub tyN1 tyN1 sz z) (
        let s4 := KProof.ax (.s4 fN1 sz (.inl .one tyN1 .unit))
        let hOr1 := KProof.impE (.andE1 s4) (.hyp 0)
        let brEq :=
          let pOutCong := mkCong unf (.out (.var 0)) sz (.hyp 0)
          let pOutSZ := KProof.ax (.d4Beta fN1 (.inr .one tyN1 z))
          let pOutZ := KProof.ax (.d4Beta fN1 (.inl .one tyN1 .unit))
          let pInlEqInr := mkEqChain unf (.inl .one tyN1 .unit)
            [mkEqSym unf (.out z) pOutZ, mkEqSym unf (.out sz) pOutCong, pOutSZ]
          KProof.impE (.ax (.d3Disj .unit z)) pInlEqInr
        let s3l := KProof.ax (.s3L tyN1 sz .unit)
        let hOr2 := KProof.impE (.andE1 s3l) (.hyp 0)
        let brSub := KProof.orE hOr2 (.hyp 0) (.impE (.andE1 (.ax (.s1 sz))) (.hyp 0))
        .orE hOr1 brEq brSub
      )
    let pSucc : KProof :=
      let k := KTm.var 0
      .impI (.sub tyN1 tyN1 (ktmSucc (ktmSucc k)) (ktmSucc k)) (
        let pCancel := KProof.impE (.lemma 0 [ktmSucc k, k]) (.hyp 0)
        .impE (.hyp 1) pCancel
      )
    (mkN1Ind n phi pBase pSucc).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_succ_le_cancel] ctx goal Footprint.muIPV prf rfl }

private def v_norm_zero_n1 : VerifiedLemma :=
  let ctx : Ctx := []
  let goal := KFm.eq tyN1 (.norm ktmZeroN1) (ktmNat 3)
  let prf : KProof :=
    let inlU := KTm.inl .one tyN1 .unit
    let p1 := KProof.ax (.n2In fN1 inlU)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inlU) (.ax (.n2Inl tyN1 .unit))
    let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm .unit) (.ax .n2Unit)
    mkEqChain tyN1 (.norm ktmZeroN1) [p1, p2, p3]
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

private def v_norm_succ_n1 : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := KFm.eq tyN1 (.norm (ktmSucc (.var 0))) (ktmSucc (ktmSucc (.norm (.var 0))))
  let prf : KProof :=
    let n := KTm.var 0
    let inrN := KTm.inr .one tyN1 n
    let p1 := KProof.ax (.n2In fN1 inrN)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inrN) (.ax (.n2Inr .one n))
    mkEqTrans tyN1 (.norm (ktmSucc n)) p1 p2
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_norm_zero_n1, 1: v_le_succ, 2: v_norm_succ_n1]
private def v_three_le_norm_n1 : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := KFm.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0))
  let prf : KProof :=
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0))
    let pBase : KProof :=
      let pRefl3 := (mkSubReflOfTy tyN1 (ktmNat 3)).getD .topI
      let pEq := mkEqSym tyN1 (.norm ktmZeroN1) (.lemma 0 [])
      .eqE (.sub tyN1 tyN1 (ktmNat 3) (.var 0)) pEq pRefl3
    let pSucc : KProof :=
      let k := KTm.var 0
      let nk := KTm.norm k
      let pStep := mkLeChain (ktmNat 3) (.hyp 0)
        [(nk, ktmSucc nk, .lemma 1 [nk]),
         (ktmSucc nk, ktmSucc (ktmSucc nk), .lemma 1 [ktmSucc nk])]
      let pEq := mkEqSym tyN1 (.norm (ktmSucc k)) (.lemma 2 [k])
      .eqE (.sub tyN1 tyN1 (ktmNat 3) (.var 0)) pEq pStep
    (mkN1Ind n phi pBase pSucc).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_zero_n1, v_le_succ, v_norm_succ_n1] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_le_zero, 1: v_succ_le_mono, 2: v_le_succ, 3: v_norm_succ_n1]
private def v_n1_le_norm_self : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := KFm.sub tyN1 tyN1 (.var 0) (.norm (.var 0))
  let prf : KProof :=
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 (.var 0) (.norm (.var 0))
    let pBase : KProof := .lemma 0 [.norm ktmZeroN1]
    let pSucc : KProof :=
      let k := KTm.var 0
      let nk := KTm.norm k
      let p1 := KProof.impE (.lemma 1 [k, nk]) (.hyp 0)
      let p2 := mkLeTrans (ktmSucc k) (ktmSucc nk) (ktmSucc (ktmSucc nk)) p1 (.lemma 2 [ktmSucc nk])
      let pEq := mkEqSym tyN1 (.norm (ktmSucc k)) (.lemma 3 [k])
      .eqE (.sub tyN1 tyN1 (ktmSucc (.var 1)) (.var 0)) pEq p2
    (mkN1Ind n phi pBase pSucc).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_zero, v_succ_le_mono, v_le_succ, v_norm_succ_n1] ctx goal Footprint.muIPV prf rfl }

private def v_norm_two : VerifiedLemma :=
  let ctx := [tyTwo]
  let goal := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
  let prf : KProof :=
    let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
    let pFF := mkEqTrans tyN1 (.norm ktmFF) (.ax (.n2Inl .one .unit))
      (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit))
    let pTT := mkEqTrans tyN1 (.norm ktmTT) (.ax (.n2Inr .one .unit))
      (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit))
    mkTwoCases (.var 0) motive pFF pTT
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_norm_two]
private def v_norm_two_le_tt : VerifiedLemma :=
  let ctx := [tyTwo]
  let goal := KFm.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT)
  let prf : KProof :=
    let b := KTm.var 0
    let pEq := mkEqTrans tyN1 (.norm b) (.lemma 0 [b])
      (mkEqSym tyN1 (.norm ktmTT) (.lemma 0 [ktmTT]))
    let pRefl := (mkSubReflOfTy tyN1 (.norm b)).getD .topI
    .eqE (.sub tyN1 tyN1 (ktmShift (.norm b)) (.var 0)) pEq pRefl
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_two] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_le_add_l, 1: v_le_succ]
private def mkTailLeConsProof (elemTy : Ty) : KProof :=
  let h := KTm.var 0
  let t := KTm.var 1
  let s1 := KTm.add (.norm h) (.norm t)
  let p0 := KProof.lemma 0 [.norm h, .norm t]
  let pChain := mkLeChain (.norm t) p0
    [(s1, ktmSucc s1, .lemma 1 [s1]),
     (ktmSucc s1, ktmSucc (ktmSucc s1), .lemma 1 [ktmSucc s1]),
     (ktmSucc (ktmSucc s1), ktmSucc (ktmSucc (ktmSucc s1)), .lemma 1 [ktmSucc (ktmSucc s1)])]
  let pEq := mkEqSym tyN1 (.norm (ktmCons elemTy h t)) (mkNormConsEq elemTy h t)
  .eqE (.sub tyN1 tyN1 (ktmShift (.norm t)) (.var 0)) pEq pChain

private def v_tail_le_cons_two : VerifiedLemma :=
  let ctx := [tyTwo, tyW2]
  let goal := KFm.sub tyN1 tyN1 (.norm (.var 1)) (.norm (ktmCons tyTwo (.var 0) (.var 1)))
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_add_l, v_le_succ] ctx goal Footprint.muIPV (mkTailLeConsProof tyTwo) rfl }

private def v_tail_le_cons_coin : VerifiedLemma :=
  let ctx := [tyCoin2, tyPCPVerifier]
  let goal := KFm.sub tyN1 tyN1 (.norm (.var 1)) (.norm (ktmCons tyCoin2 (.var 0) (.var 1)))
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_add_l, v_le_succ] ctx goal Footprint.muIPV (mkTailLeConsProof tyCoin2) rfl }

-- deps: [0: v_le_add_l, 1: v_succ_le_mono, 2: v_le_succ]
private def mkSucc2LeConsProof (elemTy : Ty) : KProof :=
  let x := KTm.var 0
  let h := KTm.var 1
  let t := KTm.var 2
  let sumHT := KTm.add (.norm h) (.norm t)
  .impI (.sub tyN1 tyN1 x (.norm t)) (
    let pXLeSum := mkLeTrans x (.norm t) sumHT (.hyp 0) (.lemma 0 [.norm h, .norm t])
    let pS1 := KProof.impE (.lemma 1 [x, sumHT]) pXLeSum
    let pS2 := KProof.impE (.lemma 1 [ktmSucc x, ktmSucc sumHT]) pS1
    let pS3 := mkLeTrans (ktmSucc (ktmSucc x)) (ktmSucc (ktmSucc sumHT)) (ktmSucc (ktmSucc (ktmSucc sumHT)))
      pS2 (.lemma 2 [ktmSucc (ktmSucc sumHT)])
    let pEq := mkEqSym tyN1 (.norm (ktmCons elemTy h t)) (mkNormConsEq elemTy h t)
    .eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc (ktmSucc x))) (.var 0)) pEq pS3
  )

private def v_succ2_le_cons_two : VerifiedLemma :=
  let ctx := [tyN1, tyTwo, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.var 0) (.norm (.var 2)))
                      (.sub tyN1 tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm (ktmCons tyTwo (.var 1) (.var 2))))
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_add_l, v_succ_le_mono, v_le_succ] ctx goal Footprint.muIPV (mkSucc2LeConsProof tyTwo) rfl }

private def v_succ2_le_cons_coin : VerifiedLemma :=
  let ctx := [tyN1, tyCoin2, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.var 0) (.norm (.var 2)))
                      (.sub tyN1 tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm (ktmCons tyCoin2 (.var 1) (.var 2))))
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_add_l, v_succ_le_mono, v_le_succ] ctx goal Footprint.muIPV (mkSucc2LeConsProof tyCoin2) rfl }

-- deps: [0: v_le_add_l, 1: v_succ_le_mono]
private def v_two_add_le_norm_coin : VerifiedLemma :=
  let ctx := [tyCoin2, tyN1]
  let goal := KFm.sub tyN1 tyN1 (ktmSucc (ktmSucc (.var 1))) (.add (.norm (.var 0)) (.var 1))
  let prf : KProof :=
    let c := KTm.var 0
    let m := KTm.var 1
    let fc := KTm.fst c
    let sc := KTm.snd c
    let ffc := KTm.fst fc
    let sfc := KTm.snd fc
    let a := KTm.add (.norm ffc) (.norm sfc)
    let b := KTm.norm sc
    let pEtaC := KProof.ax (.d2Eta c)
    let pNormC1 := mkEqTrans tyN1 (.norm c) (mkCong tyN1 (.norm (.var 0)) c pEtaC) (.ax (.n2Pair fc sc))
    let pEtaFC := KProof.ax (.d2Eta fc)
    let pNormFC := mkEqTrans tyN1 (.norm fc) (mkCong tyN1 (.norm (.var 0)) fc pEtaFC) (.ax (.n2Pair ffc sfc))
    let pAddFC := mkEqTrans tyN1 (.add (.norm fc) b)
      (mkCong tyN1 (.add (.var 0) (ktmShift b)) (.norm fc) pNormFC) (.ax (.n1AddSucc a b))
    let pNormC := mkEqTrans tyN1 (.norm c) pNormC1
      (mkCong tyN1 (ktmSucc (.var 0)) (.add (.norm fc) b) pAddFC)
    let ab := KTm.add a b
    let pAddM1 := mkCong tyN1 (.add (.var 0) (ktmShift m)) (.norm c) pNormC
    let pAddM2 := KProof.ax (.n1AddSucc (ktmSucc ab) m)
    let pAddM3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmSucc ab) m) (.ax (.n1AddSucc ab m))
    let pNormCAddM := mkEqChain tyN1 (.add (.norm c) m) [pAddM1, pAddM2, pAddM3]
    let pLe0 := KProof.lemma 0 [ab, m]
    let pLe1 := KProof.impE (.lemma 1 [m, .add ab m]) pLe0
    let pLe2 := KProof.impE (.lemma 1 [ktmSucc m, ktmSucc (.add ab m)]) pLe1
    .eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc (ktmSucc m))) (.var 0))
      (mkEqSym tyN1 (.add (.norm c) m) pNormCAddM) pLe2
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_add_l, v_succ_le_mono] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_norm_two, 1: v_succ_le_mono, 2: v_two_add_le_norm_coin]
private def v_ext_rhs_le_cons : VerifiedLemma :=
  let ctx := [tyW2, tyCoin2, tyPCPVerifier, tyW2]
  let pi := KTm.var 0
  let c := KTm.var 1
  let v := KTm.var 2
  let recTm := KTm.var 3
  let b := _evalCoin pi c
  let rhs := ktmCons tyTwo b recTm
  let consCV := ktmCons tyCoin2 c v
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm recTm) (.norm v))
                      (.sub tyN1 tyN1 (.norm rhs) (.norm consCV))
  let mkSM := fun (x y : KTm) (p : KProof) => KProof.impE (.lemma 1 [x, y]) p
  let prf : KProof :=
    let nRec := KTm.norm recTm
    .impI (.sub tyN1 tyN1 nRec (.norm v)) (
      let pN1 := mkNormConsEq tyTwo b recTm
      let pAdd1 := mkCong tyN1 (.add (.var 0) (ktmShift nRec)) (.norm b) (.lemma 0 [b])
      let pAdd2 := KProof.ax (.n1AddSucc (ktmNat 1) nRec)
      let pAdd3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat 1) nRec) (.ax (.n1AddSucc ktmZeroN1 nRec))
      let pAdd4 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.add ktmZeroN1 nRec) (.ax (.n1AddZero nRec))
      let pBAddRec := mkEqChain tyN1 (.add (.norm b) nRec) [pAdd1, pAdd2, pAdd3, pAdd4]
      let pNormRhs := mkEqTrans tyN1 (.norm rhs) pN1
        (mkCong tyN1 (ktmSucc (ktmSucc (ktmSucc (.var 0)))) (.add (.norm b) nRec) pBAddRec)
      let pLe2 := mkSM (ktmSucc nRec) (ktmSucc (.norm v)) (mkSM nRec (.norm v) (.hyp 0))
      let pLeCV := mkLeTrans (ktmSucc (ktmSucc nRec)) (ktmSucc (ktmSucc (.norm v))) (.add (.norm c) (.norm v))
        pLe2 (.lemma 2 [c, .norm v])
      let s2 := ktmSucc (ktmSucc nRec)
      let sumCV := KTm.add (.norm c) (.norm v)
      let pLe5 := mkSM (ktmSucc (ktmSucc s2)) (ktmSucc (ktmSucc sumCV))
        (mkSM (ktmSucc s2) (ktmSucc sumCV) (mkSM s2 sumCV pLeCV))
      let pLeCons := KProof.eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc (ktmSucc (ktmSucc s2)))) (.var 0))
        (mkEqSym tyN1 (.norm consCV) (mkNormConsEq tyCoin2 c v)) pLe5
      .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consCV)))
        (mkEqSym tyN1 (.norm rhs) pNormRhs) pLeCons
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_two, v_succ_le_mono, v_two_add_le_norm_coin] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_le_succ, 1: v_norm_succ_n1]
private def v_cnt_rhs_le_succ2 : VerifiedLemma :=
  let ctx := [tyTwo, tyN1]
  let b := KTm.var 0
  let recTm := KTm.var 1
  let nRec := KTm.norm recTm
  let s2 := ktmSucc (ktmSucc nRec)
  let goal := KFm.sub tyN1 tyN1
    (.norm (.case b (ktmShift recTm) (ktmSucc (ktmShift recTm))))
    s2
  let prf : KProof :=
    let motive := KFm.sub tyN1 tyN1
      (.norm (.case (.var 0) (ktmShift (ktmShift recTm)) (ktmSucc (ktmShift (ktmShift recTm)))))
      (ktmShift s2)
    let pFF :=
      let pBeta := KProof.ax (.d3BetaL .one .unit (ktmShift recTm) (ktmSucc (ktmShift recTm)))
      let pNorm := mkCong tyN1 (.norm (.var 0))
        (.case ktmFF (ktmShift recTm) (ktmSucc (ktmShift recTm))) pBeta
      let pLe := mkLeTrans nRec (ktmSucc nRec) s2 (.lemma 0 [nRec]) (.lemma 0 [ktmSucc nRec])
      KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift s2))
        (mkEqSym tyN1 (.norm (.case ktmFF (ktmShift recTm) (ktmSucc (ktmShift recTm)))) pNorm) pLe
    let pTT :=
      let pBeta := KProof.ax (.d3BetaR .one .unit (ktmShift recTm) (ktmSucc (ktmShift recTm)))
      let pNorm := mkEqTrans tyN1
        (.norm (.case ktmTT (ktmShift recTm) (ktmSucc (ktmShift recTm))))
        (mkCong tyN1 (.norm (.var 0)) (.case ktmTT (ktmShift recTm) (ktmSucc (ktmShift recTm))) pBeta)
        (.lemma 1 [recTm])
      let pRefl := (mkSubReflOfTy tyN1 s2).getD .topI
      KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift s2))
        (mkEqSym tyN1 (.norm (.case ktmTT (ktmShift recTm) (ktmSucc (ktmShift recTm)))) pNorm) pRefl
    mkTwoCases b motive pFF pTT
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_le_succ, v_norm_succ_n1] ctx goal Footprint.muIPV prf rfl }

-- ============================================================================
-- Part 2: check_transcript Equations
-- ============================================================================

private def _chkBrNil : KTm := ktmTT
private def _chkBrCons : KTm := _band (.fst (.var 0)) (.snd (.var 0))
private def _chkStep : KTm := .case (.var 0) _chkBrNil _chkBrCons
private def _chkIterBr : KTm := .iter (fList tyTwo) tyTwo (.var 0) (ktmRen (upRen Nat.succ) _chkStep) ktmTT

private def v_check_nil : VerifiedLemma :=
  let ctx : Ctx := []
  let goal := KFm.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT
  let prf := mkIterListNilEq tyTwo tyTwo _chkBrNil _chkBrCons ktmTT
    ((mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_norm_two_le_tt]
private def v_check_cons : VerifiedLemma :=
  let ctx := [tyTwo, tyW2]
  let goal := KFm.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1)))
                           (_band (.var 0) (check_transcript (.var 1)))
  let prf : KProof :=
    let b := KTm.var 0
    let r := KTm.var 1
    let recTm := check_transcript r
    let pr := KTm.pair b recTm
    let pIdB := mkMapTwoId [tyW2] [_chkIterBr] b
    let pBase := mkIterListConsCandBaseWith tyTwo tyTwo b r _chkBrNil _chkBrCons ktmTT pIdB
    let pFst := mkCong tyTwo (.case (.var 0) ktmFF (.snd (ktmShift (ktmShift pr)))) (.fst pr)
      (.ax (.d2Fst b recTm))
    let pSnd := mkCong tyTwo (.case (ktmShift b) ktmFF (.var 1)) (.snd pr)
      (.ax (.d2Snd b recTm))
    let prodIn := Ty.prod tyTwo tyW2
    let cand := iterStepCand (fList tyTwo) tyTwo (.inr .one prodIn (.pair b r)) _chkStep ktmTT
    let pCandToRhs := mkEqChain tyTwo cand [pBase, pFst, pSnd]
    let pBound := KProof.lemma 0 [_band b recTm]
    mkFinishIterCons tyTwo tyTwo b r _chkBrNil _chkBrCons ktmTT pCandToRhs pBound
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_two_le_tt] ctx goal Footprint.muIPV prf rfl }

-- ============================================================================
-- Part 3: coin_count Equations
-- ============================================================================

private def _lenBrNil : KTm := ktmZeroN1
private def _lenBrCons : KTm := ktmSucc (.snd (.var 0))
private def _lenStep : KTm := .case (.var 0) _lenBrNil _lenBrCons
private def _ccIterBr (cap : KTm) : KTm :=
  .iter (fList tyCoin2) tyN1 (.var 0) (ktmRen (upRen Nat.succ) _lenStep) (ktmShift cap)

-- deps: [0: v_norm_zero_n1, 1: v_three_le_norm_n1]
private def v_cc_at_nil : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := KFm.eq tyN1 (coin_count_at (.var 0) (ktmNil tyCoin2)) ktmZeroN1
  let prf : KProof :=
    let cap := KTm.var 0
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma 0 []))
      (.lemma 1 [cap])
    mkIterListNilEq tyCoin2 tyN1 _lenBrNil _lenBrCons cap pBound
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_zero_n1, v_three_le_norm_n1] ctx goal Footprint.muIPV prf rfl }

private def v_cc_map_two : VerifiedLemma :=
  let ctx := [tyN1, tyTwo]
  let goal := KFm.eq tyTwo (.map tyTwo [tyPCPVerifier] (.var 1) [_ccIterBr (.var 0)]) (.var 1)
  let prf := mkMapTwoId [tyPCPVerifier] [_ccIterBr (.var 0)] (.var 1)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

private def v_cc_map_n1 : VerifiedLemma :=
  let ctx := [tyN1, tyN1]
  let goal := KFm.eq tyN1 (.map tyN1 [tyPCPVerifier] (.var 1) [_ccIterBr (.var 0)]) (.var 1)
  let prf := mkMapN1Id [tyPCPVerifier] [_ccIterBr (.var 0)] (.var 1)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_cc_map_n1, 1: v_cc_map_two]
private def v_cc_cand_eq : VerifiedLemma :=
  let ctx := [tyN1, tyCoin2, tyPCPVerifier]
  let goal := KFm.eq tyN1
    (iterStepCand (fList tyCoin2) tyN1
      (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair (.var 1) (.var 2)))
      _lenStep (.var 0))
    (ktmSucc (coin_count_at (.var 0) (.var 2)))
  let prf : KProof :=
    let cap := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let recTm := coin_count_at cap v
    let pr := KTm.pair c recTm
    let pIdC := mkClosedMapIdWith
      (fun n => .lemma 0 [cap, n])
      (fun b => .lemma 1 [cap, b])
      tyCoin2 [tyPCPVerifier] [_ccIterBr cap] c
    let pBase := mkIterListConsCandBaseWith tyCoin2 tyN1 c v _lenBrNil _lenBrCons cap pIdC
    let pSnd := mkCong tyN1 (ktmSucc (.var 0)) (.snd pr) (.ax (.d2Snd c recTm))
    let cand := iterStepCand (fList tyCoin2) tyN1 (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair c v)) _lenStep cap
    mkEqTrans tyN1 cand pBase pSnd
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cc_map_n1, v_cc_map_two] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_cc_at_nil, 1: v_norm_zero_n1, 2: v_tail_le_cons_coin, 3: v_succ2_le_cons_coin,
--        4: v_norm_succ_n1, 5: v_n1_le_norm_self, 6: v_cc_cand_eq]
private def v_cc_norm_le : VerifiedLemma :=
  let ctx := [tyN1, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
                      (.sub tyN1 tyN1 (.norm (coin_count_at (.var 0) (.var 1))) (.norm (.var 1)))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (coin_count_at (.var 1) (.var 0))) (.norm (.var 0)))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      let cap := KTm.var 0
      .impI (.sub tyN1 tyN1 (.norm nilV) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (coin_count_at cap nilV) (.lemma 0 [cap])
        let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma 1 [])
          (mkEqSym tyN1 (.norm nilV) (mkNormNilEq3 tyCoin2))
        let pEq := mkEqTrans tyN1 (.norm (coin_count_at cap nilV)) pEq1 pEq2
        let pRefl := (mkSubReflOfTy tyN1 (.norm nilV)).getD .topI
        .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm nilV)))
          (mkEqSym tyN1 (.norm (coin_count_at cap nilV)) pEq) pRefl
      )
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap := KTm.var 2
      let consHT := ktmCons tyCoin2 h t
      let recTm := coin_count_at cap t
      let rhs := ktmSucc recTm
      .impI (.sub tyN1 tyN1 (.norm consHT) cap) (
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (.lemma 2 [h, t]) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pSucc2LeCons := KProof.impE (.lemma 3 [.norm recTm, h, t]) pRecLeT
        let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (.norm rhs) (.lemma 4 [recTm])) pSucc2LeCons
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma 5 [cap])]
        let pUnf := mkFinishIterCons tyCoin2 tyN1 h t _lenBrNil _lenBrCons cap
          (.lemma 6 [cap, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (coin_count_at cap consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyCoin2 (.var 1) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cc_at_nil, v_norm_zero_n1, v_tail_le_cons_coin, v_succ2_le_cons_coin,
                          v_norm_succ_n1, v_n1_le_norm_self, v_cc_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_tail_le_cons_coin, 1: v_cc_norm_le, 2: v_succ2_le_cons_coin,
--        3: v_norm_succ_n1, 4: v_n1_le_norm_self, 5: v_cc_cand_eq]
private def v_cc_at_cons : VerifiedLemma :=
  let ctx := [tyN1, tyCoin2, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 1) (.var 2))) (.var 0))
                      (.eq tyN1 (coin_count_at (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))
                                (ktmSucc (coin_count_at (.var 0) (.var 2))))
  let prf : KProof :=
    let cap := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let consCV := ktmCons tyCoin2 c v
    let recTm := coin_count_at cap v
    let rhs := ktmSucc recTm
    .impI (.sub tyN1 tyN1 (.norm consCV) cap) (
      let pVLeCap := mkLeTrans (.norm v) (.norm consCV) cap (.lemma 0 [c, v]) (.hyp 0)
      let pRecLeV := KProof.impE (.lemma 1 [cap, v]) pVLeCap
      let pSucc2LeCons := KProof.impE (.lemma 2 [.norm recTm, c, v]) pRecLeV
      let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consCV)))
        (mkEqSym tyN1 (.norm rhs) (.lemma 3 [recTm])) pSucc2LeCons
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consCV, cap, .hyp 0), (cap, .norm cap, .lemma 4 [cap])]
      mkFinishIterCons tyCoin2 tyN1 c v _lenBrNil _lenBrCons cap
        (.lemma 5 [cap, c, v]) pRhsLeNormCap
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_tail_le_cons_coin, v_cc_norm_le, v_succ2_le_cons_coin,
                          v_norm_succ_n1, v_n1_le_norm_self, v_cc_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_cc_at_nil, 1: v_tail_le_cons_coin, 2: v_cc_at_cons]
private def v_cc_cap_inv : VerifiedLemma :=
  let ctx := [tyN1, tyN1, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
          (.eq tyN1 (coin_count_at (.var 0) (.var 2)) (coin_count_at (.var 1) (.var 2))))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (coin_count_at (.var 1) (.var 0)) (coin_count_at (.var 2) (.var 0))))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilV) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilV) (.var 1))
          (mkEqTrans tyN1 (coin_count_at (.var 0) nilV)
            (.lemma 0 [.var 0])
            (mkEqSym tyN1 (coin_count_at (.var 1) nilV) (.lemma 0 [.var 1]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let consHT := ktmCons tyCoin2 h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 (.lemma 1 [h, t]) (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 (.lemma 1 [h, t]) (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma 2 [cap1, h, t]) (.hyp 1)
          let pCong := mkCong tyN1 (ktmSucc (.var 0)) (coin_count_at cap1 t) pRecEq
          let pUnf2 := mkEqSym tyN1 (coin_count_at cap2 consHT) (.impE (.lemma 2 [cap2, h, t]) (.hyp 0))
          mkEqChain tyN1 (coin_count_at cap1 consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyCoin2 (.var 2) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cc_at_nil, v_tail_le_cons_coin, v_cc_at_cons] ctx goal Footprint.muIPV prf rfl }

private def v_cc_nil : VerifiedLemma :=
  let ctx : Ctx := []
  let goal := KFm.eq tyN1 (coin_count (ktmNil tyCoin2)) ktmZeroN1
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cc_at_nil] ctx goal Footprint.muIPV (.lemma 0 [.norm (ktmNil tyCoin2)]) rfl }

-- deps: [0: v_cc_at_cons, 1: v_cc_cap_inv, 2: v_tail_le_cons_coin]
private def v_cc_cons : VerifiedLemma :=
  let ctx := [tyCoin2, tyPCPVerifier]
  let goal := KFm.eq tyN1 (coin_count (ktmCons tyCoin2 (.var 0) (.var 1))) (ktmSucc (coin_count (.var 1)))
  let prf : KProof :=
    let c := KTm.var 0
    let v := KTm.var 1
    let consCV := ktmCons tyCoin2 c v
    let capCons := KTm.norm consCV
    let capV := KTm.norm v
    let pUnf := KProof.impE (.lemma 0 [capCons, c, v]) ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE (.impE (.lemma 1 [capCons, capV, v]) (.lemma 2 [c, v]))
      ((mkSubReflOfTy tyN1 capV).getD .topI)
    mkEqTrans tyN1 (coin_count consCV) pUnf (mkCong tyN1 (ktmSucc (.var 0)) (coin_count_at capCons v) pCapEq)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cc_at_cons, v_cc_cap_inv, v_tail_le_cons_coin] ctx goal Footprint.muIPV prf rfl }

-- ============================================================================
-- Part 4: extract_transcript Equations
-- ============================================================================

private def _extBrNil : KTm := ktmNil tyTwo
private def _extBrCons (pi : KTm) : KTm :=
  ktmCons tyTwo (_evalCoin (ktmShift (ktmShift pi)) (.fst (.var 0))) (.snd (.var 0))
private def _extStep (pi : KTm) : KTm := .case (.var 0) _extBrNil (_extBrCons pi)
private def _extIterBr (cap pi : KTm) : KTm :=
  .iter (fList tyCoin2) tyW2 (.var 0) (ktmRen (upRen Nat.succ) (_extStep pi)) (ktmShift cap)

-- deps: [0: v_three_le_norm_n1]
private def v_ext_at_nil : VerifiedLemma :=
  let ctx := [tyN1, tyW2]
  let goal := KFm.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil tyCoin2)) (ktmNil tyTwo)
  let prf : KProof :=
    let cap := KTm.var 0
    let pi := KTm.var 1
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm (ktmNil tyTwo)) (mkNormNilEq3 tyTwo))
      (.lemma 0 [cap])
    mkIterListNilEq tyCoin2 tyW2 _extBrNil (_extBrCons pi) cap pBound
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_three_le_norm_n1] ctx goal Footprint.muIPV prf rfl }

private def _listDropFlat (xsIdx : Nat) (k : KTm) : KTm :=
  .iter fN1 tyW2 k
    (.case (.var 0) (.var (xsIdx + 2)) (_listTail tyTwo (.var 0)))
    (.var xsIdx)

private def _w2NthFlat (piIdx : Nat) (idx : KTm) : KTm :=
  .case (.out (_listDropFlat piIdx idx)) ktmFF (.fst (.var 0))

private def _evalCoinBrFlat (piAtBr : Nat) : KTm :=
  let b1 := _w2NthFlat piAtBr (.fst (.fst (.fst (.var 0))))
  let b2s := _w2NthFlat (piAtBr + 1) (.snd (.fst (.fst (.var 1))))
  let tbl2 := KTm.snd (.fst (.var 2))
  .case b1
    (.case b2s (.fst (.fst tbl2)) (.snd (.fst tbl2)))
    (.case b2s (.fst (.snd tbl2)) (.snd (.snd tbl2)))

private def _extIterBrFlat (capIdx piIdx : Nat) : KTm :=
  .iter (fList tyCoin2) tyW2 (.var 0)
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalCoinBrFlat (piIdx + 3)) (.snd (.var 0))))
    (.var (capIdx + 1))

private example : ktmEqErased (_extIterBrFlat 0 1) (_extIterBr (.var 0) (.var 1)) = true := rfl

private def v_ext_map_two : VerifiedLemma :=
  let ctx := [tyN1, tyW2, tyTwo]
  let goal := KFm.eq tyTwo (.map tyTwo [tyPCPVerifier] (.var 2) [_extIterBrFlat 0 1]) (.var 2)
  let prf := mkMapTwoId [tyPCPVerifier] [_extIterBrFlat 0 1] (.var 2)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

private def v_ext_map_n1 : VerifiedLemma :=
  let ctx := [tyN1, tyW2, tyN1]
  let goal := KFm.eq tyN1 (.map tyN1 [tyPCPVerifier] (.var 2) [_extIterBrFlat 0 1]) (.var 2)
  let prf := mkMapN1Id [tyPCPVerifier] [_extIterBrFlat 0 1] (.var 2)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_ext_map_n1, 1: v_ext_map_two]
private def v_ext_cand_eq : VerifiedLemma :=
  let ctx := [tyN1, tyW2, tyCoin2, tyPCPVerifier]
  let goal := KFm.eq tyW2
    (iterStepCand (fList tyCoin2) tyW2
      (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair (.var 2) (.var 3)))
      (_extStep (.var 1)) (.var 0))
    (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3)))
  let prf : KProof :=
    let cap := KTm.var 0
    let pi := KTm.var 1
    let c := KTm.var 2
    let v := KTm.var 3
    let brC := _extBrCons pi
    let step := _extStep pi
    let recTm := extract_transcript_at cap pi v
    let pr := KTm.pair c recTm
    let pIdC := mkClosedMapIdWith
      (fun n => .lemma 0 [cap, pi, n])
      (fun b => .lemma 1 [cap, pi, b])
      tyCoin2 [tyPCPVerifier] [_extIterBr cap pi] c
    let pBase := mkIterListConsCandBaseWith tyCoin2 tyW2 c v _extBrNil brC cap pIdC
    let pFst := mkCong tyW2 (ktmCons tyTwo (_evalCoin (ktmShift pi) (.var 0)) (ktmShift (.snd pr))) (.fst pr)
      (.ax (.d2Fst c recTm))
    let pSnd := mkCong tyW2 (ktmCons tyTwo (ktmShift (_evalCoin pi c)) (.var 0)) (.snd pr)
      (.ax (.d2Snd c recTm))
    let cand := iterStepCand (fList tyCoin2) tyW2 (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair c v)) step cap
    mkEqChain tyW2 cand [pBase, pFst, pSnd]
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_ext_map_n1, v_ext_map_two] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_ext_at_nil, 1: v_tail_le_cons_coin, 2: v_ext_rhs_le_cons,
--        3: v_n1_le_norm_self, 4: v_ext_cand_eq]
private def v_ext_norm_le : VerifiedLemma :=
  let ctx := [tyN1, tyW2, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
                      (.sub tyN1 tyN1 (.norm (extract_transcript_at (.var 0) (.var 1) (.var 2))) (.norm (.var 2)))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (extract_transcript_at (.var 1) (.var 2) (.var 0))) (.norm (.var 0)))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      let cap := KTm.var 0
      let pi := KTm.var 1
      .impI (.sub tyN1 tyN1 (.norm nilV) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (extract_transcript_at cap pi nilV) (.lemma 0 [cap, pi])
        let pEq2 := mkEqTrans tyN1 (.norm (ktmNil tyTwo)) (mkNormNilEq3 tyTwo)
          (mkEqSym tyN1 (.norm nilV) (mkNormNilEq3 tyCoin2))
        let pEq := mkEqTrans tyN1 (.norm (extract_transcript_at cap pi nilV)) pEq1 pEq2
        let pRefl := (mkSubReflOfTy tyN1 (.norm nilV)).getD .topI
        .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm nilV)))
          (mkEqSym tyN1 (.norm (extract_transcript_at cap pi nilV)) pEq) pRefl
      )
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap := KTm.var 2
      let pi := KTm.var 3
      let consHT := ktmCons tyCoin2 h t
      let recTm := extract_transcript_at cap pi t
      let rhs := ktmCons tyTwo (_evalCoin pi h) recTm
      .impI (.sub tyN1 tyN1 (.norm consHT) cap) (
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (.lemma 1 [h, t]) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pRhsLeCons := KProof.impE (.lemma 2 [pi, h, t, recTm]) pRecLeT
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma 3 [cap])]
        let pUnf := mkFinishIterCons tyCoin2 tyW2 h t _extBrNil (_extBrCons pi) cap
          (.lemma 4 [cap, pi, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyW2 (extract_transcript_at cap pi consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyCoin2 (.var 2) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_ext_at_nil, v_tail_le_cons_coin, v_ext_rhs_le_cons,
                          v_n1_le_norm_self, v_ext_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_tail_le_cons_coin, 1: v_ext_norm_le, 2: v_ext_rhs_le_cons,
--        3: v_n1_le_norm_self, 4: v_ext_cand_eq]
private def v_ext_at_cons : VerifiedLemma :=
  let ctx := [tyN1, tyW2, tyCoin2, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 2) (.var 3))) (.var 0))
                      (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmCons tyCoin2 (.var 2) (.var 3)))
                                (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3))))
  let prf : KProof :=
    let cap := KTm.var 0
    let pi := KTm.var 1
    let c := KTm.var 2
    let v := KTm.var 3
    let consCV := ktmCons tyCoin2 c v
    let recTm := extract_transcript_at cap pi v
    let rhs := ktmCons tyTwo (_evalCoin pi c) recTm
    .impI (.sub tyN1 tyN1 (.norm consCV) cap) (
      let pVLeCap := mkLeTrans (.norm v) (.norm consCV) cap (.lemma 0 [c, v]) (.hyp 0)
      let pRecLeV := KProof.impE (.lemma 1 [cap, pi, v]) pVLeCap
      let pRhsLeCons := KProof.impE (.lemma 2 [pi, c, v, recTm]) pRecLeV
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consCV, cap, .hyp 0), (cap, .norm cap, .lemma 3 [cap])]
      mkFinishIterCons tyCoin2 tyW2 c v _extBrNil (_extBrCons pi) cap
        (.lemma 4 [cap, pi, c, v]) pRhsLeNormCap
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_tail_le_cons_coin, v_ext_norm_le, v_ext_rhs_le_cons,
                          v_n1_le_norm_self, v_ext_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_ext_at_nil, 1: v_tail_le_cons_coin, 2: v_ext_at_cons]
private def v_ext_cap_inv : VerifiedLemma :=
  let ctx := [tyN1, tyN1, tyW2, tyPCPVerifier]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 0))
    (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 1))
          (.eq tyW2 (extract_transcript_at (.var 0) (.var 2) (.var 3))
                    (extract_transcript_at (.var 1) (.var 2) (.var 3))))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyW2 (extract_transcript_at (.var 1) (.var 3) (.var 0))
                      (extract_transcript_at (.var 2) (.var 3) (.var 0))))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilV) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilV) (.var 1))
          (mkEqTrans tyW2 (extract_transcript_at (.var 0) (.var 2) nilV)
            (.lemma 0 [.var 0, .var 2])
            (mkEqSym tyW2 (extract_transcript_at (.var 1) (.var 2) nilV) (.lemma 0 [.var 1, .var 2]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let pi := KTm.var 4
      let consHT := ktmCons tyCoin2 h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 (.lemma 1 [h, t]) (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 (.lemma 1 [h, t]) (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma 2 [cap1, pi, h, t]) (.hyp 1)
          let pCong := mkCong tyW2 (ktmCons tyTwo (ktmShift (_evalCoin pi h)) (.var 0))
            (extract_transcript_at cap1 pi t) pRecEq
          let pUnf2 := mkEqSym tyW2 (extract_transcript_at cap2 pi consHT) (.impE (.lemma 2 [cap2, pi, h, t]) (.hyp 0))
          mkEqChain tyW2 (extract_transcript_at cap1 pi consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyCoin2 (.var 3) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_ext_at_nil, v_tail_le_cons_coin, v_ext_at_cons] ctx goal Footprint.muIPV prf rfl }

private def v_ext_nil : VerifiedLemma :=
  let ctx := [tyW2]
  let goal := KFm.eq tyW2 (extract_transcript (.var 0) (ktmNil tyCoin2)) (ktmNil tyTwo)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_ext_at_nil] ctx goal Footprint.muIPV (.lemma 0 [.norm (ktmNil tyCoin2), .var 0]) rfl }

-- deps: [0: v_ext_at_cons, 1: v_ext_cap_inv, 2: v_tail_le_cons_coin]
private def v_ext_cons : VerifiedLemma :=
  let ctx := [tyW2, tyCoin2, tyPCPVerifier]
  let goal := KFm.eq tyW2 (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))
                          (ktmCons tyTwo (_evalCoin (.var 0) (.var 1)) (extract_transcript (.var 0) (.var 2)))
  let prf : KProof :=
    let pi := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let consCV := ktmCons tyCoin2 c v
    let capCons := KTm.norm consCV
    let capV := KTm.norm v
    let pUnf := KProof.impE (.lemma 0 [capCons, pi, c, v]) ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE (.impE (.lemma 1 [capCons, capV, pi, v]) (.lemma 2 [c, v]))
      ((mkSubReflOfTy tyN1 capV).getD .topI)
    let pCong := mkCong tyW2 (ktmCons tyTwo (ktmShift (_evalCoin pi c)) (.var 0))
      (extract_transcript_at capCons pi v) pCapEq
    mkEqTrans tyW2 (extract_transcript pi consCV) pUnf pCong
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_ext_at_cons, v_ext_cap_inv, v_tail_le_cons_coin] ctx goal Footprint.muIPV prf rfl }

-- ============================================================================
-- Part 5: w2_len Equations
-- ============================================================================

private def _w2LenIterBr (cap : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 (.var 0) (ktmRen (upRen Nat.succ) _lenStep) (ktmShift cap)

-- deps: [0: v_norm_zero_n1, 1: v_three_le_norm_n1]
private def v_w2len_at_nil : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := KFm.eq tyN1 (w2_len_at (.var 0) (ktmNil tyTwo)) ktmZeroN1
  let prf : KProof :=
    let cap := KTm.var 0
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma 0 []))
      (.lemma 1 [cap])
    mkIterListNilEq tyTwo tyN1 _lenBrNil _lenBrCons cap pBound
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_zero_n1, v_three_le_norm_n1] ctx goal Footprint.muIPV prf rfl }

private def v_w2len_cand_eq : VerifiedLemma :=
  let ctx := [tyN1, tyTwo, tyW2]
  let goal := KFm.eq tyN1
    (iterStepCand (fList tyTwo) tyN1
      (.inr .one (.prod tyTwo tyW2) (.pair (.var 1) (.var 2)))
      _lenStep (.var 0))
    (ktmSucc (w2_len_at (.var 0) (.var 2)))
  let prf : KProof :=
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let recTm := w2_len_at cap r
    let pr := KTm.pair b recTm
    let pIdB := mkMapTwoId [tyW2] [_w2LenIterBr cap] b
    let pBase := mkIterListConsCandBaseWith tyTwo tyN1 b r _lenBrNil _lenBrCons cap pIdB
    let pSnd := mkCong tyN1 (ktmSucc (.var 0)) (.snd pr) (.ax (.d2Snd b recTm))
    let cand := iterStepCand (fList tyTwo) tyN1 (.inr .one (.prod tyTwo tyW2) (.pair b r)) _lenStep cap
    mkEqTrans tyN1 cand pBase pSnd
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_w2len_at_nil, 1: v_norm_zero_n1, 2: v_tail_le_cons_two, 3: v_succ2_le_cons_two,
--        4: v_norm_succ_n1, 5: v_n1_le_norm_self, 6: v_w2len_cand_eq]
private def v_w2len_norm_le : VerifiedLemma :=
  let ctx := [tyN1, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
                      (.sub tyN1 tyN1 (.norm (w2_len_at (.var 0) (.var 1))) (.norm (.var 1)))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (w2_len_at (.var 1) (.var 0))) (.norm (.var 0)))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let cap := KTm.var 0
      .impI (.sub tyN1 tyN1 (.norm nilW) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (w2_len_at cap nilW) (.lemma 0 [cap])
        let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma 1 [])
          (mkEqSym tyN1 (.norm nilW) (mkNormNilEq3 tyTwo))
        let pEq := mkEqTrans tyN1 (.norm (w2_len_at cap nilW)) pEq1 pEq2
        let pRefl := (mkSubReflOfTy tyN1 (.norm nilW)).getD .topI
        .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm nilW)))
          (mkEqSym tyN1 (.norm (w2_len_at cap nilW)) pEq) pRefl
      )
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap := KTm.var 2
      let consHT := ktmCons tyTwo h t
      let recTm := w2_len_at cap t
      let rhs := ktmSucc recTm
      .impI (.sub tyN1 tyN1 (.norm consHT) cap) (
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (.lemma 2 [h, t]) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pSucc2LeCons := KProof.impE (.lemma 3 [.norm recTm, h, t]) pRecLeT
        let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (.norm rhs) (.lemma 4 [recTm])) pSucc2LeCons
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma 5 [cap])]
        let pUnf := mkFinishIterCons tyTwo tyN1 h t _lenBrNil _lenBrCons cap
          (.lemma 6 [cap, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (w2_len_at cap consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyTwo (.var 1) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_w2len_at_nil, v_norm_zero_n1, v_tail_le_cons_two, v_succ2_le_cons_two,
                          v_norm_succ_n1, v_n1_le_norm_self, v_w2len_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_tail_le_cons_two, 1: v_w2len_norm_le, 2: v_succ2_le_cons_two,
--        3: v_norm_succ_n1, 4: v_n1_le_norm_self, 5: v_w2len_cand_eq]
private def v_w2len_at_cons : VerifiedLemma :=
  let ctx := [tyN1, tyTwo, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
                      (.eq tyN1 (w2_len_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                                (ktmSucc (w2_len_at (.var 0) (.var 2))))
  let prf : KProof :=
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let consBR := ktmCons tyTwo b r
    let recTm := w2_len_at cap r
    let rhs := ktmSucc recTm
    .impI (.sub tyN1 tyN1 (.norm consBR) cap) (
      let pRLeCap := mkLeTrans (.norm r) (.norm consBR) cap (.lemma 0 [b, r]) (.hyp 0)
      let pRecLeR := KProof.impE (.lemma 1 [cap, r]) pRLeCap
      let pSucc2LeCons := KProof.impE (.lemma 2 [.norm recTm, b, r]) pRecLeR
      let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consBR)))
        (mkEqSym tyN1 (.norm rhs) (.lemma 3 [recTm])) pSucc2LeCons
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consBR, cap, .hyp 0), (cap, .norm cap, .lemma 4 [cap])]
      mkFinishIterCons tyTwo tyN1 b r _lenBrNil _lenBrCons cap
        (.lemma 5 [cap, b, r]) pRhsLeNormCap
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_tail_le_cons_two, v_w2len_norm_le, v_succ2_le_cons_two,
                          v_norm_succ_n1, v_n1_le_norm_self, v_w2len_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_w2len_at_nil, 1: v_tail_le_cons_two, 2: v_w2len_at_cons]
private def v_w2len_cap_inv : VerifiedLemma :=
  let ctx := [tyN1, tyN1, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
          (.eq tyN1 (w2_len_at (.var 0) (.var 2)) (w2_len_at (.var 1) (.var 2))))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (w2_len_at (.var 1) (.var 0)) (w2_len_at (.var 2) (.var 0))))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilW) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilW) (.var 1))
          (mkEqTrans tyN1 (w2_len_at (.var 0) nilW)
            (.lemma 0 [.var 0])
            (mkEqSym tyN1 (w2_len_at (.var 1) nilW) (.lemma 0 [.var 1]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let consHT := ktmCons tyTwo h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 (.lemma 1 [h, t]) (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 (.lemma 1 [h, t]) (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma 2 [cap1, h, t]) (.hyp 1)
          let pCong := mkCong tyN1 (ktmSucc (.var 0)) (w2_len_at cap1 t) pRecEq
          let pUnf2 := mkEqSym tyN1 (w2_len_at cap2 consHT) (.impE (.lemma 2 [cap2, h, t]) (.hyp 0))
          mkEqChain tyN1 (w2_len_at cap1 consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyTwo (.var 2) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_w2len_at_nil, v_tail_le_cons_two, v_w2len_at_cons] ctx goal Footprint.muIPV prf rfl }

private def v_w2len_nil : VerifiedLemma :=
  let ctx : Ctx := []
  let goal := KFm.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_w2len_at_nil] ctx goal Footprint.muIPV (.lemma 0 [.norm (ktmNil tyTwo)]) rfl }

-- deps: [0: v_w2len_at_cons, 1: v_w2len_cap_inv, 2: v_tail_le_cons_two]
private def v_w2len_cons : VerifiedLemma :=
  let ctx := [tyTwo, tyW2]
  let goal := KFm.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))
  let prf : KProof :=
    let b := KTm.var 0
    let r := KTm.var 1
    let consBR := ktmCons tyTwo b r
    let capCons := KTm.norm consBR
    let capR := KTm.norm r
    let pUnf := KProof.impE (.lemma 0 [capCons, b, r]) ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE (.impE (.lemma 1 [capCons, capR, r]) (.lemma 2 [b, r]))
      ((mkSubReflOfTy tyN1 capR).getD .topI)
    mkEqTrans tyN1 (w2_len consBR) pUnf (mkCong tyN1 (ktmSucc (.var 0)) (w2_len_at capCons r) pCapEq)
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_w2len_at_cons, v_w2len_cap_inv, v_tail_le_cons_two] ctx goal Footprint.muIPV prf rfl }

-- ============================================================================
-- Part 6: count_tt Equations
-- ============================================================================

private def _cntBrNil : KTm := ktmZeroN1
private def _cntBrCons : KTm := .case (.fst (.var 0)) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
private def _cntStep : KTm := .case (.var 0) _cntBrNil _cntBrCons
private def _cntIterBr (cap : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 (.var 0) (ktmRen (upRen Nat.succ) _cntStep) (ktmShift cap)

-- deps: [0: v_norm_zero_n1, 1: v_three_le_norm_n1]
private def v_cnt_at_nil : VerifiedLemma :=
  let ctx := [tyN1]
  let goal := KFm.eq tyN1 (count_tt_at (.var 0) (ktmNil tyTwo)) ktmZeroN1
  let prf : KProof :=
    let cap := KTm.var 0
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma 0 []))
      (.lemma 1 [cap])
    mkIterListNilEq tyTwo tyN1 _cntBrNil _cntBrCons cap pBound
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_norm_zero_n1, v_three_le_norm_n1] ctx goal Footprint.muIPV prf rfl }

private def v_cnt_cand_eq : VerifiedLemma :=
  let ctx := [tyN1, tyTwo, tyW2]
  let goal := KFm.eq tyN1
    (iterStepCand (fList tyTwo) tyN1
      (.inr .one (.prod tyTwo tyW2) (.pair (.var 1) (.var 2)))
      _cntStep (.var 0))
    (.case (.var 1) (ktmShift (count_tt_at (.var 0) (.var 2)))
                    (ktmSucc (ktmShift (count_tt_at (.var 0) (.var 2)))))
  let prf : KProof :=
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let recTm := count_tt_at cap r
    let pr := KTm.pair b recTm
    let pIdB := mkMapTwoId [tyW2] [_cntIterBr cap] b
    let pBase := mkIterListConsCandBaseWith tyTwo tyN1 b r _cntBrNil _cntBrCons cap pIdB
    let pFst := mkCong tyN1
      (.case (.var 0) (.snd (ktmShift (ktmShift pr))) (ktmSucc (.snd (ktmShift (ktmShift pr)))))
      (.fst pr) (.ax (.d2Fst b recTm))
    let pSnd := mkCong tyN1
      (.case (ktmShift b) (.var 1) (ktmSucc (.var 1)))
      (.snd pr) (.ax (.d2Snd b recTm))
    let cand := iterStepCand (fList tyTwo) tyN1 (.inr .one (.prod tyTwo tyW2) (.pair b r)) _cntStep cap
    mkEqChain tyN1 cand [pBase, pFst, pSnd]
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_cnt_at_nil, 1: v_norm_zero_n1, 2: v_tail_le_cons_two, 3: v_cnt_rhs_le_succ2,
--        4: v_succ2_le_cons_two, 5: v_n1_le_norm_self, 6: v_cnt_cand_eq]
private def v_cnt_norm_le : VerifiedLemma :=
  let ctx := [tyN1, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
                      (.sub tyN1 tyN1 (.norm (count_tt_at (.var 0) (.var 1))) (.norm (.var 1)))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (count_tt_at (.var 1) (.var 0))) (.norm (.var 0)))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let cap := KTm.var 0
      .impI (.sub tyN1 tyN1 (.norm nilW) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (count_tt_at cap nilW) (.lemma 0 [cap])
        let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma 1 [])
          (mkEqSym tyN1 (.norm nilW) (mkNormNilEq3 tyTwo))
        let pEq := mkEqTrans tyN1 (.norm (count_tt_at cap nilW)) pEq1 pEq2
        let pRefl := (mkSubReflOfTy tyN1 (.norm nilW)).getD .topI
        .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm nilW)))
          (mkEqSym tyN1 (.norm (count_tt_at cap nilW)) pEq) pRefl
      )
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap := KTm.var 2
      let consHT := ktmCons tyTwo h t
      let recTm := count_tt_at cap t
      let rhs := KTm.case h (ktmShift recTm) (ktmSucc (ktmShift recTm))
      .impI (.sub tyN1 tyN1 (.norm consHT) cap) (
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (.lemma 2 [h, t]) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pRhsLeCons := mkLeTrans (.norm rhs) (ktmSucc (ktmSucc (.norm recTm))) (.norm consHT)
          (.lemma 3 [h, recTm]) (.impE (.lemma 4 [.norm recTm, h, t]) pRecLeT)
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma 5 [cap])]
        let pUnf := mkFinishIterCons tyTwo tyN1 h t _cntBrNil _cntBrCons cap
          (.lemma 6 [cap, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (count_tt_at cap consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyTwo (.var 1) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cnt_at_nil, v_norm_zero_n1, v_tail_le_cons_two, v_cnt_rhs_le_succ2,
                          v_succ2_le_cons_two, v_n1_le_norm_self, v_cnt_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_tail_le_cons_two, 1: v_cnt_norm_le, 2: v_cnt_rhs_le_succ2,
--        3: v_succ2_le_cons_two, 4: v_n1_le_norm_self, 5: v_cnt_cand_eq]
private def v_cnt_at_cons : VerifiedLemma :=
  let ctx := [tyN1, tyTwo, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
                      (.eq tyN1 (count_tt_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                                (.case (.var 1) (ktmShift (count_tt_at (.var 0) (.var 2)))
                                                (ktmSucc (ktmShift (count_tt_at (.var 0) (.var 2))))))
  let prf : KProof :=
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let consBR := ktmCons tyTwo b r
    let recTm := count_tt_at cap r
    let rhs := KTm.case b (ktmShift recTm) (ktmSucc (ktmShift recTm))
    .impI (.sub tyN1 tyN1 (.norm consBR) cap) (
      let pRLeCap := mkLeTrans (.norm r) (.norm consBR) cap (.lemma 0 [b, r]) (.hyp 0)
      let pRecLeR := KProof.impE (.lemma 1 [cap, r]) pRLeCap
      let pRhsLeCons := mkLeTrans (.norm rhs) (ktmSucc (ktmSucc (.norm recTm))) (.norm consBR)
        (.lemma 2 [b, recTm]) (.impE (.lemma 3 [.norm recTm, b, r]) pRecLeR)
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consBR, cap, .hyp 0), (cap, .norm cap, .lemma 4 [cap])]
      mkFinishIterCons tyTwo tyN1 b r _cntBrNil _cntBrCons cap
        (.lemma 5 [cap, b, r]) pRhsLeNormCap
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_tail_le_cons_two, v_cnt_norm_le, v_cnt_rhs_le_succ2,
                          v_succ2_le_cons_two, v_n1_le_norm_self, v_cnt_cand_eq] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_cnt_at_nil, 1: v_tail_le_cons_two, 2: v_cnt_at_cons]
private def v_cnt_cap_inv : VerifiedLemma :=
  let ctx := [tyN1, tyN1, tyW2]
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
          (.eq tyN1 (count_tt_at (.var 0) (.var 2)) (count_tt_at (.var 1) (.var 2))))
  let prf : KProof :=
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (count_tt_at (.var 1) (.var 0)) (count_tt_at (.var 2) (.var 0))))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilW) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilW) (.var 1))
          (mkEqTrans tyN1 (count_tt_at (.var 0) nilW)
            (.lemma 0 [.var 0])
            (mkEqSym tyN1 (count_tt_at (.var 1) nilW) (.lemma 0 [.var 1]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let consHT := ktmCons tyTwo h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 (.lemma 1 [h, t]) (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 (.lemma 1 [h, t]) (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma 2 [cap1, h, t]) (.hyp 1)
          let pCong := mkCong tyN1 (.case (ktmShift h) (.var 1) (ktmSucc (.var 1)))
            (count_tt_at cap1 t) pRecEq
          let pUnf2 := mkEqSym tyN1 (count_tt_at cap2 consHT) (.impE (.lemma 2 [cap2, h, t]) (.hyp 0))
          mkEqChain tyN1 (count_tt_at cap1 consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyTwo (.var 2) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cnt_at_nil, v_tail_le_cons_two, v_cnt_at_cons] ctx goal Footprint.muIPV prf rfl }

private def v_cnt_nil : VerifiedLemma :=
  let ctx : Ctx := []
  let goal := KFm.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cnt_at_nil] ctx goal Footprint.muIPV (.lemma 0 [.norm (ktmNil tyTwo)]) rfl }

-- deps: [0: v_cnt_at_cons, 1: v_cnt_cap_inv, 2: v_tail_le_cons_two]
private def v_cnt_cons : VerifiedLemma :=
  let ctx := [tyTwo, tyW2]
  let goal := KFm.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
                          (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1)))))
  let prf : KProof :=
    let b := KTm.var 0
    let r := KTm.var 1
    let consBR := ktmCons tyTwo b r
    let capCons := KTm.norm consBR
    let capR := KTm.norm r
    let pUnf := KProof.impE (.lemma 0 [capCons, b, r]) ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE (.impE (.lemma 1 [capCons, capR, r]) (.lemma 2 [b, r]))
      ((mkSubReflOfTy tyN1 capR).getD .topI)
    let pCong := mkCong tyN1 (.case (ktmShift b) (.var 1) (ktmSucc (.var 1)))
      (count_tt_at capCons r) pCapEq
    mkEqTrans tyN1 (count_tt consBR) pUnf pCong
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cnt_at_cons, v_cnt_cap_inv, v_tail_le_cons_two] ctx goal Footprint.muIPV prf rfl }

-- ============================================================================
-- Part 7: W2 Properties & PCP Theorems
-- ============================================================================

-- deps: [0: v_cnt_nil, 1: v_w2len_nil, 2: v_cnt_cons, 3: v_w2len_cons, 4: v_le_succ, 5: v_succ_le_mono]
private def v_w2_count_le_len : VerifiedLemma :=
  let ctx := [tyW2]
  let goal := KFm.sub tyN1 tyN1 (count_tt (.var 0)) (w2_len (.var 0))
  let prf : KProof :=
    let phi := KFm.sub tyN1 tyN1 (count_tt (.var 0)) (w2_len (.var 0))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let pRefl0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
      let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) ktmZeroN1)
        (mkEqSym tyN1 (count_tt nilW) (.lemma 0 [])) pRefl0
      .eqE (.sub tyN1 tyN1 (count_tt nilW) (.var 0))
        (mkEqSym tyN1 (w2_len nilW) (.lemma 1 [])) p1
    let pCons : KProof :=
      let r := KTm.var 0
      let b := KTm.var 1
      let motive := KFm.sub tyN1 tyN1
        (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
        (w2_len (ktmCons tyTwo (.var 0) (.var 1)))
      let pFF :=
        let cFF := ktmCons tyTwo ktmFF r
        let pCnt := mkEqTrans tyN1 (count_tt cFF) (.lemma 2 [ktmFF, r])
          (.ax (.d3BetaL .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLen := KProof.lemma 3 [ktmFF, r]
        let pLe := mkLeTrans (count_tt r) (w2_len r) (ktmSucc (w2_len r)) (.hyp 0) (.lemma 4 [w2_len r])
        let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (w2_len r))))
          (mkEqSym tyN1 (count_tt cFF) pCnt) pLe
        KProof.eqE (.sub tyN1 tyN1 (ktmShift (count_tt cFF)) (.var 0))
          (mkEqSym tyN1 (w2_len cFF) pLen) p1
      let pTT :=
        let cTT := ktmCons tyTwo ktmTT r
        let pCnt := mkEqTrans tyN1 (count_tt cTT) (.lemma 2 [ktmTT, r])
          (.ax (.d3BetaR .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLen := KProof.lemma 3 [ktmTT, r]
        let pLe := KProof.impE (.lemma 5 [count_tt r, w2_len r]) (.hyp 0)
        let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (w2_len r))))
          (mkEqSym tyN1 (count_tt cTT) pCnt) pLe
        KProof.eqE (.sub tyN1 tyN1 (ktmShift (count_tt cTT)) (.var 0))
          (mkEqSym tyN1 (w2_len cTT) pLen) p1
      mkTwoCases b motive pFF pTT
    (mkListInd tyTwo (.var 0) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cnt_nil, v_w2len_nil, v_cnt_cons, v_w2len_cons,
                          v_le_succ, v_succ_le_mono] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_cnt_nil, 1: v_w2len_nil, 2: v_check_nil, 3: v_check_cons, 4: v_cnt_cons,
--        5: v_w2len_cons, 6: v_w2_count_le_len, 7: v_not_succ_le_self, 8: v_succ_inj]
private def v_w2_check_iff : VerifiedLemma :=
  let ctx := [tyW2]
  let goal := kfmIff (.eq tyTwo (check_transcript (.var 0)) ktmTT)
                     (.eq tyN1 (count_tt (.var 0)) (w2_len (.var 0)))
  let prf : KProof :=
    let phi := kfmIff (.eq tyTwo (check_transcript (.var 0)) ktmTT)
                      (.eq tyN1 (count_tt (.var 0)) (w2_len (.var 0)))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let fwd := KProof.impI (.eq tyTwo (check_transcript nilW) ktmTT)
        (mkEqTrans tyN1 (count_tt nilW) (.lemma 0 [])
          (mkEqSym tyN1 (w2_len nilW) (.lemma 1 [])))
      let bwd := KProof.impI (.eq tyN1 (count_tt nilW) (w2_len nilW)) (.lemma 2 [])
      .andI fwd bwd
    let pCons : KProof :=
      let r := KTm.var 0
      let b := KTm.var 1
      let motive := kfmIff
        (.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1))) ktmTT)
        (.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1))) (w2_len (ktmCons tyTwo (.var 0) (.var 1))))
      let pFF : KProof :=
        let cFF := ktmCons tyTwo ktmFF r
        let pChkFF := mkEqTrans tyTwo (check_transcript cFF)
          (.lemma 3 [ktmFF, r]) (.ax (.d3BetaL .one .unit ktmFF (ktmShift (check_transcript r))))
        let pCntFF := mkEqTrans tyN1 (count_tt cFF)
          (.lemma 4 [ktmFF, r]) (.ax (.d3BetaL .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLenFF := KProof.lemma 5 [ktmFF, r]
        let fwd := KProof.impI (.eq tyTwo (check_transcript cFF) ktmTT) (
          let pFFEqTT := mkEqTrans tyTwo ktmFF (mkEqSym tyTwo (check_transcript cFF) pChkFF) (.hyp 0)
          .botE (.eq tyN1 (count_tt cFF) (w2_len cFF)) (.impE (.ax (.d3Disj .unit .unit)) pFFEqTT)
        )
        let bwd := KProof.impI (.eq tyN1 (count_tt cFF) (w2_len cFF)) (
          let pCntEqSucc := mkEqChain tyN1 (count_tt r)
            [mkEqSym tyN1 (count_tt cFF) pCntFF, .hyp 0, pLenFF]
          let pSuccLe := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (w2_len r)))
            pCntEqSucc (.lemma 6 [r])
          .botE (.eq tyTwo (check_transcript cFF) ktmTT) (.impE (.lemma 7 [w2_len r]) pSuccLe)
        )
        .andI fwd bwd
      let pTT : KProof :=
        let cTT := ktmCons tyTwo ktmTT r
        let pChkTT := mkEqTrans tyTwo (check_transcript cTT)
          (.lemma 3 [ktmTT, r]) (.ax (.d3BetaR .one .unit ktmFF (ktmShift (check_transcript r))))
        let pCntTT := mkEqTrans tyN1 (count_tt cTT)
          (.lemma 4 [ktmTT, r]) (.ax (.d3BetaR .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLenTT := KProof.lemma 5 [ktmTT, r]
        let fwd := KProof.impI (.eq tyTwo (check_transcript cTT) ktmTT) (
          let pChkR := mkEqTrans tyTwo (check_transcript r)
            (mkEqSym tyTwo (check_transcript cTT) pChkTT) (.hyp 0)
          let pCntEqLen := KProof.impE (.andE1 (.hyp 1)) pChkR
          let pSuccEq := mkCong tyN1 (ktmSucc (.var 0)) (count_tt r) pCntEqLen
          mkEqChain tyN1 (count_tt cTT) [pCntTT, pSuccEq, mkEqSym tyN1 (w2_len cTT) pLenTT]
        )
        let bwd := KProof.impI (.eq tyN1 (count_tt cTT) (w2_len cTT)) (
          let pSuccEq := mkEqChain tyN1 (ktmSucc (count_tt r))
            [mkEqSym tyN1 (count_tt cTT) pCntTT, .hyp 0, pLenTT]
          let pCntEqLen := KProof.impE (.lemma 8 [count_tt r, w2_len r]) pSuccEq
          let pChkR := KProof.impE (.andE2 (.hyp 1)) pCntEqLen
          mkEqTrans tyTwo (check_transcript cTT) pChkTT pChkR
        )
        .andI fwd bwd
      mkTwoCases b motive pFF pTT
    (mkListInd tyTwo (.var 0) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_cnt_nil, v_w2len_nil, v_check_nil, v_check_cons, v_cnt_cons,
                          v_w2len_cons, v_w2_count_le_len, v_not_succ_le_self, v_succ_inj]
                         ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_ext_nil, 1: v_w2len_nil, 2: v_cc_nil, 3: v_ext_cons, 4: v_w2len_cons, 5: v_cc_cons]
private def v_transcript_len : VerifiedLemma :=
  let ctx := [tyW2, tyPCPVerifier]
  let goal := KFm.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))
  let prf : KProof :=
    let phi := KFm.eq tyN1 (w2_len (extract_transcript (.var 1) (.var 0))) (coin_count (.var 0))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      let pi := KTm.var 0
      let p1 := mkCong tyN1 (w2_len (.var 0)) (extract_transcript pi nilV) (.lemma 0 [pi])
      let p2 := KProof.lemma 1 []
      let p3 := mkEqSym tyN1 (coin_count nilV) (.lemma 2 [])
      mkEqChain tyN1 (w2_len (extract_transcript pi nilV)) [p1, p2, p3]
    let pCons : KProof :=
      let v := KTm.var 0
      let c := KTm.var 1
      let pi := KTm.var 2
      let consCV := ktmCons tyCoin2 c v
      let p1 := mkCong tyN1 (w2_len (.var 0)) (extract_transcript pi consCV) (.lemma 3 [pi, c, v])
      let p2 := KProof.lemma 4 [_evalCoin pi c, extract_transcript pi v]
      let p3 := mkCong tyN1 (ktmSucc (.var 0)) (w2_len (extract_transcript pi v)) (.hyp 0)
      let p4 := mkEqSym tyN1 (coin_count consCV) (.lemma 5 [c, v])
      mkEqChain tyN1 (w2_len (extract_transcript pi consCV)) [p1, p2, p3, p4]
    (mkListInd tyCoin2 (.var 1) phi pNil pCons).getD .topI
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_ext_nil, v_w2len_nil, v_cc_nil, v_ext_cons, v_w2len_cons, v_cc_cons]
                         ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_transcript_len, 1: v_w2_count_le_len]
private def v_accept_le_coins : VerifiedLemma :=
  let ctx := [tyW2, tyPCPVerifier]
  let goal := KFm.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))
  let prf : KProof :=
    let pi := KTm.var 0
    let v := KTm.var 1
    let tr := extract_transcript pi v
    .eqE (.sub tyN1 tyN1 (ktmShift (count_tt tr)) (.var 0)) (.lemma 0 [pi, v]) (.lemma 1 [tr])
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_transcript_len, v_w2_count_le_len] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_transcript_len, 1: v_w2_check_iff]
private def v_transcript_accepts_iff : VerifiedLemma :=
  let ctx := [tyW2, tyPCPVerifier]
  let goal := KFm.and
    (.imp (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)
          (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))))
    (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
          (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT))
  let prf : KProof :=
    let pi := KTm.var 0
    let v := KTm.var 1
    let tr := extract_transcript pi v
    let motive := kfmIff
      (.eq tyTwo (ktmShift (check_transcript tr)) ktmTT)
      (.eq tyN1 (ktmShift (count_tt tr)) (.var 0))
    .eqE motive (.lemma 0 [pi, v]) (.lemma 1 [tr])
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_transcript_len, v_w2_check_iff] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_transcript_accepts_iff, 1: v_cc_cons, 2: v_le_add_l, 3: v_succ_le_mono, 4: v_not_succ_le_self]
private def v_pcp_soundness : VerifiedLemma :=
  let ctx := [tyW2, tyCoin2, tyPCPVerifier]
  let goal := KFm.imp
    (.sub tyN1 tyN1
      (.add (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))))
            (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))))
      (coin_count (ktmCons tyCoin2 (.var 1) (.var 2))))
    (kfmNot (.eq tyTwo (check_transcript (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) ktmTT))
  let prf : KProof :=
    let pi := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let bigV := ktmCons tyCoin2 c v
    let tr := extract_transcript pi bigV
    let a := count_tt tr
    let m := coin_count bigV
    let k := coin_count v
    let sk := ktmSucc k
    .impI (.sub tyN1 tyN1 (.add a a) m) (
      .impI (.eq tyTwo (check_transcript tr) ktmTT) (
        let pAEqM := KProof.impE (.andE1 (.lemma 0 [pi, bigV])) (.hyp 0)
        let pMMLeM := KProof.eqE (.sub tyN1 tyN1 (.add (.var 0) (.var 0)) (ktmShift m)) pAEqM (.hyp 1)
        let pMEqSK := KProof.lemma 1 [c, v]
        let pSKSKLeSK := KProof.eqE (.sub tyN1 tyN1 (.add (.var 0) (.var 0)) (.var 0)) pMEqSK pMMLeM
        let pSKLe := KProof.lemma 2 [k, sk]
        let pSSKLe := KProof.impE (.lemma 3 [sk, .add k sk]) pSKLe
        let pSSKLeAdd := KProof.eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc sk)) (.var 0))
          (mkEqSym tyN1 (.add sk sk) (.ax (.n1AddSucc k sk))) pSSKLe
        let pSSKLeSK := mkLeTrans (ktmSucc sk) (.add sk sk) sk pSSKLeAdd pSKSKLeSK
        .impE (.lemma 4 [sk]) pSSKLeSK
      )
    )
  { item := ⟨ctx, goal, Footprint.muIPV⟩
  , valid := verifyLemma [v_transcript_accepts_iff, v_cc_cons, v_le_add_l,
                          v_succ_le_mono, v_not_succ_le_self] ctx goal Footprint.muIPV prf rfl }

-- deps: [0: v_transcript_len, 1: v_transcript_accepts_iff]
private def v_pcp_witness_kpt : VerifiedLemma :=
  let ctx := [tyPCPVerifier]
  let goal := KFm.exists_ tyW2
    (.forall_ tyW2
      (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
            (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2)))
                  (.eq tyTwo (check_transcript (.var 1)) ktmTT))))
  let prf : KProof :=
    let qBody := KFm.and
      (.eq tyN1 (w2_len (.var 0)) (coin_count (.var 1)))
      (.eq tyTwo (check_transcript (.var 0)) ktmTT)
    let exPhi := KFm.exists_ tyW2 qBody
    let goalBody := KFm.forall_ tyW2
      (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
            (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2)))
                  (.eq tyTwo (check_transcript (.var 1)) ktmTT)))
    let fullGoal := KFm.exists_ tyW2 goalBody
    let goalBodyInG1 := kfmLift1 goalBody
    let yesForall := KProof.forallI tyW2
      (.impI (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
             (.hyp 1))
    let yesBody := KProof.existsI tyW2 goalBodyInG1 (.var 0) yesForall
    let branchYes := KProof.existsE fullGoal (.hyp 0) yesBody

    let qBodyInGpi := kfmLift1 qBody
    let noImpBody : KProof :=
      let pi := KTm.var 0
      let v := KTm.var 1
      let yPi := extract_transcript pi v
      let pLen := KProof.lemma 0 [pi, v]
      let pChk := KProof.impE (.andE2 (.lemma 1 [pi, v])) (.hyp 0)
      let pEx := KProof.existsI tyW2 qBodyInGpi yPi (.andI pLen pChk)
      let pBot := KProof.impE (.hyp 1) pEx
      .botE (.and (.eq tyN1 (w2_len (ktmNil tyTwo)) (coin_count v))
                  (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT)) pBot
    let noForall := KProof.forallI tyW2
      (.impI (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
             noImpBody)
    let branchNo := KProof.existsI tyW2 goalBody (ktmNil tyTwo) noForall
    .orE (.lem exPhi) branchYes branchNo
  { item := ⟨ctx, goal, Footprint.muPV⟩
  , valid := verifyLemma [v_transcript_len, v_transcript_accepts_iff] ctx goal Footprint.muPV prf rfl }

-- ============================================================================
-- Exported Theorems
-- ============================================================================

theorem extract_transcript_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyW2] []
      (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil tyCoin2)) (ktmNil tyTwo)) :=
  v_ext_at_nil.valid.2.2

theorem extract_transcript_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyW2, tyCoin2, tyPCPVerifier] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmCons tyCoin2 (.var 2) (.var 3)))
                      (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3))))) :=
  v_ext_at_cons.valid.2.2

theorem coin_count_at_nil :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (coin_count_at (.var 0) (ktmNil tyCoin2)) ktmZeroN1) :=
  v_cc_at_nil.valid.2.2

theorem coin_count_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyCoin2, tyPCPVerifier] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 1) (.var 2))) (.var 0))
            (.eq tyN1 (coin_count_at (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))
                      (ktmSucc (coin_count_at (.var 0) (.var 2))))) :=
  v_cc_at_cons.valid.2.2

theorem check_transcript_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT) :=
  v_check_nil.valid.2.2

theorem check_transcript_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1)))
                 (_band (.var 0) (check_transcript (.var 1)))) :=
  v_check_cons.valid.2.2

theorem w2_len_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  v_w2len_nil.valid.2.2

theorem w2_len_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  v_w2len_cons.valid.2.2

theorem count_tt_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1) :=
  v_cnt_nil.valid.2.2

theorem count_tt_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
                (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1)))))) :=
  v_cnt_cons.valid.2.2

theorem transcript_len :
    NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] []
      (.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) :=
  v_transcript_len.valid.2.2

theorem accept_le_coins :
    NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] []
      (.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) :=
  v_accept_le_coins.valid.2.2

theorem transcript_accepts_iff :
    NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] []
      (.and (.imp (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)
                  (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))))
            (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
                  (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT))) :=
  v_transcript_accepts_iff.valid.2.2

theorem pcp_soundness_rejects_np :
    NDPrv Footprint.muIPV [tyW2, tyCoin2, tyPCPVerifier] []
      (.imp (.sub tyN1 tyN1
              (.add (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))))
                    (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))))
              (coin_count (ktmCons tyCoin2 (.var 1) (.var 2))))
            (kfmNot (.eq tyTwo (check_transcript (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) ktmTT))) :=
  v_pcp_soundness.valid.2.2

theorem pcp_np_witness_kpt :
    NDPrv Footprint.muPV [tyPCPVerifier] []
      (.exists_ tyW2
        (.forall_ tyW2
          (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
                (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2)))
                      (.eq tyTwo (check_transcript (.var 1)) ktmTT))))) :=
  v_pcp_witness_kpt.valid.2.2
