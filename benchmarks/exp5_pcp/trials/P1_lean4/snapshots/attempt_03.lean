import MuPVLean
open MuPVLean

set_option maxRecDepth 200000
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

-- Macro substitution sanity checks
private example : ktmSubst (scons (ktmNil tyTwo) KTm.var) (check_transcript (.var 0)) =
    check_transcript (ktmNil tyTwo) := rfl
private example : ktmSubst (scons (ktmNil tyTwo) KTm.var) (w2_len (.var 0)) =
    w2_len (ktmNil tyTwo) := rfl
private example : ktmSubst (scons (ktmNil tyTwo) KTm.var) (count_tt (.var 0)) =
    count_tt (ktmNil tyTwo) := rfl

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
  mkTwoCases tm motive pFF pTT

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
  (mkN1Ind tm phi pBase pSucc).getD .topI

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
-- Pure Functional Module Accumulator (Zero Monad Dictionaries)
-- ============================================================================

private structure P1Acc where
  rev : List KThmEntry
  cnt : Nat

private def addE (acc : P1Acc) (ctx : Ctx) (goal : KFm) (fp : Footprint) (proof : KProof) :
    P1Acc × Nat :=
  ({ rev := { ctx := ctx, goal := goal, budget := some fp, proof := proof } :: acc.rev
   , cnt := acc.cnt + 1 }, acc.cnt)

private def revEntries : List KThmEntry → List KThmEntry → List KThmEntry
  | [], out => out
  | e :: es, out => revEntries es (e :: out)

private structure P1Ids where
  extract_transcript_at_nil : Nat
  extract_transcript_at_cons : Nat
  coin_count_at_nil : Nat
  coin_count_at_cons : Nat
  check_transcript_nil : Nat
  check_transcript_cons : Nat
  w2_len_nil : Nat
  w2_len_cons : Nat
  count_tt_nil : Nat
  count_tt_cons : Nat
  transcript_len : Nat
  accept_le_coins : Nat
  transcript_accepts_iff : Nat
  pcp_soundness_rejects_np : Nat
  pcp_np_witness_kpt : Nat

private def buildP1Module : List KThmEntry × P1Ids :=
  let acc : P1Acc := { rev := [], cnt := 0 }

  -- 1. x <= succ(x)
  let (acc, idLeSucc) := addE acc [tyN1] (.sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0))) Footprint.muIPV (
    let x := KTm.var 0
    let s3r := KProof.ax (.s3R .one x x)
    let xRefl := (mkSubReflOfTy tyN1 x).getD .topI
    let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot xRefl)
    let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
    KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
  )

  -- 2. 0 <= n
  let (acc, idLeZero) := addE acc [tyN1] (.sub tyN1 tyN1 ktmZeroN1 (.var 0)) Footprint.muIPV (
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
    let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
    let k := KTm.var 0
    let pSucc := mkLeTrans ktmZeroN1 k (ktmSucc k) (.hyp 0) (.lemma idLeSucc [k])
    (mkN1Ind n phi pBase pSucc).getD .topI
  )

  -- 3. succ_le_mono
  let (acc, idSuccLeMonoSwap) := addE acc [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0))))
    Footprint.muIPV (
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
      let brSub := mkLeTrans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))
        (.impE (.hyp 3) (.hyp 0)) (.lemma idLeSucc [ktmSucc k])
      let brSum := KProof.orE hOr2 brBot brSub
      .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq brSum)
    (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
  )

  let (acc, idSuccLeMono) := addE acc [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))))
    Footprint.muIPV
    (.lemma idSuccLeMonoSwap [.var 1, .var 0])

  let mkSuccMono := fun (a b : KTm) (p : KProof) => KProof.impE (.lemma idSuccLeMono [a, b]) p

  -- 4. n <= m + n
  let (acc, idLeAddL) := addE acc [tyN1, tyN1]
    (.sub tyN1 tyN1 (.var 1) (.add (.var 0) (.var 1)))
    Footprint.muIPV (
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
      let pStep := mkLeTrans nS (.add k nS) (ktmSucc (.add k nS)) (.hyp 0) (.lemma idLeSucc [.add k nS])
      let pEq := mkEqSym tyN1 (.add (ktmSucc k) nS) (.ax (.n1AddSucc k nS))
      .eqE (.sub tyN1 tyN1 (.var 3) (.var 0)) pEq pStep
    (mkN1Ind m phi pBase pSucc).getD .topI
  )

  -- 5. succ(m) = succ(n) -> m = n
  let mkPredSucc := fun (x : KTm) =>
    let pOut := KProof.ax (.d4Beta fN1 (.inr .one tyN1 x))
    let pCong := mkCong tyN1 (.case (.var 0) ktmZeroN1 (.var 0)) (.out (ktmSucc x)) pOut
    let pBeta := KProof.ax (.d3BetaR .one x ktmZeroN1 (.var 0))
    mkEqTrans tyN1 (_n1Pred (ktmSucc x)) pCong pBeta

  let (acc, idSuccInj) := addE acc [tyN1, tyN1]
    (.imp (.eq tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))) (.eq tyN1 (.var 0) (.var 1)))
    Footprint.muIPV (
    let m := KTm.var 0
    let n := KTm.var 1
    .impI (.eq tyN1 (ktmSucc m) (ktmSucc n)) (
      let p1 := mkEqSym tyN1 (_n1Pred (ktmSucc m)) (mkPredSucc m)
      let p2 := mkCong tyN1 (_n1Pred (.var 0)) (ktmSucc m) (.hyp 0)
      let p3 := mkPredSucc n
      mkEqChain tyN1 m [p1, p2, p3]
    )
  )

  -- 6. succ(m) <= succ(n) -> m <= n
  let (acc, idSuccLeCancel) := addE acc [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))) (.sub tyN1 tyN1 (.var 0) (.var 1)))
    Footprint.muIPV (
    let m := KTm.var 0
    let n := KTm.var 1
    let goal := KFm.sub tyN1 tyN1 m n
    .impI (.sub tyN1 tyN1 (ktmSucc m) (ktmSucc n)) (
      let s4 := KProof.ax (.s4 fN1 (ktmSucc m) (.inr .one tyN1 n))
      let hOr1 := KProof.impE (.andE1 s4) (.hyp 0)
      let brEq :=
        let pEqMN := KProof.impE (.lemma idSuccInj [m, n]) (.hyp 0)
        let pReflM := (mkSubReflOfTy tyN1 m).getD .topI
        KProof.eqE (.sub tyN1 tyN1 (.var 1) (.var 0)) pEqMN pReflM
      let s3r := KProof.ax (.s3R .one (ktmSucc m) n)
      let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0)
      let brSub := KProof.orE hOr2
        (.botE goal (.hyp 0))
        (mkLeTrans m (ktmSucc m) n (.lemma idLeSucc [m]) (.hyp 0))
      .orE hOr1 brEq brSub
    )
  )

  -- 7. ~(succ(n) <= n)
  let (acc, idNotSuccLeSelf) := addE acc [tyN1]
    (kfmNot (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 0)))
    Footprint.muIPV (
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
        let pCancel := KProof.impE (.lemma idSuccLeCancel [ktmSucc k, k]) (.hyp 0)
        .impE (.hyp 1) pCancel
      )
    (mkN1Ind n phi pBase pSucc).getD .topI
  )

  -- 8. Norm lemmas
  let (acc, idNormZeroN1) := addE acc [] (.eq tyN1 (.norm ktmZeroN1) (ktmNat 3)) Footprint.muIPV (
    let inlU := KTm.inl .one tyN1 .unit
    let p1 := KProof.ax (.n2In fN1 inlU)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inlU) (.ax (.n2Inl tyN1 .unit))
    let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm .unit) (.ax .n2Unit)
    mkEqChain tyN1 (.norm ktmZeroN1) [p1, p2, p3]
  )

  let (acc, idNormSuccN1) := addE acc [tyN1]
    (.eq tyN1 (.norm (ktmSucc (.var 0))) (ktmSucc (ktmSucc (.norm (.var 0)))))
    Footprint.muIPV (
    let n := KTm.var 0
    let inrN := KTm.inr .one tyN1 n
    let p1 := KProof.ax (.n2In fN1 inrN)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inrN) (.ax (.n2Inr .one n))
    mkEqTrans tyN1 (.norm (ktmSucc n)) p1 p2
  )

  let (acc, idThreeLeNormN1) := addE acc [tyN1]
    (.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0)))
    Footprint.muIPV (
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0))
    let pBase : KProof :=
      let pRefl3 := (mkSubReflOfTy tyN1 (ktmNat 3)).getD .topI
      let pEq := mkEqSym tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 [])
      .eqE (.sub tyN1 tyN1 (ktmNat 3) (.var 0)) pEq pRefl3
    let pSucc : KProof :=
      let k := KTm.var 0
      let nk := KTm.norm k
      let pStep := mkLeChain (ktmNat 3) (.hyp 0)
        [(nk, ktmSucc nk, .lemma idLeSucc [nk]),
         (ktmSucc nk, ktmSucc (ktmSucc nk), .lemma idLeSucc [ktmSucc nk])]
      let pEq := mkEqSym tyN1 (.norm (ktmSucc k)) (.lemma idNormSuccN1 [k])
      .eqE (.sub tyN1 tyN1 (ktmNat 3) (.var 0)) pEq pStep
    (mkN1Ind n phi pBase pSucc).getD .topI
  )

  let (acc, idN1LeNormSelf) := addE acc [tyN1]
    (.sub tyN1 tyN1 (.var 0) (.norm (.var 0)))
    Footprint.muIPV (
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 (.var 0) (.norm (.var 0))
    let pBase : KProof := .lemma idLeZero [.norm ktmZeroN1]
    let pSucc : KProof :=
      let k := KTm.var 0
      let nk := KTm.norm k
      let p1 := mkSuccMono k nk (.hyp 0)
      let p2 := mkLeTrans (ktmSucc k) (ktmSucc nk) (ktmSucc (ktmSucc nk)) p1 (.lemma idLeSucc [ktmSucc nk])
      let pEq := mkEqSym tyN1 (.norm (ktmSucc k)) (.lemma idNormSuccN1 [k])
      .eqE (.sub tyN1 tyN1 (ktmSucc (.var 1)) (.var 0)) pEq p2
    (mkN1Ind n phi pBase pSucc).getD .topI
  )

  let (acc, idNormTwo) := addE acc [tyTwo]
    (.eq tyN1 (.norm (.var 0)) (ktmNat 2))
    Footprint.muIPV (
    let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
    let pFF := mkEqTrans tyN1 (.norm ktmFF) (.ax (.n2Inl .one .unit))
      (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit))
    let pTT := mkEqTrans tyN1 (.norm ktmTT) (.ax (.n2Inr .one .unit))
      (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit))
    mkTwoCases (.var 0) motive pFF pTT
  )

  let (acc, idNormTwoLeTT) := addE acc [tyTwo]
    (.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT))
    Footprint.muIPV (
    let b := KTm.var 0
    let pEq := mkEqTrans tyN1 (.norm b) (.lemma idNormTwo [b])
      (mkEqSym tyN1 (.norm ktmTT) (.lemma idNormTwo [ktmTT]))
    let pRefl := (mkSubReflOfTy tyN1 (.norm b)).getD .topI
    .eqE (.sub tyN1 tyN1 (ktmShift (.norm b)) (.var 0)) pEq pRefl
  )

  let mkTailNormLeCons := fun (elemTy : Ty) (h t : KTm) =>
    let s1 := KTm.add (.norm h) (.norm t)
    let p0 := KProof.lemma idLeAddL [.norm h, .norm t]
    let pChain := mkLeChain (.norm t) p0
      [(s1, ktmSucc s1, .lemma idLeSucc [s1]),
       (ktmSucc s1, ktmSucc (ktmSucc s1), .lemma idLeSucc [ktmSucc s1]),
       (ktmSucc (ktmSucc s1), ktmSucc (ktmSucc (ktmSucc s1)), .lemma idLeSucc [ktmSucc (ktmSucc s1)])]
    let pEq := mkEqSym tyN1 (.norm (ktmCons elemTy h t)) (mkNormConsEq elemTy h t)
    KProof.eqE (.sub tyN1 tyN1 (ktmShift (.norm t)) (.var 0)) pEq pChain

  let mkSucc2LeNormCons := fun (elemTy : Ty) (x h t : KTm) (pXLeT : KProof) =>
    let sumHT := KTm.add (.norm h) (.norm t)
    let pXLeSum := mkLeTrans x (.norm t) sumHT pXLeT (.lemma idLeAddL [.norm h, .norm t])
    let pS1 := mkSuccMono x sumHT pXLeSum
    let pS2 := mkSuccMono (ktmSucc x) (ktmSucc sumHT) pS1
    let pS3 := mkLeTrans (ktmSucc (ktmSucc x)) (ktmSucc (ktmSucc sumHT)) (ktmSucc (ktmSucc (ktmSucc sumHT)))
      pS2 (.lemma idLeSucc [ktmSucc (ktmSucc sumHT)])
    let pEq := mkEqSym tyN1 (.norm (ktmCons elemTy h t)) (mkNormConsEq elemTy h t)
    KProof.eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc (ktmSucc x))) (.var 0)) pEq pS3

  -- 9. Coin norm helper: [c : tyCoin2, m : tyN1] |- succ(succ(m)) <= |c| + m
  let (acc, idTwoAddLeNormCoin) := addE acc [tyCoin2, tyN1]
    (.sub tyN1 tyN1 (ktmSucc (ktmSucc (.var 1))) (.add (.norm (.var 0)) (.var 1)))
    Footprint.muIPV (
    let c := KTm.var 0
    let m := KTm.var 1
    let fc := KTm.fst c
    let sc := KTm.snd c
    let ffc := KTm.fst fc
    let sfc := KTm.snd fc
    let a := KTm.add (.norm ffc) (.norm sfc)
    let b := KTm.norm sc
    let pEtaC := KProof.ax (.d2Eta c)
    let pNormC1 := mkEqTrans tyN1 (.norm c)
      (mkCong tyN1 (.norm (.var 0)) c pEtaC)
      (.ax (.n2Pair fc sc))
    let pEtaFC := KProof.ax (.d2Eta fc)
    let pNormFC := mkEqTrans tyN1 (.norm fc)
      (mkCong tyN1 (.norm (.var 0)) fc pEtaFC)
      (.ax (.n2Pair ffc sfc))
    let pAddFC := mkEqTrans tyN1 (.add (.norm fc) b)
      (mkCong tyN1 (.add (.var 0) (ktmShift b)) (.norm fc) pNormFC)
      (.ax (.n1AddSucc a b))
    let pNormC := mkEqTrans tyN1 (.norm c) pNormC1
      (mkCong tyN1 (ktmSucc (.var 0)) (.add (.norm fc) b) pAddFC)
    let ab := KTm.add a b
    let pAddM1 := mkCong tyN1 (.add (.var 0) (ktmShift m)) (.norm c) pNormC
    let pAddM2 := KProof.ax (.n1AddSucc (ktmSucc ab) m)
    let pAddM3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmSucc ab) m) (.ax (.n1AddSucc ab m))
    let pNormCAddM := mkEqChain tyN1 (.add (.norm c) m) [pAddM1, pAddM2, pAddM3]
    let pLe0 := KProof.lemma idLeAddL [ab, m]
    let pLe2 := mkSuccMono (ktmSucc m) (ktmSucc (.add ab m)) (mkSuccMono m (.add ab m) pLe0)
    .eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc (ktmSucc m))) (.var 0))
      (mkEqSym tyN1 (.add (.norm c) m) pNormCAddM) pLe2
  )

  -- ==========================================================================
  -- REQUIRED: check_transcript_nil & check_transcript_cons
  -- ==========================================================================
  let chkBrNil := ktmTT
  let chkBrCons := _band (.fst (.var 0)) (.snd (.var 0))
  let chkStep := KTm.case (.var 0) chkBrNil chkBrCons
  let chkIterBr := KTm.iter (fList tyTwo) tyTwo (.var 0) (ktmRen (upRen Nat.succ) chkStep) ktmTT

  let (acc, idCheckTranscriptNil) := addE acc []
    (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT)
    Footprint.muIPV
    (mkIterListNilEq tyTwo tyTwo chkBrNil chkBrCons ktmTT
      ((mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI))

  let (acc, idCheckTranscriptCons) := addE acc [tyTwo, tyW2]
    (.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1)))
               (_band (.var 0) (check_transcript (.var 1))))
    Footprint.muIPV (
    let b := KTm.var 0
    let r := KTm.var 1
    let recTm := check_transcript r
    let pr := KTm.pair b recTm
    let pIdB := mkMapTwoId [tyW2] [chkIterBr] b
    let pBase := mkIterListConsCandBaseWith tyTwo tyTwo b r chkBrNil chkBrCons ktmTT pIdB
    let pFst := mkCong tyTwo (.case (.var 0) ktmFF (.snd (ktmShift (ktmShift pr)))) (.fst pr)
      (.ax (.d2Fst b recTm))
    let pSnd := mkCong tyTwo (.case (ktmShift b) ktmFF (.var 1)) (.snd pr)
      (.ax (.d2Snd b recTm))
    let prodIn := Ty.prod tyTwo tyW2
    let cand := iterStepCand (fList tyTwo) tyTwo (.inr .one prodIn (.pair b r)) chkStep ktmTT
    let pCandToRhs := mkEqChain tyTwo cand [pBase, pFst, pSnd]
    let pBound := KProof.lemma idNormTwoLeTT [_band b recTm]
    mkFinishIterCons tyTwo tyTwo b r chkBrNil chkBrCons ktmTT pCandToRhs pBound
  )

  -- ==========================================================================
  -- REQUIRED: coin_count_at_nil, coin_count_at_cons + coin_count helpers
  -- ==========================================================================
  let lenBrNil := ktmZeroN1
  let lenBrCons := ktmSucc (.snd (.var 0))
  let lenStep := KTm.case (.var 0) lenBrNil lenBrCons
  let ccIterBr := fun (cap : KTm) =>
    KTm.iter (fList tyCoin2) tyN1 (.var 0) (ktmRen (upRen Nat.succ) lenStep) (ktmShift cap)

  let (acc, idCoinCountAtNil) := addE acc [tyN1]
    (.eq tyN1 (coin_count_at (.var 0) (ktmNil tyCoin2)) ktmZeroN1)
    Footprint.muIPV (
    let cap := KTm.var 0
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 []))
      (.lemma idThreeLeNormN1 [cap])
    mkIterListNilEq tyCoin2 tyN1 lenBrNil lenBrCons cap pBound
  )

  let (acc, idCCMapTwo) := addE acc [tyN1, tyTwo]
    (.eq tyTwo (.map tyTwo [tyPCPVerifier] (.var 1) [ccIterBr (.var 0)]) (.var 1))
    Footprint.muIPV
    (mkMapTwoId [tyPCPVerifier] [ccIterBr (.var 0)] (.var 1))

  let (acc, idCCMapN1) := addE acc [tyN1, tyN1]
    (.eq tyN1 (.map tyN1 [tyPCPVerifier] (.var 1) [ccIterBr (.var 0)]) (.var 1))
    Footprint.muIPV
    (mkMapN1Id [tyPCPVerifier] [ccIterBr (.var 0)] (.var 1))

  let (acc, idCoinCountCandEq) := addE acc [tyN1, tyCoin2, tyPCPVerifier]
    (.eq tyN1
      (iterStepCand (fList tyCoin2) tyN1
        (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair (.var 1) (.var 2)))
        lenStep (.var 0))
      (ktmSucc (coin_count_at (.var 0) (.var 2))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let recTm := coin_count_at cap v
    let pr := KTm.pair c recTm
    let pIdC := mkClosedMapIdWith
      (fun n => .lemma idCCMapN1 [cap, n])
      (fun b => .lemma idCCMapTwo [cap, b])
      tyCoin2 [tyPCPVerifier] [ccIterBr cap] c
    let pBase := mkIterListConsCandBaseWith tyCoin2 tyN1 c v lenBrNil lenBrCons cap pIdC
    let pSnd := mkCong tyN1 (ktmSucc (.var 0)) (.snd pr) (.ax (.d2Snd c recTm))
    let cand := iterStepCand (fList tyCoin2) tyN1 (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair c v)) lenStep cap
    mkEqTrans tyN1 cand pBase pSnd
  )

  let (acc, idCoinCountNormLe) := addE acc [tyN1, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
          (.sub tyN1 tyN1 (.norm (coin_count_at (.var 0) (.var 1))) (.norm (.var 1))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (coin_count_at (.var 1) (.var 0))) (.norm (.var 0)))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      let cap := KTm.var 0
      .impI (.sub tyN1 tyN1 (.norm nilV) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (coin_count_at cap nilV) (.lemma idCoinCountAtNil [cap])
        let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 [])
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
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (mkTailNormLeCons tyCoin2 h t) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pSucc2LeCons := mkSucc2LeNormCons tyCoin2 (.norm recTm) h t pRecLeT
        let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (.norm rhs) (.lemma idNormSuccN1 [recTm])) pSucc2LeCons
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
        let pUnf := mkFinishIterCons tyCoin2 tyN1 h t lenBrNil lenBrCons cap
          (.lemma idCoinCountCandEq [cap, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (coin_count_at cap consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyCoin2 (.var 1) phi pNil pCons).getD .topI
  )

  let (acc, idCoinCountAtCons) := addE acc [tyN1, tyCoin2, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (coin_count_at (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))
                    (ktmSucc (coin_count_at (.var 0) (.var 2)))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let consCV := ktmCons tyCoin2 c v
    let recTm := coin_count_at cap v
    let rhs := ktmSucc recTm
    .impI (.sub tyN1 tyN1 (.norm consCV) cap) (
      let pVLeCap := mkLeTrans (.norm v) (.norm consCV) cap (mkTailNormLeCons tyCoin2 c v) (.hyp 0)
      let pRecLeV := KProof.impE (.lemma idCoinCountNormLe [cap, v]) pVLeCap
      let pSucc2LeCons := mkSucc2LeNormCons tyCoin2 (.norm recTm) c v pRecLeV
      let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consCV)))
        (mkEqSym tyN1 (.norm rhs) (.lemma idNormSuccN1 [recTm])) pSucc2LeCons
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consCV, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
      mkFinishIterCons tyCoin2 tyN1 c v lenBrNil lenBrCons cap
        (.lemma idCoinCountCandEq [cap, c, v]) pRhsLeNormCap
    )
  )

  let (acc, idCoinCountCapInv) := addE acc [tyN1, tyN1, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
      (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
            (.eq tyN1 (coin_count_at (.var 0) (.var 2)) (coin_count_at (.var 1) (.var 2)))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (coin_count_at (.var 1) (.var 0)) (coin_count_at (.var 2) (.var 0))))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilV) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilV) (.var 1))
          (mkEqTrans tyN1 (coin_count_at (.var 0) nilV)
            (.lemma idCoinCountAtNil [.var 0])
            (mkEqSym tyN1 (coin_count_at (.var 1) nilV) (.lemma idCoinCountAtNil [.var 1]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let consHT := ktmCons tyCoin2 h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pTLe := mkTailNormLeCons tyCoin2 h t
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 pTLe (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 pTLe (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma idCoinCountAtCons [cap1, h, t]) (.hyp 1)
          let pCong := mkCong tyN1 (ktmSucc (.var 0)) (coin_count_at cap1 t) pRecEq
          let pUnf2 := mkEqSym tyN1 (coin_count_at cap2 consHT)
            (.impE (.lemma idCoinCountAtCons [cap2, h, t]) (.hyp 0))
          mkEqChain tyN1 (coin_count_at cap1 consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyCoin2 (.var 2) phi pNil pCons).getD .topI
  )

  let (acc, idCoinCountNil) := addE acc []
    (.eq tyN1 (coin_count (ktmNil tyCoin2)) ktmZeroN1)
    Footprint.muIPV
    (.lemma idCoinCountAtNil [.norm (ktmNil tyCoin2)])

  let (acc, idCoinCountCons) := addE acc [tyCoin2, tyPCPVerifier]
    (.eq tyN1 (coin_count (ktmCons tyCoin2 (.var 0) (.var 1))) (ktmSucc (coin_count (.var 1))))
    Footprint.muIPV (
    let c := KTm.var 0
    let v := KTm.var 1
    let consCV := ktmCons tyCoin2 c v
    let capCons := KTm.norm consCV
    let capV := KTm.norm v
    let pUnf := KProof.impE (.lemma idCoinCountAtCons [capCons, c, v])
      ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE
      (.impE (.lemma idCoinCountCapInv [capCons, capV, v]) (mkTailNormLeCons tyCoin2 c v))
      ((mkSubReflOfTy tyN1 capV).getD .topI)
    mkEqTrans tyN1 (coin_count consCV) pUnf (mkCong tyN1 (ktmSucc (.var 0)) (coin_count_at capCons v) pCapEq)
  )

  -- ==========================================================================
  -- REQUIRED: extract_transcript_at_nil, extract_transcript_at_cons + helpers
  -- ==========================================================================
  let extBrNil := ktmNil tyTwo
  let extBrCons := fun (pi : KTm) =>
    ktmCons tyTwo (_evalCoin (ktmShift (ktmShift pi)) (.fst (.var 0))) (.snd (.var 0))
  let extStep := fun (pi : KTm) => KTm.case (.var 0) extBrNil (extBrCons pi)
  let extIterBr := fun (cap pi : KTm) =>
    KTm.iter (fList tyCoin2) tyW2 (.var 0) (ktmRen (upRen Nat.succ) (extStep pi)) (ktmShift cap)

  let (acc, idExtractAtNil) := addE acc [tyN1, tyW2]
    (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil tyCoin2)) (ktmNil tyTwo))
    Footprint.muIPV (
    let cap := KTm.var 0
    let pi := KTm.var 1
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm (ktmNil tyTwo)) (mkNormNilEq3 tyTwo))
      (.lemma idThreeLeNormN1 [cap])
    mkIterListNilEq tyCoin2 tyW2 extBrNil (extBrCons pi) cap pBound
  )

  let (acc, idExtMapTwo) := addE acc [tyN1, tyW2, tyTwo]
    (.eq tyTwo (.map tyTwo [tyPCPVerifier] (.var 2) [extIterBr (.var 0) (.var 1)]) (.var 2))
    Footprint.muIPV
    (mkMapTwoId [tyPCPVerifier] [extIterBr (.var 0) (.var 1)] (.var 2))

  let (acc, idExtMapN1) := addE acc [tyN1, tyW2, tyN1]
    (.eq tyN1 (.map tyN1 [tyPCPVerifier] (.var 2) [extIterBr (.var 0) (.var 1)]) (.var 2))
    Footprint.muIPV
    (mkMapN1Id [tyPCPVerifier] [extIterBr (.var 0) (.var 1)] (.var 2))

  let (acc, idExtractCandEq) := addE acc [tyN1, tyW2, tyCoin2, tyPCPVerifier]
    (.eq tyW2
      (iterStepCand (fList tyCoin2) tyW2
        (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair (.var 2) (.var 3)))
        (extStep (.var 1)) (.var 0))
      (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let pi := KTm.var 1
    let c := KTm.var 2
    let v := KTm.var 3
    let brC := extBrCons pi
    let step := extStep pi
    let recTm := extract_transcript_at cap pi v
    let pr := KTm.pair c recTm
    let pIdC := mkClosedMapIdWith
      (fun n => .lemma idExtMapN1 [cap, pi, n])
      (fun b => .lemma idExtMapTwo [cap, pi, b])
      tyCoin2 [tyPCPVerifier] [extIterBr cap pi] c
    let pBase := mkIterListConsCandBaseWith tyCoin2 tyW2 c v extBrNil brC cap pIdC
    let pFst := mkCong tyW2 (ktmCons tyTwo (_evalCoin (ktmShift pi) (.var 0)) (ktmShift (.snd pr))) (.fst pr)
      (.ax (.d2Fst c recTm))
    let pSnd := mkCong tyW2 (ktmCons tyTwo (ktmShift (_evalCoin pi c)) (.var 0)) (.snd pr)
      (.ax (.d2Snd c recTm))
    let cand := iterStepCand (fList tyCoin2) tyW2 (.inr .one (.prod tyCoin2 tyPCPVerifier) (.pair c v)) step cap
    mkEqChain tyW2 cand [pBase, pFst, pSnd]
  )

  let mkExtRhsLeCons := fun (pi c v recTm : KTm) (pRecLeV : KProof) =>
    let b := _evalCoin pi c
    let rhs := ktmCons tyTwo b recTm
    let consCV := ktmCons tyCoin2 c v
    let nRec := KTm.norm recTm
    let pN1 := mkNormConsEq tyTwo b recTm
    let pAdd1 := mkCong tyN1 (.add (.var 0) (ktmShift nRec)) (.norm b) (.lemma idNormTwo [b])
    let pAdd2 := KProof.ax (.n1AddSucc (ktmNat 1) nRec)
    let pAdd3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat 1) nRec) (.ax (.n1AddSucc ktmZeroN1 nRec))
    let pAdd4 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.add ktmZeroN1 nRec) (.ax (.n1AddZero nRec))
    let pBAddRec := mkEqChain tyN1 (.add (.norm b) nRec) [pAdd1, pAdd2, pAdd3, pAdd4]
    let pNormRhs := mkEqTrans tyN1 (.norm rhs) pN1
      (mkCong tyN1 (ktmSucc (ktmSucc (ktmSucc (.var 0)))) (.add (.norm b) nRec) pBAddRec)
    let pLe2 := mkSuccMono (ktmSucc nRec) (ktmSucc (.norm v)) (mkSuccMono nRec (.norm v) pRecLeV)
    let pLeCV := mkLeTrans (ktmSucc (ktmSucc nRec)) (ktmSucc (ktmSucc (.norm v))) (.add (.norm c) (.norm v))
      pLe2 (.lemma idTwoAddLeNormCoin [c, .norm v])
    let s2 := ktmSucc (ktmSucc nRec)
    let sumCV := KTm.add (.norm c) (.norm v)
    let pLe5 := mkSuccMono (ktmSucc (ktmSucc s2)) (ktmSucc (ktmSucc sumCV))
      (mkSuccMono (ktmSucc s2) (ktmSucc sumCV) (mkSuccMono s2 sumCV pLeCV))
    let pLeCons := KProof.eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc (ktmSucc (ktmSucc s2)))) (.var 0))
      (mkEqSym tyN1 (.norm consCV) (mkNormConsEq tyCoin2 c v)) pLe5
    KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consCV)))
      (mkEqSym tyN1 (.norm rhs) pNormRhs) pLeCons

  let (acc, idExtractNormLe) := addE acc [tyN1, tyW2, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
          (.sub tyN1 tyN1 (.norm (extract_transcript_at (.var 0) (.var 1) (.var 2))) (.norm (.var 2))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (extract_transcript_at (.var 1) (.var 2) (.var 0))) (.norm (.var 0)))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      let cap := KTm.var 0
      let pi := KTm.var 1
      .impI (.sub tyN1 tyN1 (.norm nilV) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (extract_transcript_at cap pi nilV) (.lemma idExtractAtNil [cap, pi])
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
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (mkTailNormLeCons tyCoin2 h t) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pRhsLeCons := mkExtRhsLeCons pi h t recTm pRecLeT
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
        let pUnf := mkFinishIterCons tyCoin2 tyW2 h t extBrNil (extBrCons pi) cap
          (.lemma idExtractCandEq [cap, pi, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyW2 (extract_transcript_at cap pi consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyCoin2 (.var 2) phi pNil pCons).getD .topI
  )

  let (acc, idExtractAtCons) := addE acc [tyN1, tyW2, tyCoin2, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmCons tyCoin2 (.var 2) (.var 3)))
                    (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3)))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let pi := KTm.var 1
    let c := KTm.var 2
    let v := KTm.var 3
    let consCV := ktmCons tyCoin2 c v
    let recTm := extract_transcript_at cap pi v
    let rhs := ktmCons tyTwo (_evalCoin pi c) recTm
    .impI (.sub tyN1 tyN1 (.norm consCV) cap) (
      let pVLeCap := mkLeTrans (.norm v) (.norm consCV) cap (mkTailNormLeCons tyCoin2 c v) (.hyp 0)
      let pRecLeV := KProof.impE (.lemma idExtractNormLe [cap, pi, v]) pVLeCap
      let pRhsLeCons := mkExtRhsLeCons pi c v recTm pRecLeV
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consCV, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
      mkFinishIterCons tyCoin2 tyW2 c v extBrNil (extBrCons pi) cap
        (.lemma idExtractCandEq [cap, pi, c, v]) pRhsLeNormCap
    )
  )

  let (acc, idExtractCapInv) := addE acc [tyN1, tyN1, tyW2, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 0))
      (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 1))
            (.eq tyW2 (extract_transcript_at (.var 0) (.var 2) (.var 3))
                      (extract_transcript_at (.var 1) (.var 2) (.var 3)))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyW2 (extract_transcript_at (.var 1) (.var 3) (.var 0))
                      (extract_transcript_at (.var 2) (.var 3) (.var 0))))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilV) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilV) (.var 1))
          (mkEqTrans tyW2 (extract_transcript_at (.var 0) (.var 2) nilV)
            (.lemma idExtractAtNil [.var 0, .var 2])
            (mkEqSym tyW2 (extract_transcript_at (.var 1) (.var 2) nilV)
              (.lemma idExtractAtNil [.var 1, .var 2]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let pi := KTm.var 4
      let consHT := ktmCons tyCoin2 h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pTLe := mkTailNormLeCons tyCoin2 h t
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 pTLe (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 pTLe (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma idExtractAtCons [cap1, pi, h, t]) (.hyp 1)
          let pCong := mkCong tyW2 (ktmCons tyTwo (ktmShift (_evalCoin pi h)) (.var 0))
            (extract_transcript_at cap1 pi t) pRecEq
          let pUnf2 := mkEqSym tyW2 (extract_transcript_at cap2 pi consHT)
            (.impE (.lemma idExtractAtCons [cap2, pi, h, t]) (.hyp 0))
          mkEqChain tyW2 (extract_transcript_at cap1 pi consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyCoin2 (.var 3) phi pNil pCons).getD .topI
  )

  let (acc, idExtractNil) := addE acc [tyW2]
    (.eq tyW2 (extract_transcript (.var 0) (ktmNil tyCoin2)) (ktmNil tyTwo))
    Footprint.muIPV
    (.lemma idExtractAtNil [.norm (ktmNil tyCoin2), .var 0])

  let (acc, idExtractCons) := addE acc [tyW2, tyCoin2, tyPCPVerifier]
    (.eq tyW2 (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))
              (ktmCons tyTwo (_evalCoin (.var 0) (.var 1)) (extract_transcript (.var 0) (.var 2))))
    Footprint.muIPV (
    let pi := KTm.var 0
    let c := KTm.var 1
    let v := KTm.var 2
    let consCV := ktmCons tyCoin2 c v
    let capCons := KTm.norm consCV
    let capV := KTm.norm v
    let pUnf := KProof.impE (.lemma idExtractAtCons [capCons, pi, c, v])
      ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE
      (.impE (.lemma idExtractCapInv [capCons, capV, pi, v]) (mkTailNormLeCons tyCoin2 c v))
      ((mkSubReflOfTy tyN1 capV).getD .topI)
    let pCong := mkCong tyW2 (ktmCons tyTwo (ktmShift (_evalCoin pi c)) (.var 0))
      (extract_transcript_at capCons pi v) pCapEq
    mkEqTrans tyW2 (extract_transcript pi consCV) pUnf pCong
  )

  -- ==========================================================================
  -- REQUIRED: w2_len_nil & w2_len_cons
  -- ==========================================================================
  let w2LenIterBr := fun (cap : KTm) =>
    KTm.iter (fList tyTwo) tyN1 (.var 0) (ktmRen (upRen Nat.succ) lenStep) (ktmShift cap)

  let (acc, idW2LenAtNil) := addE acc [tyN1]
    (.eq tyN1 (w2_len_at (.var 0) (ktmNil tyTwo)) ktmZeroN1)
    Footprint.muIPV (
    let cap := KTm.var 0
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 []))
      (.lemma idThreeLeNormN1 [cap])
    mkIterListNilEq tyTwo tyN1 lenBrNil lenBrCons cap pBound
  )

  let (acc, idW2LenCandEq) := addE acc [tyN1, tyTwo, tyW2]
    (.eq tyN1
      (iterStepCand (fList tyTwo) tyN1
        (.inr .one (.prod tyTwo tyW2) (.pair (.var 1) (.var 2)))
        lenStep (.var 0))
      (ktmSucc (w2_len_at (.var 0) (.var 2))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let recTm := w2_len_at cap r
    let pr := KTm.pair b recTm
    let pIdB := mkMapTwoId [tyW2] [w2LenIterBr cap] b
    let pBase := mkIterListConsCandBaseWith tyTwo tyN1 b r lenBrNil lenBrCons cap pIdB
    let pSnd := mkCong tyN1 (ktmSucc (.var 0)) (.snd pr) (.ax (.d2Snd b recTm))
    let cand := iterStepCand (fList tyTwo) tyN1 (.inr .one (.prod tyTwo tyW2) (.pair b r)) lenStep cap
    mkEqTrans tyN1 cand pBase pSnd
  )

  let (acc, idW2LenNormLe) := addE acc [tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
          (.sub tyN1 tyN1 (.norm (w2_len_at (.var 0) (.var 1))) (.norm (.var 1))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (w2_len_at (.var 1) (.var 0))) (.norm (.var 0)))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let cap := KTm.var 0
      .impI (.sub tyN1 tyN1 (.norm nilW) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (w2_len_at cap nilW) (.lemma idW2LenAtNil [cap])
        let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 [])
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
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (mkTailNormLeCons tyTwo h t) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pSucc2LeCons := mkSucc2LeNormCons tyTwo (.norm recTm) h t pRecLeT
        let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (.norm rhs) (.lemma idNormSuccN1 [recTm])) pSucc2LeCons
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
        let pUnf := mkFinishIterCons tyTwo tyN1 h t lenBrNil lenBrCons cap
          (.lemma idW2LenCandEq [cap, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (w2_len_at cap consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyTwo (.var 1) phi pNil pCons).getD .topI
  )

  let (acc, idW2LenAtCons) := addE acc [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (w2_len_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                    (ktmSucc (w2_len_at (.var 0) (.var 2)))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let consBR := ktmCons tyTwo b r
    let recTm := w2_len_at cap r
    let rhs := ktmSucc recTm
    .impI (.sub tyN1 tyN1 (.norm consBR) cap) (
      let pRLeCap := mkLeTrans (.norm r) (.norm consBR) cap (mkTailNormLeCons tyTwo b r) (.hyp 0)
      let pRecLeR := KProof.impE (.lemma idW2LenNormLe [cap, r]) pRLeCap
      let pSucc2LeCons := mkSucc2LeNormCons tyTwo (.norm recTm) b r pRecLeR
      let pRhsLeCons := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm consBR)))
        (mkEqSym tyN1 (.norm rhs) (.lemma idNormSuccN1 [recTm])) pSucc2LeCons
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consBR, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
      mkFinishIterCons tyTwo tyN1 b r lenBrNil lenBrCons cap
        (.lemma idW2LenCandEq [cap, b, r]) pRhsLeNormCap
    )
  )

  let (acc, idW2LenCapInv) := addE acc [tyN1, tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
      (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
            (.eq tyN1 (w2_len_at (.var 0) (.var 2)) (w2_len_at (.var 1) (.var 2)))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (w2_len_at (.var 1) (.var 0)) (w2_len_at (.var 2) (.var 0))))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilW) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilW) (.var 1))
          (mkEqTrans tyN1 (w2_len_at (.var 0) nilW)
            (.lemma idW2LenAtNil [.var 0])
            (mkEqSym tyN1 (w2_len_at (.var 1) nilW) (.lemma idW2LenAtNil [.var 1]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let consHT := ktmCons tyTwo h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pTLe := mkTailNormLeCons tyTwo h t
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 pTLe (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 pTLe (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma idW2LenAtCons [cap1, h, t]) (.hyp 1)
          let pCong := mkCong tyN1 (ktmSucc (.var 0)) (w2_len_at cap1 t) pRecEq
          let pUnf2 := mkEqSym tyN1 (w2_len_at cap2 consHT)
            (.impE (.lemma idW2LenAtCons [cap2, h, t]) (.hyp 0))
          mkEqChain tyN1 (w2_len_at cap1 consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyTwo (.var 2) phi pNil pCons).getD .topI
  )

  let (acc, idW2LenNil) := addE acc []
    (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)
    Footprint.muIPV
    (.lemma idW2LenAtNil [.norm (ktmNil tyTwo)])

  let (acc, idW2LenCons) := addE acc [tyTwo, tyW2]
    (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))
    Footprint.muIPV (
    let b := KTm.var 0
    let r := KTm.var 1
    let consBR := ktmCons tyTwo b r
    let capCons := KTm.norm consBR
    let capR := KTm.norm r
    let pUnf := KProof.impE (.lemma idW2LenAtCons [capCons, b, r])
      ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE
      (.impE (.lemma idW2LenCapInv [capCons, capR, r]) (mkTailNormLeCons tyTwo b r))
      ((mkSubReflOfTy tyN1 capR).getD .topI)
    mkEqTrans tyN1 (w2_len consBR) pUnf (mkCong tyN1 (ktmSucc (.var 0)) (w2_len_at capCons r) pCapEq)
  )

  -- ==========================================================================
  -- REQUIRED: count_tt_nil & count_tt_cons
  -- ==========================================================================
  let cntBrNil := ktmZeroN1
  let cntBrCons := KTm.case (.fst (.var 0)) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let cntStep := KTm.case (.var 0) cntBrNil cntBrCons
  let cntIterBr := fun (cap : KTm) =>
    KTm.iter (fList tyTwo) tyN1 (.var 0) (ktmRen (upRen Nat.succ) cntStep) (ktmShift cap)

  let (acc, idCountTtAtNil) := addE acc [tyN1]
    (.eq tyN1 (count_tt_at (.var 0) (ktmNil tyTwo)) ktmZeroN1)
    Footprint.muIPV (
    let cap := KTm.var 0
    let pBound := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (.norm cap)))
      (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 []))
      (.lemma idThreeLeNormN1 [cap])
    mkIterListNilEq tyTwo tyN1 cntBrNil cntBrCons cap pBound
  )

  let (acc, idCountTtCandEq) := addE acc [tyN1, tyTwo, tyW2]
    (.eq tyN1
      (iterStepCand (fList tyTwo) tyN1
        (.inr .one (.prod tyTwo tyW2) (.pair (.var 1) (.var 2)))
        cntStep (.var 0))
      (.case (.var 1) (ktmShift (count_tt_at (.var 0) (.var 2)))
                      (ktmSucc (ktmShift (count_tt_at (.var 0) (.var 2))))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let recTm := count_tt_at cap r
    let pr := KTm.pair b recTm
    let pIdB := mkMapTwoId [tyW2] [cntIterBr cap] b
    let pBase := mkIterListConsCandBaseWith tyTwo tyN1 b r cntBrNil cntBrCons cap pIdB
    let pFst := mkCong tyN1
      (.case (.var 0) (.snd (ktmShift (ktmShift pr))) (ktmSucc (.snd (ktmShift (ktmShift pr)))))
      (.fst pr) (.ax (.d2Fst b recTm))
    let pSnd := mkCong tyN1
      (.case (ktmShift b) (.var 1) (ktmSucc (.var 1)))
      (.snd pr) (.ax (.d2Snd b recTm))
    let cand := iterStepCand (fList tyTwo) tyN1 (.inr .one (.prod tyTwo tyW2) (.pair b r)) cntStep cap
    mkEqChain tyN1 cand [pBase, pFst, pSnd]
  )

  let mkCntRhsLeSucc2 := fun (b recTm : KTm) =>
    let nRec := KTm.norm recTm
    let s2 := ktmSucc (ktmSucc nRec)
    let motive := KFm.sub tyN1 tyN1
      (.norm (.case (.var 0) (ktmShift (ktmShift recTm)) (ktmSucc (ktmShift (ktmShift recTm)))))
      (ktmShift s2)
    let pFF :=
      let pBeta := KProof.ax (.d3BetaL .one .unit (ktmShift recTm) (ktmSucc (ktmShift recTm)))
      let pNorm := mkCong tyN1 (.norm (.var 0))
        (.case ktmFF (ktmShift recTm) (ktmSucc (ktmShift recTm))) pBeta
      let pLe := mkLeTrans nRec (ktmSucc nRec) s2
        (.lemma idLeSucc [nRec]) (.lemma idLeSucc [ktmSucc nRec])
      KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift s2))
        (mkEqSym tyN1 (.norm (.case ktmFF (ktmShift recTm) (ktmSucc (ktmShift recTm)))) pNorm) pLe
    let pTT :=
      let pBeta := KProof.ax (.d3BetaR .one .unit (ktmShift recTm) (ktmSucc (ktmShift recTm)))
      let pNorm := mkEqTrans tyN1
        (.norm (.case ktmTT (ktmShift recTm) (ktmSucc (ktmShift recTm))))
        (mkCong tyN1 (.norm (.var 0)) (.case ktmTT (ktmShift recTm) (ktmSucc (ktmShift recTm))) pBeta)
        (.lemma idNormSuccN1 [recTm])
      let pRefl := (mkSubReflOfTy tyN1 s2).getD .topI
      KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift s2))
        (mkEqSym tyN1 (.norm (.case ktmTT (ktmShift recTm) (ktmSucc (ktmShift recTm)))) pNorm) pRefl
    mkTwoCases b motive pFF pTT

  let (acc, idCountTtNormLe) := addE acc [tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
          (.sub tyN1 tyN1 (.norm (count_tt_at (.var 0) (.var 1))) (.norm (.var 1))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
                       (.sub tyN1 tyN1 (.norm (count_tt_at (.var 1) (.var 0))) (.norm (.var 0)))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let cap := KTm.var 0
      .impI (.sub tyN1 tyN1 (.norm nilW) cap) (
        let pEq1 := mkCong tyN1 (.norm (.var 0)) (count_tt_at cap nilW) (.lemma idCountTtAtNil [cap])
        let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma idNormZeroN1 [])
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
        let pTLeCap := mkLeTrans (.norm t) (.norm consHT) cap (mkTailNormLeCons tyTwo h t) (.hyp 0)
        let pRecLeT := KProof.impE (.hyp 1) pTLeCap
        let pRhsLeCons := mkLeTrans (.norm rhs) (ktmSucc (ktmSucc (.norm recTm))) (.norm consHT)
          (mkCntRhsLeSucc2 h recTm) (mkSucc2LeNormCons tyTwo (.norm recTm) h t pRecLeT)
        let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
          [(.norm consHT, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
        let pUnf := mkFinishIterCons tyTwo tyN1 h t cntBrNil cntBrCons cap
          (.lemma idCountTtCandEq [cap, h, t]) pRhsLeNormCap
        .eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm consHT)))
          (mkEqSym tyN1 (count_tt_at cap consHT) pUnf) pRhsLeCons
      )
    (mkListInd tyTwo (.var 1) phi pNil pCons).getD .topI
  )

  let (acc, idCountTtAtCons) := addE acc [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (count_tt_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                    (.case (.var 1) (ktmShift (count_tt_at (.var 0) (.var 2)))
                                    (ktmSucc (ktmShift (count_tt_at (.var 0) (.var 2)))))))
    Footprint.muIPV (
    let cap := KTm.var 0
    let b := KTm.var 1
    let r := KTm.var 2
    let consBR := ktmCons tyTwo b r
    let recTm := count_tt_at cap r
    let rhs := KTm.case b (ktmShift recTm) (ktmSucc (ktmShift recTm))
    .impI (.sub tyN1 tyN1 (.norm consBR) cap) (
      let pRLeCap := mkLeTrans (.norm r) (.norm consBR) cap (mkTailNormLeCons tyTwo b r) (.hyp 0)
      let pRecLeR := KProof.impE (.lemma idCountTtNormLe [cap, r]) pRLeCap
      let pRhsLeCons := mkLeTrans (.norm rhs) (ktmSucc (ktmSucc (.norm recTm))) (.norm consBR)
        (mkCntRhsLeSucc2 b recTm) (mkSucc2LeNormCons tyTwo (.norm recTm) b r pRecLeR)
      let pRhsLeNormCap := mkLeChain (.norm rhs) pRhsLeCons
        [(.norm consBR, cap, .hyp 0), (cap, .norm cap, .lemma idN1LeNormSelf [cap])]
      mkFinishIterCons tyTwo tyN1 b r cntBrNil cntBrCons cap
        (.lemma idCountTtCandEq [cap, b, r]) pRhsLeNormCap
    )
  )

  let (acc, idCountTtCapInv) := addE acc [tyN1, tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
      (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
            (.eq tyN1 (count_tt_at (.var 0) (.var 2)) (count_tt_at (.var 1) (.var 2)))))
    Footprint.muIPV (
    let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (count_tt_at (.var 1) (.var 0)) (count_tt_at (.var 2) (.var 0))))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      .impI (.sub tyN1 tyN1 (.norm nilW) (.var 0))
        (.impI (.sub tyN1 tyN1 (.norm nilW) (.var 1))
          (mkEqTrans tyN1 (count_tt_at (.var 0) nilW)
            (.lemma idCountTtAtNil [.var 0])
            (mkEqSym tyN1 (count_tt_at (.var 1) nilW) (.lemma idCountTtAtNil [.var 1]))))
    let pCons : KProof :=
      let t := KTm.var 0
      let h := KTm.var 1
      let cap1 := KTm.var 2
      let cap2 := KTm.var 3
      let consHT := ktmCons tyTwo h t
      .impI (.sub tyN1 tyN1 (.norm consHT) cap1)
        (.impI (.sub tyN1 tyN1 (.norm consHT) cap2) (
          let pTLe := mkTailNormLeCons tyTwo h t
          let pT1 := mkLeTrans (.norm t) (.norm consHT) cap1 pTLe (.hyp 1)
          let pT2 := mkLeTrans (.norm t) (.norm consHT) cap2 pTLe (.hyp 0)
          let pRecEq := KProof.impE (.impE (.hyp 2) pT1) pT2
          let pUnf1 := KProof.impE (.lemma idCountTtAtCons [cap1, h, t]) (.hyp 1)
          let pCong := mkCong tyN1 (.case (ktmShift h) (.var 1) (ktmSucc (.var 1)))
            (count_tt_at cap1 t) pRecEq
          let pUnf2 := mkEqSym tyN1 (count_tt_at cap2 consHT)
            (.impE (.lemma idCountTtAtCons [cap2, h, t]) (.hyp 0))
          mkEqChain tyN1 (count_tt_at cap1 consHT) [pUnf1, pCong, pUnf2]
        ))
    (mkListInd tyTwo (.var 2) phi pNil pCons).getD .topI
  )

  let (acc, idCountTtNil) := addE acc []
    (.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1)
    Footprint.muIPV
    (.lemma idCountTtAtNil [.norm (ktmNil tyTwo)])

  let (acc, idCountTtCons) := addE acc [tyTwo, tyW2]
    (.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
              (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1))))))
    Footprint.muIPV (
    let b := KTm.var 0
    let r := KTm.var 1
    let consBR := ktmCons tyTwo b r
    let capCons := KTm.norm consBR
    let capR := KTm.norm r
    let pUnf := KProof.impE (.lemma idCountTtAtCons [capCons, b, r])
      ((mkSubReflOfTy tyN1 capCons).getD .topI)
    let pCapEq := KProof.impE
      (.impE (.lemma idCountTtCapInv [capCons, capR, r]) (mkTailNormLeCons tyTwo b r))
      ((mkSubReflOfTy tyN1 capR).getD .topI)
    let pCong := mkCong tyN1 (.case (ktmShift b) (.var 1) (ktmSucc (.var 1)))
      (count_tt_at capCons r) pCapEq
    mkEqTrans tyN1 (count_tt consBR) pUnf pCong
  )

  -- ==========================================================================
  -- W2 Structural Properties & REQUIRED PCP Theorems
  -- ==========================================================================
  let (acc, idW2CountLeLen) := addE acc [tyW2]
    (.sub tyN1 tyN1 (count_tt (.var 0)) (w2_len (.var 0)))
    Footprint.muIPV (
    let phi := KFm.sub tyN1 tyN1 (count_tt (.var 0)) (w2_len (.var 0))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let pRefl0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
      let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) ktmZeroN1)
        (mkEqSym tyN1 (count_tt nilW) (.lemma idCountTtNil [])) pRefl0
      .eqE (.sub tyN1 tyN1 (count_tt nilW) (.var 0))
        (mkEqSym tyN1 (w2_len nilW) (.lemma idW2LenNil [])) p1
    let pCons : KProof :=
      let r := KTm.var 0
      let b := KTm.var 1
      let motive := KFm.sub tyN1 tyN1
        (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
        (w2_len (ktmCons tyTwo (.var 0) (.var 1)))
      let pFF :=
        let cFF := ktmCons tyTwo ktmFF r
        let pCnt := mkEqTrans tyN1 (count_tt cFF) (.lemma idCountTtCons [ktmFF, r])
          (.ax (.d3BetaL .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLen := KProof.lemma idW2LenCons [ktmFF, r]
        let pLe := mkLeTrans (count_tt r) (w2_len r) (ktmSucc (w2_len r))
          (.hyp 0) (.lemma idLeSucc [w2_len r])
        let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (w2_len r))))
          (mkEqSym tyN1 (count_tt cFF) pCnt) pLe
        KProof.eqE (.sub tyN1 tyN1 (ktmShift (count_tt cFF)) (.var 0))
          (mkEqSym tyN1 (w2_len cFF) pLen) p1
      let pTT :=
        let cTT := ktmCons tyTwo ktmTT r
        let pCnt := mkEqTrans tyN1 (count_tt cTT) (.lemma idCountTtCons [ktmTT, r])
          (.ax (.d3BetaR .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLen := KProof.lemma idW2LenCons [ktmTT, r]
        let pLe := mkSuccMono (count_tt r) (w2_len r) (.hyp 0)
        let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (w2_len r))))
          (mkEqSym tyN1 (count_tt cTT) pCnt) pLe
        KProof.eqE (.sub tyN1 tyN1 (ktmShift (count_tt cTT)) (.var 0))
          (mkEqSym tyN1 (w2_len cTT) pLen) p1
      mkTwoCases b motive pFF pTT
    (mkListInd tyTwo (.var 0) phi pNil pCons).getD .topI
  )

  let (acc, idW2CheckIff) := addE acc [tyW2]
    (kfmIff (.eq tyTwo (check_transcript (.var 0)) ktmTT)
            (.eq tyN1 (count_tt (.var 0)) (w2_len (.var 0))))
    Footprint.muIPV (
    let phi := kfmIff (.eq tyTwo (check_transcript (.var 0)) ktmTT)
                      (.eq tyN1 (count_tt (.var 0)) (w2_len (.var 0)))
    let nilW := ktmNil tyTwo
    let pNil : KProof :=
      let fwd := KProof.impI (.eq tyTwo (check_transcript nilW) ktmTT)
        (mkEqTrans tyN1 (count_tt nilW) (.lemma idCountTtNil [])
          (mkEqSym tyN1 (w2_len nilW) (.lemma idW2LenNil [])))
      let bwd := KProof.impI (.eq tyN1 (count_tt nilW) (w2_len nilW))
        (.lemma idCheckTranscriptNil [])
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
          (.lemma idCheckTranscriptCons [ktmFF, r])
          (.ax (.d3BetaL .one .unit ktmFF (ktmShift (check_transcript r))))
        let pCntFF := mkEqTrans tyN1 (count_tt cFF)
          (.lemma idCountTtCons [ktmFF, r])
          (.ax (.d3BetaL .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLenFF := KProof.lemma idW2LenCons [ktmFF, r]
        let fwd := KProof.impI (.eq tyTwo (check_transcript cFF) ktmTT) (
          let pFFEqTT := mkEqTrans tyTwo ktmFF (mkEqSym tyTwo (check_transcript cFF) pChkFF) (.hyp 0)
          .botE (.eq tyN1 (count_tt cFF) (w2_len cFF)) (.impE (.ax (.d3Disj .unit .unit)) pFFEqTT)
        )
        let bwd := KProof.impI (.eq tyN1 (count_tt cFF) (w2_len cFF)) (
          let pCntEqSucc := mkEqChain tyN1 (count_tt r)
            [mkEqSym tyN1 (count_tt cFF) pCntFF, .hyp 0, pLenFF]
          let pSuccLe := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (w2_len r)))
            pCntEqSucc (.lemma idW2CountLeLen [r])
          .botE (.eq tyTwo (check_transcript cFF) ktmTT)
            (.impE (.lemma idNotSuccLeSelf [w2_len r]) pSuccLe)
        )
        .andI fwd bwd
      let pTT : KProof :=
        let cTT := ktmCons tyTwo ktmTT r
        let pChkTT := mkEqTrans tyTwo (check_transcript cTT)
          (.lemma idCheckTranscriptCons [ktmTT, r])
          (.ax (.d3BetaR .one .unit ktmFF (ktmShift (check_transcript r))))
        let pCntTT := mkEqTrans tyN1 (count_tt cTT)
          (.lemma idCountTtCons [ktmTT, r])
          (.ax (.d3BetaR .one .unit (ktmShift (count_tt r)) (ktmSucc (ktmShift (count_tt r)))))
        let pLenTT := KProof.lemma idW2LenCons [ktmTT, r]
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
          let pCntEqLen := KProof.impE (.lemma idSuccInj [count_tt r, w2_len r]) pSuccEq
          let pChkR := KProof.impE (.andE2 (.hyp 1)) pCntEqLen
          mkEqTrans tyTwo (check_transcript cTT) pChkTT pChkR
        )
        .andI fwd bwd
      mkTwoCases b motive pFF pTT
    (mkListInd tyTwo (.var 0) phi pNil pCons).getD .topI
  )

  -- REQUIRED: transcript_len
  let (acc, idTranscriptLen) := addE acc [tyW2, tyPCPVerifier]
    (.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
    Footprint.muIPV (
    let phi := KFm.eq tyN1 (w2_len (extract_transcript (.var 1) (.var 0))) (coin_count (.var 0))
    let nilV := ktmNil tyCoin2
    let pNil : KProof :=
      let pi := KTm.var 0
      let p1 := mkCong tyN1 (w2_len (.var 0)) (extract_transcript pi nilV) (.lemma idExtractNil [pi])
      let p2 := KProof.lemma idW2LenNil []
      let p3 := mkEqSym tyN1 (coin_count nilV) (.lemma idCoinCountNil [])
      mkEqChain tyN1 (w2_len (extract_transcript pi nilV)) [p1, p2, p3]
    let pCons : KProof :=
      let v := KTm.var 0
      let c := KTm.var 1
      let pi := KTm.var 2
      let consCV := ktmCons tyCoin2 c v
      let p1 := mkCong tyN1 (w2_len (.var 0)) (extract_transcript pi consCV) (.lemma idExtractCons [pi, c, v])
      let p2 := KProof.lemma idW2LenCons [_evalCoin pi c, extract_transcript pi v]
      let p3 := mkCong tyN1 (ktmSucc (.var 0)) (w2_len (extract_transcript pi v)) (.hyp 0)
      let p4 := mkEqSym tyN1 (coin_count consCV) (.lemma idCoinCountCons [c, v])
      mkEqChain tyN1 (w2_len (extract_transcript pi consCV)) [p1, p2, p3, p4]
    (mkListInd tyCoin2 (.var 1) phi pNil pCons).getD .topI
  )

  -- REQUIRED: accept_le_coins
  let (acc, idAcceptLeCoins) := addE acc [tyW2, tyPCPVerifier]
    (.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
    Footprint.muIPV (
    let pi := KTm.var 0
    let v := KTm.var 1
    let tr := extract_transcript pi v
    .eqE (.sub tyN1 tyN1 (ktmShift (count_tt tr)) (.var 0))
      (.lemma idTranscriptLen [pi, v])
      (.lemma idW2CountLeLen [tr])
  )

  -- REQUIRED: transcript_accepts_iff
  let (acc, idTranscriptAcceptsIff) := addE acc [tyW2, tyPCPVerifier]
    (.and (.imp (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)
                (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))))
          (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
                (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)))
    Footprint.muIPV (
    let pi := KTm.var 0
    let v := KTm.var 1
    let tr := extract_transcript pi v
    let motive := kfmIff
      (.eq tyTwo (ktmShift (check_transcript tr)) ktmTT)
      (.eq tyN1 (ktmShift (count_tt tr)) (.var 0))
    .eqE motive (.lemma idTranscriptLen [pi, v]) (.lemma idW2CheckIff [tr])
  )

  -- REQUIRED: pcp_soundness_rejects_np
  let (acc, idPcpSoundness) := addE acc [tyW2, tyCoin2, tyPCPVerifier]
    (.imp (.sub tyN1 tyN1
            (.add (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))))
                  (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))))
            (coin_count (ktmCons tyCoin2 (.var 1) (.var 2))))
          (kfmNot (.eq tyTwo (check_transcript (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) ktmTT)))
    Footprint.muIPV (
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
        let pAEqM := KProof.impE (.andE1 (.lemma idTranscriptAcceptsIff [pi, bigV])) (.hyp 0)
        let pMMLeM := KProof.eqE (.sub tyN1 tyN1 (.add (.var 0) (.var 0)) (ktmShift m)) pAEqM (.hyp 1)
        let pMEqSK := KProof.lemma idCoinCountCons [c, v]
        let pSKSKLeSK := KProof.eqE (.sub tyN1 tyN1 (.add (.var 0) (.var 0)) (.var 0)) pMEqSK pMMLeM
        let pSKLe := KProof.lemma idLeAddL [k, sk]
        let pSSKLe := mkSuccMono sk (.add k sk) pSKLe
        let pSSKLeAdd := KProof.eqE (.sub tyN1 tyN1 (ktmShift (ktmSucc sk)) (.var 0))
          (mkEqSym tyN1 (.add sk sk) (.ax (.n1AddSucc k sk))) pSSKLe
        let pSSKLeSK := mkLeTrans (ktmSucc sk) (.add sk sk) sk pSSKLeAdd pSKSKLeSK
        .impE (.lemma idNotSuccLeSelf [sk]) pSSKLeSK
      )
    )
  )

  -- REQUIRED: pcp_np_witness_kpt (budget Footprint.muPV)
  let (acc, idPcpWitnessKpt) := addE acc [tyPCPVerifier]
    (.exists_ tyW2
      (.forall_ tyW2
        (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
              (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2)))
                    (.eq tyTwo (check_transcript (.var 1)) ktmTT)))))
    Footprint.muPV (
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
      let pLen := KProof.lemma idTranscriptLen [pi, v]
      let pChk := KProof.impE (.andE2 (.lemma idTranscriptAcceptsIff [pi, v])) (.hyp 0)
      let pEx := KProof.existsI tyW2 qBodyInGpi yPi (.andI pLen pChk)
      let pBot := KProof.impE (.hyp 1) pEx
      .botE (.and (.eq tyN1 (w2_len (ktmNil tyTwo)) (coin_count v))
                  (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT)) pBot
    let noForall := KProof.forallI tyW2
      (.impI (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
             noImpBody)
    let branchNo := KProof.existsI tyW2 goalBody (ktmNil tyTwo) noForall
    .orE (.lem exPhi) branchYes branchNo
  )

  (revEntries acc.rev [], {
    extract_transcript_at_nil := idExtractAtNil
    extract_transcript_at_cons := idExtractAtCons
    coin_count_at_nil := idCoinCountAtNil
    coin_count_at_cons := idCoinCountAtCons
    check_transcript_nil := idCheckTranscriptNil
    check_transcript_cons := idCheckTranscriptCons
    w2_len_nil := idW2LenNil
    w2_len_cons := idW2LenCons
    count_tt_nil := idCountTtNil
    count_tt_cons := idCountTtCons
    transcript_len := idTranscriptLen
    accept_le_coins := idAcceptLeCoins
    transcript_accepts_iff := idTranscriptAcceptsIff
    pcp_soundness_rejects_np := idPcpSoundness
    pcp_np_witness_kpt := idPcpWitnessKpt
  })

private def p1Entries : List KThmEntry := buildP1Module.1
private def p1Ids : P1Ids := buildP1Module.2

private theorem p1_valid : ModuleValid p1Entries :=
  checkModule_sound p1Entries rfl

private def nthEntryGoal : List KThmEntry → Nat → Prop
  | [], _ => True
  | e :: _, 0 =>
      match e.budget with
      | some b => NDPrv b e.ctx [] e.goal
      | none   => True
  | _ :: es, i + 1 => nthEntryGoal es i

private theorem extractAt : ∀ (es : List KThmEntry) (i : Nat), ModuleValid es → nthEntryGoal es i
  | [], _, _ => trivial
  | e :: _, 0, hm => by
      have h1 := hm.1
      cases hb : e.budget with
      | none => simp [nthEntryGoal, hb]
      | some b =>
          simp only [nthEntryGoal, hb] at h1 ⊢
          exact h1.2.2
  | _ :: es, i + 1, hm => extractAt es i hm.2

-- ============================================================================
-- Exported Theorems
-- ============================================================================

theorem extract_transcript_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyW2] []
      (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil tyCoin2)) (ktmNil tyTwo)) :=
  extractAt p1Entries p1Ids.extract_transcript_at_nil p1_valid

theorem extract_transcript_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyW2, tyCoin2, tyPCPVerifier] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmCons tyCoin2 (.var 2) (.var 3)))
                      (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3))))) :=
  extractAt p1Entries p1Ids.extract_transcript_at_cons p1_valid

theorem coin_count_at_nil :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (coin_count_at (.var 0) (ktmNil tyCoin2)) ktmZeroN1) :=
  extractAt p1Entries p1Ids.coin_count_at_nil p1_valid

theorem coin_count_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyCoin2, tyPCPVerifier] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 1) (.var 2))) (.var 0))
            (.eq tyN1 (coin_count_at (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))
                      (ktmSucc (coin_count_at (.var 0) (.var 2))))) :=
  extractAt p1Entries p1Ids.coin_count_at_cons p1_valid

theorem check_transcript_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT) :=
  extractAt p1Entries p1Ids.check_transcript_nil p1_valid

theorem check_transcript_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1)))
                 (_band (.var 0) (check_transcript (.var 1)))) :=
  extractAt p1Entries p1Ids.check_transcript_cons p1_valid

theorem w2_len_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  extractAt p1Entries p1Ids.w2_len_nil p1_valid

theorem w2_len_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  extractAt p1Entries p1Ids.w2_len_cons p1_valid

theorem count_tt_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1) :=
  extractAt p1Entries p1Ids.count_tt_nil p1_valid

theorem count_tt_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
                (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1)))))) :=
  extractAt p1Entries p1Ids.count_tt_cons p1_valid

theorem transcript_len :
    NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] []
      (.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) :=
  extractAt p1Entries p1Ids.transcript_len p1_valid

theorem accept_le_coins :
    NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] []
      (.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) :=
  extractAt p1Entries p1Ids.accept_le_coins p1_valid

theorem transcript_accepts_iff :
    NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] []
      (.and (.imp (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)
                  (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))))
            (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
                  (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT))) :=
  extractAt p1Entries p1Ids.transcript_accepts_iff p1_valid

theorem pcp_soundness_rejects_np :
    NDPrv Footprint.muIPV [tyW2, tyCoin2, tyPCPVerifier] []
      (.imp (.sub tyN1 tyN1
              (.add (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))))
                    (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))))
              (coin_count (ktmCons tyCoin2 (.var 1) (.var 2))))
            (kfmNot (.eq tyTwo (check_transcript (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) ktmTT))) :=
  extractAt p1Entries p1Ids.pcp_soundness_rejects_np p1_valid

theorem pcp_np_witness_kpt :
    NDPrv Footprint.muPV [tyPCPVerifier] []
      (.exists_ tyW2
        (.forall_ tyW2
          (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
                (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2)))
                      (.eq tyTwo (check_transcript (.var 1)) ktmTT))))) :=
  extractAt p1Entries p1Ids.pcp_np_witness_kpt p1_valid
