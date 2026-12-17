import MuPVLean
open MuPVLean

-- ============================================================================
-- 1. Object-Level Macros
-- ============================================================================

def bnot (x : KTm) : KTm :=
  .case x ktmTT ktmFF

def bor (a b : KTm) : KTm :=
  .case a (ktmShift b) ktmTT

def bnor (a b : KTm) : KTm :=
  bnot (bor a b)

def stepSwap : KTm :=
  .case (.var 0) ktmLeaf (ktmNode (.snd (.var 0)) (.fst (.var 0)))

def swap_tree_b (t b : KTm) : KTm :=
  .iter fPureTree tyPureTree t stepSwap b

def swap_tree (t : KTm) : KTm :=
  swap_tree_b t t

def stepEvalNor (vShifted : KTm) : KTm :=
  .case (.var 0) (ktmShift vShifted) (bnor (.fst (.var 0)) (.snd (.var 0)))

def eval_nor (v t : KTm) : KTm :=
  .iter fPureTree tyTwo t (stepEvalNor (ktmShift v)) ktmFF

-- ============================================================================
-- 2. Proof Helpers
-- ============================================================================

private def prodPt : Ty :=
  .prod tyPureTree tyPureTree

private def unfPt : Ty :=
  unfoldMu fPureTree

private def eqChainGo (sig : Ty) : KTm → List (KTm × KProof) → KProof
  | s, []            => .eqI s
  | _, [(_, p)]      => p
  | s, (m, p) :: rst => mkEqTrans sig s p (eqChainGo sig m rst)

private def bVal : Bool → KTm
  | false => ktmFF
  | true  => ktmTT

private def proveBnorEval (a b : Bool) : KProof :=
  let ta := bVal a
  let tb := bVal b
  let pBor : KProof :=
    if a then .ax (.d3BetaR .one .unit tb ktmTT)
    else .ax (.d3BetaL .one .unit tb ktmTT)
  let pBnot1 := mkCong tyTwo (bnot (.var 0)) (bor ta tb) pBor
  let pBnot2 : KProof :=
    if (a || b) then .ax (.d3BetaR .one .unit ktmTT ktmFF)
    else .ax (.d3BetaL .one .unit ktmTT ktmFF)
  mkEqTrans tyTwo (bnor ta tb) pBnot1 pBnot2

-- ============================================================================
-- 3. N1 Arithmetic & Basic PureTree Entries (IDs 0..7)
-- ============================================================================

-- ID 0: m + 0 = m
private def eAddZeroR : KThmEntry :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let pBase := KProof.ax (.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc : KProof :=
    let axStep := KProof.ax (.n1AddSucc k ktmZeroN1)
    let congSucc := mkCong tyN1 (ktmSucc (.var 0)) (.add k ktmZeroN1) (.hyp 0)
    mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1) axStep congSucc
  { ctx := [tyN1], goal := kfmSubst0 m phi, budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- ID 1: m + succ n = succ (m + n)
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
    mkEqTrans tyN1 (.add (ktmSucc k) (ktmSucc nInStep)) p1
      (mkEqTrans tyN1 (ktmSucc (.add k (ktmSucc nInStep))) p2 p3)
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- ID 2: m + n = n + m
private def eAddComm : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nShifted := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) nShifted) (.add nShifted (.var 0))
  let pBase : KProof :=
    let p1 := KProof.ax (.n1AddZero (.var 1))
    let p2 := mkEqSym tyN1 (.add (.var 1) ktmZeroN1) (.lemma 0 [.var 1])
    mkEqTrans tyN1 (.add ktmZeroN1 (.var 1)) p1 p2
  let k := KTm.var 0
  let nInStep := KTm.var 2
  let pSucc : KProof :=
    let p1 := KProof.ax (.n1AddSucc k nInStep)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k nInStep) (.hyp 0)
    let p3 := mkEqSym tyN1 (.add nInStep (ktmSucc k)) (.lemma 1 [nInStep, k])
    mkEqTrans tyN1 (.add (ktmSucc k) nInStep) p1
      (mkEqTrans tyN1 (ktmSucc (.add k nInStep)) p2 p3)
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m n) (.add n m)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- ID 3: .var 1 <= .var 0 -> succ (.var 1) <= succ (.var 0)
private def eSuccLeMonoSwapped : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 0))
                     (.sub tyN1 tyN1 (ktmSucc (.var 2)) (ktmSucc (.var 0)))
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
    let succKLeSuccSuccK :=
      let s3 := KProof.ax (.s3R .one (ktmSucc k) (ktmSucc k))
      let rfl := (mkSubReflOfTy tyN1 (ktmSucc k)).getD .topI
      let subInr := KProof.impE (.andE2 s3) (.orI2 .bot rfl)
      let s4s := KProof.ax (.s4 fN1 (ktmSucc k) (.inr .one tyN1 (ktmSucc k)))
      .impE (.andE2 s4s) (.orI2 (.eq tyN1 (ktmSucc k) (ktmSucc (ktmSucc k))) subInr)
    let brSub := KProof.impE (.ax (.s5Trans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))))
      (.andI (.impE (.hyp 3) (.hyp 0)) succKLeSuccSuccK)
    let brSum := KProof.orE hOr2 brBot brSub
    .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq brSum)
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 1) (.var 0))
                 (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind (.var 0) phi pBase pSucc).getD .topI }

-- ID 4: m <= n -> succ m <= succ n
private def eSuccLeMono : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 0) (.var 1))
                 (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
  , budget := some Footprint.muIPV
  , proof := .lemma 3 [.var 1, .var 0] }

-- ID 5: [c, a, b : N1] |- a <= b -> c + a <= c + b
private def eAddLeMonoR : KThmEntry :=
  let c := KTm.var 0
  let a := KTm.var 1
  let b := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 3))
                     (.sub tyN1 tyN1 (.add (.var 0) (.var 2)) (.add (.var 0) (.var 3)))
  let pBase : KProof :=
    let pAddL := mkEqSym tyN1 (.add ktmZeroN1 a) (.ax (.n1AddZero a))
    let pAddR := mkEqSym tyN1 (.add ktmZeroN1 b) (.ax (.n1AddZero b))
    let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift b)) pAddL (.hyp 0)
    let p2 := KProof.eqE (.sub tyN1 tyN1 (ktmShift (.add ktmZeroN1 a)) (.var 0)) pAddR p1
    .impI (.sub tyN1 tyN1 a b) p2
  let pSucc : KProof :=
    let k := KTm.var 0
    let aS := KTm.var 2
    let bS := KTm.var 3
    let pIH := KProof.impE (.hyp 1) (.hyp 0) -- k + aS <= k + bS
    let pSuccLe := KProof.impE (.lemma 4 [.add k aS, .add k bS]) pIH -- succ(k+aS) <= succ(k+bS)
    let eqL := mkEqSym tyN1 (.add (ktmSucc k) aS) (.ax (.n1AddSucc k aS))
    let eqR := mkEqSym tyN1 (.add (ktmSucc k) bS) (.ax (.n1AddSucc k bS))
    let p1 := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (.add k bS)))) eqL pSuccLe
    let p2 := KProof.eqE (.sub tyN1 tyN1 (ktmShift (.add (ktmSucc k) aS)) (.var 0)) eqR p1
    .impI (.sub tyN1 tyN1 aS bS) p2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 a b) (.sub tyN1 tyN1 (.add c a) (.add c b))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind c phi pBase pSucc).getD .topI }

-- ID 6: [a', b', a, b : N1] |- a' <= a -> b' <= b -> a' + b' <= b + a
private def eAddLeSwap : KThmEntry :=
  let a' := KTm.var 0
  let b' := KTm.var 1
  let a := KTm.var 2
  let b := KTm.var 3
  let prf : KProof :=
    let p1 := KProof.impE (.lemma 5 [a', b', b]) (.hyp 0) -- a' + b' <= a' + b
    let pComm := KProof.lemma 2 [a', b] -- a' + b = b + a'
    let p2 := KProof.eqE (.sub tyN1 tyN1 (ktmShift (.add a' b')) (.var 0)) pComm p1 -- a' + b' <= b + a'
    let p3 := KProof.impE (.lemma 5 [b, a', a]) (.hyp 1) -- b + a' <= b + a
    let pFin := KProof.impE (.ax (.s5Trans (.add a' b') (.add b a') (.add b a))) (.andI p2 p3)
    .impI (.sub tyN1 tyN1 a' a) (.impI (.sub tyN1 tyN1 b' b) pFin)
  { ctx := [tyN1, tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 a' a) (.imp (.sub tyN1 tyN1 b' b) (.sub tyN1 tyN1 (.add a' b') (.add b a)))
  , budget := some Footprint.muIPV
  , proof := prf }

-- ID 7: [l, r : PureTree] |- norm (ktmNode l r) = succ (succ (succ (add (norm l) (norm r))))
private def eNodeNorm : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let p1 := KProof.ax (.n2In fPureTree (.inr .one prodPt (.pair l r)))
  let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr .one prodPt (.pair l r)))
    (.ax (.n2Inr .one (.pair l r)))
  let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm (.pair l r)) (.ax (.n2Pair l r))
  let target := ktmSucc (ktmSucc (ktmSucc (.add (.norm l) (.norm r))))
  let prf := eqChainGo tyN1 (.norm (ktmNode l r))
    [ (ktmSucc (.norm (.inr .one prodPt (.pair l r))), p1)
    , (ktmSucc (ktmSucc (.norm (.pair l r))), p2)
    , (target, p3) ]
  { ctx := [tyPureTree, tyPureTree]
  , goal := .eq tyN1 (.norm (ktmNode l r)) target
  , budget := some Footprint.muIPV
  , proof := prf }

-- ============================================================================
-- 4. Boolean & eval_nor Entries (IDs 8..12)
-- ============================================================================

-- ID 8: [v : Two] |- norm v = 2
private def eTwoNormEq : KThmEntry :=
  let v := KTm.var 0
  let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
  let pFF :=
    let p1 := KProof.ax (.n2Inl .one .unit)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit)
    mkEqTrans tyN1 (.norm ktmFF) p1 p2
  let pTT :=
    let p1 := KProof.ax (.n2Inr .one .unit)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit)
    mkEqTrans tyN1 (.norm ktmTT) p1 p2
  { ctx := [tyTwo]
  , goal := .eq tyN1 (.norm v) (ktmNat 2)
  , budget := some Footprint.muIPV
  , proof := mkTwoCases v motive pFF pTT }

-- ID 9: [v : Two] |- norm v <= norm ktmFF
private def eTwoNormLeFF : KThmEntry :=
  let v := KTm.var 0
  let pEq := mkEqTrans tyN1 (.norm v) (.lemma 8 [v]) (mkEqSym tyN1 (.norm ktmFF) (.lemma 8 [ktmFF]))
  let pRefl := (mkSubReflOfTy tyN1 (.norm v)).getD .topI
  { ctx := [tyTwo]
  , goal := .sub tyN1 tyN1 (.norm v) (.norm ktmFF)
  , budget := some Footprint.muIPV
  , proof := .eqE (.sub tyN1 tyN1 (ktmShift (.norm v)) (.var 0)) pEq pRefl }

-- ID 10: [x, y : Two] |- bnor x y = bnor y x
private def eBnorComm : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let mkSubCase (a : Bool) : KProof :=
    let ta := bVal a
    let motiveY := KFm.eq tyTwo (bnor ta (.var 0)) (bnor (.var 0) ta)
    let mkLeaf (b : Bool) : KProof :=
      let tb := bVal b
      let p1 := proveBnorEval a b
      let p2 := proveBnorEval b a
      mkEqTrans tyTwo (bnor ta tb) p1 (mkEqSym tyTwo (bnor tb ta) p2)
    mkTwoCases y motiveY (mkLeaf false) (mkLeaf true)
  let motiveX := KFm.eq tyTwo (bnor (.var 0) (.var 2)) (bnor (.var 2) (.var 0))
  { ctx := [tyTwo, tyTwo]
  , goal := .eq tyTwo (bnor x y) (bnor y x)
  , budget := some Footprint.muIPV
  , proof := mkTwoCases x motiveX (mkSubCase false) (mkSubCase true) }

-- ID 11: [v : Two] |- eval_nor v ktmLeaf = v
private def eEvalNorLeaf_parts :
    KProof × KProof × KProof × KProof × KProof × KProof × KProof × KThmEntry :=
  let v := KTm.var 0
  let vLeaf := KTm.inl .one prodPt .unit
  let step := stepEvalNor (ktmShift v)
  let cand := iterStepCand fPureTree tyTwo vLeaf step ktmFF
  let iterBranch := KTm.iter fPureTree tyTwo (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift ktmFF)
  let mapped := KTm.map fPureTree [tyPureTree] vLeaf [iterBranch]
  let pSumL := KProof.ax (.d5SumL .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterBranch] .unit)
  let pOne := mkCong (.sum .one (.prod tyTwo tyTwo)) (.inl .one (.prod tyTwo tyTwo) (.var 0))
    (.map .one [tyPureTree] .unit [iterBranch]) (.ax (.d5One [tyPureTree] [iterBranch]))
  let pMapped := mkEqTrans (.sum .one (.prod tyTwo tyTwo)) mapped pSumL pOne
  let pCand1 := mkCong tyTwo step mapped pMapped
  let pBetaL := KProof.ax (.d3BetaL (.prod tyTwo tyTwo) .unit (ktmShift v) (bnor (.fst (.var 0)) (.snd (.var 0))))
  let pCand := mkEqTrans tyTwo cand pCand1 pBetaL
  let pIter := KProof.impE (.ax (.i1 fPureTree tyTwo vLeaf step ktmFF)) (.lemma 9 [cand])
  let entry : KThmEntry :=
    { ctx := [tyTwo]
    , goal := .eq tyTwo (eval_nor v ktmLeaf) v
    , budget := some Footprint.muIPV
    , proof := mkEqTrans tyTwo (eval_nor v ktmLeaf) pIter pCand }
  (pSumL, pOne, pMapped, pCand1, pBetaL, pCand, pIter, entry)

private def eEvalNorLeaf : KThmEntry :=
  eEvalNorLeaf_parts.2.2.2.2.2.2.2

-- ID 12: [v : Two, l, r : PureTree] |- eval_nor v (ktmNode l r) = bnor (eval_nor v l) (eval_nor v r)
private def eEvalNorNode : KThmEntry :=
  let v := KTm.var 0
  let l := KTm.var 1
  let r := KTm.var 2
  let vNode := KTm.inr .one prodPt (.pair l r)
  let step := stepEvalNor (ktmShift v)
  let cand := iterStepCand fPureTree tyTwo vNode step ktmFF
  let iterBranch := KTm.iter fPureTree tyTwo (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift ktmFF)
  let mapped := KTm.map fPureTree [tyPureTree] vNode [iterBranch]
  let prodTwo := Ty.prod tyTwo tyTwo
  let sumTwo := Ty.sum .one prodTwo
  let pSumR := KProof.ax (.d5SumR .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterBranch] (.pair l r))
  let pProd := KProof.ax (.d5Prod (.var 0) (.var 0) [tyPureTree] [iterBranch] l r)
  let pVarL := KProof.ax (.d5Var [tyPureTree] [iterBranch] 0 l)
  let pVarR := KProof.ax (.d5Var [tyPureTree] [iterBranch] 0 r)
  let mapL := KTm.map (.var 0) [tyPureTree] l [iterBranch]
  let mapR := KTm.map (.var 0) [tyPureTree] r [iterBranch]
  let pPair1 := mkCong prodTwo (.pair (.var 0) (ktmShift mapR)) mapL pVarL
  let pPair2 := mkCong prodTwo (.pair (ktmShift (eval_nor v l)) (.var 0)) mapR pVarR
  let pPair := eqChainGo prodTwo (.map (.prod (.var 0) (.var 0)) [tyPureTree] (.pair l r) [iterBranch])
    [ (.pair mapL mapR, pProd)
    , (.pair (eval_nor v l) mapR, pPair1)
    , (.pair (eval_nor v l) (eval_nor v r), pPair2) ]
  let pInr := mkCong sumTwo (.inr .one prodTwo (.var 0))
    (.map (.prod (.var 0) (.var 0)) [tyPureTree] (.pair l r) [iterBranch]) pPair
  let pMapped := mkEqTrans sumTwo mapped pSumR pInr
  let pCand1 := mkCong tyTwo step mapped pMapped
  let pairEv := KTm.pair (eval_nor v l) (eval_nor v r)
  let pBetaR := KProof.ax (.d3BetaR .one pairEv (ktmShift v) (bnor (.fst (.var 0)) (.snd (.var 0))))
  let pFst := KProof.ax (.d2Fst (eval_nor v l) (eval_nor v r))
  let pSnd := KProof.ax (.d2Snd (eval_nor v l) (eval_nor v r))
  let pBnor1 := mkCong tyTwo (bnor (.var 0) (ktmShift (.snd pairEv))) (.fst pairEv) pFst
  let pBnor2 := mkCong tyTwo (bnor (ktmShift (eval_nor v l)) (.var 0)) (.snd pairEv) pSnd
  let pCand := eqChainGo tyTwo cand
    [ (.case (.inr .one prodTwo pairEv) (ktmShift v) (bnor (.fst (.var 0)) (.snd (.var 0))), pCand1)
    , (bnor (.fst pairEv) (.snd pairEv), pBetaR)
    , (bnor (eval_nor v l) (.snd pairEv), pBnor1)
    , (bnor (eval_nor v l) (eval_nor v r), pBnor2) ]
  let pIter := KProof.impE (.ax (.i1 fPureTree tyTwo vNode step ktmFF)) (.lemma 9 [cand])
  { ctx := [tyTwo, tyPureTree, tyPureTree]
  , goal := .eq tyTwo (eval_nor v (ktmNode l r)) (bnor (eval_nor v l) (eval_nor v r))
  , budget := some Footprint.muIPV
  , proof := mkEqTrans tyTwo (eval_nor v (ktmNode l r)) pIter pCand }

-- ============================================================================
-- 5. PureTree Substructure & swap_tree Entries (IDs 13..20)
-- ============================================================================

-- ID 13: [l, r : PureTree] |- l <= ktmNode l r
private def eNodeSubL : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let s2Ax := KProof.ax (.s2 l l r)
  let lRefl := (mkSubReflOfTy tyPureTree l).getD .topI
  let lSubPair := KProof.impE (.andE2 s2Ax) (.orI1 (.orI2 .bot lRefl) (.sub tyPureTree tyPureTree l r))
  let s3rAx := KProof.ax (.s3R .one l (.pair l r))
  let lSubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot lSubPair)
  let s4Ax := KProof.ax (.s4 fPureTree l (.inr .one prodPt (.pair l r)))
  let prf := KProof.impE (.andE2 s4Ax) (.orI2 (.eq tyPureTree l (ktmNode l r)) lSubInr)
  { ctx := [tyPureTree, tyPureTree]
  , goal := .sub tyPureTree tyPureTree l (ktmNode l r)
  , budget := some Footprint.muIPV
  , proof := prf }

-- ID 14: [l, r : PureTree] |- r <= ktmNode l r
private def eNodeSubR : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let s2Ax := KProof.ax (.s2 r l r)
  let rRefl := (mkSubReflOfTy tyPureTree r).getD .topI
  let rSubPair := KProof.impE (.andE2 s2Ax) (.orI2 (.or .bot (.sub tyPureTree tyPureTree r l)) rRefl)
  let s3rAx := KProof.ax (.s3R .one r (.pair l r))
  let rSubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot rSubPair)
  let s4Ax := KProof.ax (.s4 fPureTree r (.inr .one prodPt (.pair l r)))
  let prf := KProof.impE (.andE2 s4Ax) (.orI2 (.eq tyPureTree r (ktmNode l r)) rSubInr)
  { ctx := [tyPureTree, tyPureTree]
  , goal := .sub tyPureTree tyPureTree r (ktmNode l r)
  , budget := some Footprint.muIPV
  , proof := prf }

-- ID 15: [b : PureTree] |- ktmLeaf <= b -> swap_tree_b ktmLeaf b = ktmLeaf
private def eSwapBLeaf : KThmEntry :=
  let b := KTm.var 0
  let vLeaf := KTm.inl .one prodPt .unit
  let cand := iterStepCand fPureTree tyPureTree vLeaf stepSwap b
  let iterBranch := KTm.iter fPureTree tyPureTree (.var 0) (ktmRen (upRen Nat.succ) stepSwap) (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vLeaf [iterBranch]
  let pSumL := KProof.ax (.d5SumL .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterBranch] .unit)
  let pOne := mkCong unfPt (.inl .one prodPt (.var 0))
    (.map .one [tyPureTree] .unit [iterBranch]) (.ax (.d5One [tyPureTree] [iterBranch]))
  let pMapped := mkEqTrans unfPt mapped pSumL pOne
  let pCand1 := mkCong tyPureTree stepSwap mapped pMapped
  let pBetaL := KProof.ax (.d3BetaL prodPt .unit ktmLeaf (ktmNode (.snd (.var 0)) (.fst (.var 0))))
  let pCand := mkEqTrans tyPureTree cand pCand1 pBetaL
  let pLeafNormLeB := KProof.impE (.ax (.s5NormMono ktmLeaf b)) (.hyp 0)
  let pCandNormLeB := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm b)))
    (mkEqSym tyPureTree cand pCand) pLeafNormLeB
  let pIter := KProof.impE (.ax (.i1 fPureTree tyPureTree vLeaf stepSwap b)) pCandNormLeB
  let prf := .impI (.sub tyPureTree tyPureTree ktmLeaf b) (mkEqTrans tyPureTree (swap_tree_b ktmLeaf b) pIter pCand)
  { ctx := [tyPureTree]
  , goal := .imp (.sub tyPureTree tyPureTree ktmLeaf b) (.eq tyPureTree (swap_tree_b ktmLeaf b) ktmLeaf)
  , budget := some Footprint.muIPV
  , proof := prf }

-- Shared step builder for swap_tree_b (ktmNode l r) b
private def mkSwapNodeStep (l r b : KTm) (pNormL pNormR pNodeLeB : KProof) : KProof × KProof :=
  let sL := swap_tree_b l b
  let sR := swap_tree_b r b
  let vNode := KTm.inr .one prodPt (.pair l r)
  let cand := iterStepCand fPureTree tyPureTree vNode stepSwap b
  let iterBranch := KTm.iter fPureTree tyPureTree (.var 0) (ktmRen (upRen Nat.succ) stepSwap) (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vNode [iterBranch]
  let pSumR := KProof.ax (.d5SumR .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterBranch] (.pair l r))
  let pProd := KProof.ax (.d5Prod (.var 0) (.var 0) [tyPureTree] [iterBranch] l r)
  let pVarL := KProof.ax (.d5Var [tyPureTree] [iterBranch] 0 l)
  let pVarR := KProof.ax (.d5Var [tyPureTree] [iterBranch] 0 r)
  let mapL := KTm.map (.var 0) [tyPureTree] l [iterBranch]
  let mapR := KTm.map (.var 0) [tyPureTree] r [iterBranch]
  let pPair1 := mkCong prodPt (.pair (.var 0) (ktmShift mapR)) mapL pVarL
  let pPair2 := mkCong prodPt (.pair (ktmShift sL) (.var 0)) mapR pVarR
  let pPair := eqChainGo prodPt (.map (.prod (.var 0) (.var 0)) [tyPureTree] (.pair l r) [iterBranch])
    [ (.pair mapL mapR, pProd)
    , (.pair sL mapR, pPair1)
    , (.pair sL sR, pPair2) ]
  let pInr := mkCong unfPt (.inr .one prodPt (.var 0))
    (.map (.prod (.var 0) (.var 0)) [tyPureTree] (.pair l r) [iterBranch]) pPair
  let pMapped := mkEqTrans unfPt mapped pSumR pInr
  let pCand1 := mkCong tyPureTree stepSwap mapped pMapped
  let pairSw := KTm.pair sL sR
  let pBetaR := KProof.ax (.d3BetaR .one pairSw ktmLeaf (ktmNode (.snd (.var 0)) (.fst (.var 0))))
  let pSnd := KProof.ax (.d2Snd sL sR)
  let pFst := KProof.ax (.d2Fst sL sR)
  let pNode1 := mkCong tyPureTree (ktmNode (.var 0) (ktmShift (.fst pairSw))) (.snd pairSw) pSnd
  let pNode2 := mkCong tyPureTree (ktmNode (ktmShift sR) (.var 0)) (.fst pairSw) pFst
  let pCand := eqChainGo tyPureTree cand
    [ (.case (.inr .one prodPt pairSw) ktmLeaf (ktmNode (.snd (.var 0)) (.fst (.var 0))), pCand1)
    , (ktmNode (.snd pairSw) (.fst pairSw), pBetaR)
    , (ktmNode sR (.fst pairSw), pNode1)
    , (ktmNode sR sL, pNode2) ]
  let pAddLe := KProof.impE (.impE (.lemma 6 [.norm sR, .norm sL, .norm r, .norm l]) pNormR) pNormL
  let pS1 := KProof.impE (.lemma 4 [.add (.norm sR) (.norm sL), .add (.norm l) (.norm r)]) pAddLe
  let pS2 := KProof.impE (.lemma 4 [ktmSucc (.add (.norm sR) (.norm sL)), ktmSucc (.add (.norm l) (.norm r))]) pS1
  let pS3 := KProof.impE (.lemma 4 [ktmSucc (ktmSucc (.add (.norm sR) (.norm sL))), ktmSucc (ktmSucc (.add (.norm l) (.norm r)))]) pS2
  let pNormSwapped := KProof.lemma 7 [sR, sL]
  let pNormOrig := KProof.lemma 7 [l, r]
  let rhsSucc3 := ktmSucc (ktmSucc (ktmSucc (.add (.norm l) (.norm r))))
  let pLhs := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift rhsSucc3))
    (mkEqSym tyN1 (.norm (ktmNode sR sL)) pNormSwapped) pS3
  let pSwappedNormLe := KProof.eqE (.sub tyN1 tyN1 (ktmShift (.norm (ktmNode sR sL))) (.var 0))
    (mkEqSym tyN1 (.norm (ktmNode l r)) pNormOrig) pLhs
  let pOrigNormLeB := KProof.impE (.ax (.s5NormMono (ktmNode l r) b)) pNodeLeB
  let pSwappedNormLeB := KProof.impE (.ax (.s5Trans (.norm (ktmNode sR sL)) (.norm (ktmNode l r)) (.norm b)))
    (.andI pSwappedNormLe pOrigNormLeB)
  let pCandNormLeB := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm b)))
    (mkEqSym tyPureTree cand pCand) pSwappedNormLeB
  let pIter := KProof.impE (.ax (.i1 fPureTree tyPureTree vNode stepSwap b)) pCandNormLeB
  let pSwapEq := mkEqTrans tyPureTree (swap_tree_b (ktmNode l r) b) pIter pCand
  (pSwapEq, pSwappedNormLe)

-- ID 16: [x, b : PureTree] |- x <= b -> norm (swap_tree_b x b) <= norm x
private def eSwapBNormLe : KThmEntry :=
  let x := KTm.var 0
  let b := KTm.var 1
  let phi := KFm.imp (.sub tyPureTree tyPureTree (.var 0) (.var 2))
                     (.sub tyN1 tyN1 (.norm (swap_tree_b (.var 0) (.var 2))) (.norm (.var 0)))
  let pLeaf : KProof :=
    let pEq := KProof.impE (.lemma 15 [b]) (.hyp 0)
    let pRefl := (mkSubReflOfTy tyN1 (.norm ktmLeaf)).getD .topI
    let pLe := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm ktmLeaf)))
      (mkEqSym tyPureTree (swap_tree_b ktmLeaf b) pEq) pRefl
    .impI (.sub tyPureTree tyPureTree ktmLeaf b) pLe
  let pNodeBody : KProof :=
    let r := KTm.var 0
    let l := KTm.var 1
    let bS := KTm.var 3
    let lLeNode := KProof.lemma 13 [l, r]
    let rLeNode := KProof.lemma 14 [l, r]
    let lLeB := KProof.impE (.ax (.s5Trans l (ktmNode l r) bS)) (.andI lLeNode (.hyp 0))
    let rLeB := KProof.impE (.ax (.s5Trans r (ktmNode l r) bS)) (.andI rLeNode (.hyp 0))
    let pNormL := KProof.impE (.hyp 2) lLeB
    let pNormR := KProof.impE (.hyp 1) rLeB
    let (pSwapEq, pSwappedNormLe) := mkSwapNodeStep l r bS pNormL pNormR (.hyp 0)
    let pFin := KProof.eqE (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm (ktmNode l r))))
      (mkEqSym tyPureTree (swap_tree_b (ktmNode l r) bS) pSwapEq) pSwappedNormLe
    .impI (.sub tyPureTree tyPureTree (ktmNode l r) bS) pFin
  { ctx := [tyPureTree, tyPureTree]
  , goal := .imp (.sub tyPureTree tyPureTree x b) (.sub tyN1 tyN1 (.norm (swap_tree_b x b)) (.norm x))
  , budget := some Footprint.muIPV
  , proof := (mkPureTreeInd x phi pLeaf pNodeBody).getD .topI }

-- ID 17: [l, r, b : PureTree] |- ktmNode l r <= b -> swap_tree_b (ktmNode l r) b = ktmNode (swap_tree_b r b) (swap_tree_b l b)
private def eSwapBNode : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b := KTm.var 2
  let lLeNode := KProof.lemma 13 [l, r]
  let rLeNode := KProof.lemma 14 [l, r]
  let lLeB := KProof.impE (.ax (.s5Trans l (ktmNode l r) b)) (.andI lLeNode (.hyp 0))
  let rLeB := KProof.impE (.ax (.s5Trans r (ktmNode l r) b)) (.andI rLeNode (.hyp 0))
  let pNormL := KProof.impE (.lemma 16 [l, b]) lLeB
  let pNormR := KProof.impE (.lemma 16 [r, b]) rLeB
  let (pSwapEq, _) := mkSwapNodeStep l r b pNormL pNormR (.hyp 0)
  { ctx := [tyPureTree, tyPureTree, tyPureTree]
  , goal := .imp (.sub tyPureTree tyPureTree (ktmNode l r) b)
                 (.eq tyPureTree (swap_tree_b (ktmNode l r) b) (ktmNode (swap_tree_b r b) (swap_tree_b l b)))
  , budget := some Footprint.muIPV
  , proof := .impI (.sub tyPureTree tyPureTree (ktmNode l r) b) pSwapEq }

-- ID 18: [x, b1, b2 : PureTree] |- x <= b1 -> x <= b2 -> swap_tree_b x b1 = swap_tree_b x b2
private def eSwapBIrrel : KThmEntry :=
  let x := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let phi := KFm.imp (.sub tyPureTree tyPureTree (.var 0) (.var 2))
    (.imp (.sub tyPureTree tyPureTree (.var 0) (.var 3))
          (.eq tyPureTree (swap_tree_b (.var 0) (.var 2)) (swap_tree_b (.var 0) (.var 3))))
  let pLeaf : KProof :=
    let p1 := KProof.impE (.lemma 15 [b1]) (.hyp 1)
    let p2 := KProof.impE (.lemma 15 [b2]) (.hyp 0)
    let pEq := mkEqTrans tyPureTree (swap_tree_b ktmLeaf b1) p1 (mkEqSym tyPureTree (swap_tree_b ktmLeaf b2) p2)
    .impI (.sub tyPureTree tyPureTree ktmLeaf b1) (.impI (.sub tyPureTree tyPureTree ktmLeaf b2) pEq)
  let pNodeBody : KProof :=
    let r := KTm.var 0
    let l := KTm.var 1
    let b1S := KTm.var 3
    let b2S := KTm.var 4
    let lLeNode := KProof.lemma 13 [l, r]
    let rLeNode := KProof.lemma 14 [l, r]
    let lLeB1 := KProof.impE (.ax (.s5Trans l (ktmNode l r) b1S)) (.andI lLeNode (.hyp 1))
    let lLeB2 := KProof.impE (.ax (.s5Trans l (ktmNode l r) b2S)) (.andI lLeNode (.hyp 0))
    let rLeB1 := KProof.impE (.ax (.s5Trans r (ktmNode l r) b1S)) (.andI rLeNode (.hyp 1))
    let rLeB2 := KProof.impE (.ax (.s5Trans r (ktmNode l r) b2S)) (.andI rLeNode (.hyp 0))
    let eqL := KProof.impE (KProof.impE (.hyp 3) lLeB1) lLeB2
    let eqR := KProof.impE (KProof.impE (.hyp 2) rLeB1) rLeB2
    let pStep1 := KProof.impE (.lemma 17 [l, r, b1S]) (.hyp 1)
    let pStep2 := KProof.impE (.lemma 17 [l, r, b2S]) (.hyp 0)
    let pCong1 := mkCong tyPureTree (ktmNode (.var 0) (ktmShift (swap_tree_b l b1S))) (swap_tree_b r b1S) eqR
    let pCong2 := mkCong tyPureTree (ktmNode (ktmShift (swap_tree_b r b2S)) (.var 0)) (swap_tree_b l b1S) eqL
    let pEq := eqChainGo tyPureTree (swap_tree_b (ktmNode l r) b1S)
      [ (ktmNode (swap_tree_b r b1S) (swap_tree_b l b1S), pStep1)
      , (ktmNode (swap_tree_b r b2S) (swap_tree_b l b1S), pCong1)
      , (ktmNode (swap_tree_b r b2S) (swap_tree_b l b2S), pCong2)
      , (swap_tree_b (ktmNode l r) b2S, mkEqSym tyPureTree (swap_tree_b (ktmNode l r) b2S) pStep2) ]
    .impI (.sub tyPureTree tyPureTree (ktmNode l r) b1S)
      (.impI (.sub tyPureTree tyPureTree (ktmNode l r) b2S) pEq)
  { ctx := [tyPureTree, tyPureTree, tyPureTree]
  , goal := .imp (.sub tyPureTree tyPureTree x b1)
                 (.imp (.sub tyPureTree tyPureTree x b2) (.eq tyPureTree (swap_tree_b x b1) (swap_tree_b x b2)))
  , budget := some Footprint.muIPV
  , proof := (mkPureTreeInd x phi pLeaf pNodeBody).getD .topI }

-- ID 19: [] |- swap_tree ktmLeaf = ktmLeaf
private def eSwapTreeLeaf : KThmEntry :=
  let leafRefl := (mkSubReflOfTy tyPureTree ktmLeaf).getD .topI
  { ctx := []
  , goal := .eq tyPureTree (swap_tree ktmLeaf) ktmLeaf
  , budget := some Footprint.muIPV
  , proof := KProof.impE (.lemma 15 [ktmLeaf]) leafRefl }

-- ID 20: [l, r : PureTree] |- swap_tree (ktmNode l r) = ktmNode (swap_tree r) (swap_tree l)
private def eSwapTreeNode : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let nodeRefl := (mkSubReflOfTy tyPureTree (ktmNode l r)).getD .topI
  let lRefl := (mkSubReflOfTy tyPureTree l).getD .topI
  let rRefl := (mkSubReflOfTy tyPureTree r).getD .topI
  let p1 := KProof.impE (.lemma 17 [l, r, ktmNode l r]) nodeRefl
  let pIrrelR := KProof.impE (KProof.impE (.lemma 18 [r, ktmNode l r, r]) (.lemma 14 [l, r])) rRefl
  let pIrrelL := KProof.impE (KProof.impE (.lemma 18 [l, ktmNode l r, l]) (.lemma 13 [l, r])) lRefl
  let pCong1 := mkCong tyPureTree (ktmNode (.var 0) (ktmShift (swap_tree_b l (ktmNode l r))))
    (swap_tree_b r (ktmNode l r)) pIrrelR
  let pCong2 := mkCong tyPureTree (ktmNode (ktmShift (swap_tree r)) (.var 0))
    (swap_tree_b l (ktmNode l r)) pIrrelL
  let prf := eqChainGo tyPureTree (swap_tree (ktmNode l r))
    [ (ktmNode (swap_tree_b r (ktmNode l r)) (swap_tree_b l (ktmNode l r)), p1)
    , (ktmNode (swap_tree r) (swap_tree_b l (ktmNode l r)), pCong1)
    , (ktmNode (swap_tree r) (swap_tree l), pCong2) ]
  { ctx := [tyPureTree, tyPureTree]
  , goal := .eq tyPureTree (swap_tree (ktmNode l r)) (ktmNode (swap_tree r) (swap_tree l))
  , budget := some Footprint.muIPV
  , proof := prf }

-- ============================================================================
-- 6. Soundness of Mirroring for NOR Evaluation (ID 21)
-- ============================================================================

-- ID 21: [v : Two, t : PureTree] |- eval_nor v (swap_tree t) = eval_nor v t
private def eEvalNorSwapSound : KThmEntry :=
  let v := KTm.var 0
  let t := KTm.var 1
  let phi := KFm.eq tyTwo (eval_nor (.var 1) (swap_tree (.var 0))) (eval_nor (.var 1) (.var 0))
  let pLeaf : KProof :=
    mkCong tyTwo (eval_nor (ktmShift v) (.var 0)) (swap_tree ktmLeaf) (.lemma 19 [])
  let pNodeBody : KProof :=
    let r := KTm.var 0
    let l := KTm.var 1
    let vS := KTm.var 2
    let p1 := mkCong tyTwo (eval_nor (ktmShift vS) (.var 0)) (swap_tree (ktmNode l r)) (.lemma 20 [l, r])
    let p2 := KProof.lemma 12 [vS, swap_tree r, swap_tree l]
    let p3 := mkCong tyTwo (bnor (.var 0) (ktmShift (eval_nor vS (swap_tree l)))) (eval_nor vS (swap_tree r)) (.hyp 0)
    let p4 := mkCong tyTwo (bnor (ktmShift (eval_nor vS r)) (.var 0)) (eval_nor vS (swap_tree l)) (.hyp 1)
    let p5 := KProof.lemma 10 [eval_nor vS r, eval_nor vS l]
    let p6 := mkEqSym tyTwo (eval_nor vS (ktmNode l r)) (.lemma 12 [vS, l, r])
    eqChainGo tyTwo (eval_nor vS (swap_tree (ktmNode l r)))
      [ (eval_nor vS (ktmNode (swap_tree r) (swap_tree l)), p1)
      , (bnor (eval_nor vS (swap_tree r)) (eval_nor vS (swap_tree l)), p2)
      , (bnor (eval_nor vS r) (eval_nor vS (swap_tree l)), p3)
      , (bnor (eval_nor vS r) (eval_nor vS l), p4)
      , (bnor (eval_nor vS l) (eval_nor vS r), p5)
      , (eval_nor vS (ktmNode l r), p6) ]
  { ctx := [tyTwo, tyPureTree]
  , goal := .eq tyTwo (eval_nor v (swap_tree t)) (eval_nor v t)
  , budget := some Footprint.muIPV
  , proof := (mkPureTreeInd t phi pLeaf pNodeBody).getD .topI }

-- ============================================================================
-- 7. Module Check & Exported Theorems
-- ============================================================================

private def solutionEntries : List KThmEntry :=
  [ eAddZeroR          -- 0
  , eAddSuccR          -- 1
  , eAddComm           -- 2
  , eSuccLeMonoSwapped -- 3
  , eSuccLeMono        -- 4
  , eAddLeMonoR        -- 5
  , eAddLeSwap         -- 6
  , eNodeNorm          -- 7
  , eTwoNormEq         -- 8
  , eTwoNormLeFF       -- 9
  , eBnorComm          -- 10
  , eEvalNorLeaf       -- 11
  , eEvalNorNode       -- 12
  , eNodeSubL          -- 13
  , eNodeSubR          -- 14
  , eSwapBLeaf         -- 15
  , eSwapBNormLe       -- 16
  , eSwapBNode         -- 17
  , eSwapBIrrel        -- 18
  , eSwapTreeLeaf      -- 19
  , eSwapTreeNode      -- 20
  , eEvalNorSwapSound  -- 21
  ]

private def entryItem (e : KThmEntry) : EnvEntry :=
  ⟨e.ctx, e.goal, e.budget.getD Footprint.muIPV⟩

section
set_option linter.unusedSimpArgs false
private def envAt (n : Nat) : List EnvEntry :=
  (solutionEntries.take n).map entryItem

private theorem checkModuleGo_cons (env : List EnvEntry) (e : KThmEntry) (item : EnvEntry)
    (rest : List KThmEntry)
    (he : checkEntry env e = some item)
    (hrest : checkModuleGo (env ++ [item]) rest = true) :
    checkModuleGo env (e :: rest) = true := by
  simp [checkModuleGo, he, hrest]

private theorem step_0  : checkEntry (envAt 0)  eAddZeroR          = some (entryItem eAddZeroR)          := rfl
private theorem step_1  : checkEntry (envAt 1)  eAddSuccR          = some (entryItem eAddSuccR)          := rfl
private theorem step_2  : checkEntry (envAt 2)  eAddComm           = some (entryItem eAddComm)           := rfl
private theorem step_3  : checkEntry (envAt 3)  eSuccLeMonoSwapped = some (entryItem eSuccLeMonoSwapped) := rfl
private theorem step_4  : checkEntry (envAt 4)  eSuccLeMono        = some (entryItem eSuccLeMono)        := rfl
private theorem step_5  : checkEntry (envAt 5)  eAddLeMonoR        = some (entryItem eAddLeMonoR)        := rfl
private theorem step_6  : checkEntry (envAt 6)  eAddLeSwap         = some (entryItem eAddLeSwap)         := rfl
private theorem step_7  : checkEntry (envAt 7)  eNodeNorm          = some (entryItem eNodeNorm)          := rfl
private theorem step_8  : checkEntry (envAt 8)  eTwoNormEq         = some (entryItem eTwoNormEq)         := rfl
private theorem step_9  : checkEntry (envAt 9)  eTwoNormLeFF       = some (entryItem eTwoNormLeFF)       := rfl
private theorem step_10 : checkEntry (envAt 10) eBnorComm          = some (entryItem eBnorComm)          := rfl

private theorem step_11 : checkEntry (envAt 11) eEvalNorLeaf = some (entryItem eEvalNorLeaf) := by
  simp [envAt, solutionEntries, entryItem, checkEntry, wfCtx, checkKFm, synthProof, checkKAxiom,
    checkKArgs, inferKType, inferKBranches, kfmEqErased, ktmEqErased, ktmEqErasedList,
    ktmRen, ktmRenList, ktmSubst, ktmSubstList, ktmShift, ktmSubst0, kfmShift, kfmSubst, kfmSubst0,
    kfmRen, kfmInstArgs, listKtmSubst, upKtm, upRen, scons, wfTy, isClosed, tyInst, tySubst,
    listTySubst, unfoldMu, tySubst0, upTy, tyShift, tyRen, fpLe, fpJoin, modeLe, modeJoin,
    tierJoin, tierRank, tierOfNat, iterStepCand, fpBase, Footprint.muIPV,
    mkCong, mkEqSym, mkEqTrans, eEvalNorLeaf, eEvalNorLeaf_parts, stepEvalNor, eval_nor,
    bnor, bnot, bor, prodPt, unfPt, fPureTree, tyPureTree, tyTwo, tyN1, fN1, ktmFF, ktmTT,
    ktmLeaf, ktmNode, ktmNat, ktmZeroN1, ktmSucc, eAddZeroR, eAddSuccR, eAddComm,
    eSuccLeMonoSwapped, eSuccLeMono, eAddLeMonoR, eAddLeSwap, eNodeNorm, eTwoNormEq,
    eTwoNormLeFF, eBnorComm]

private theorem step_12 : checkEntry (envAt 12) eEvalNorNode = some (entryItem eEvalNorNode) := by
  simp [envAt, solutionEntries, entryItem, checkEntry, wfCtx, checkKFm, synthProof, checkKAxiom,
    checkKArgs, inferKType, inferKBranches, kfmEqErased, ktmEqErased, ktmEqErasedList,
    ktmRen, ktmRenList, ktmSubst, ktmSubstList, ktmShift, ktmSubst0, kfmShift, kfmSubst, kfmSubst0,
    kfmRen, kfmInstArgs, listKtmSubst, upKtm, upRen, scons, wfTy, isClosed, tyInst, tySubst,
    listTySubst, unfoldMu, tySubst0, upTy, tyShift, tyRen, fpLe, fpJoin, modeLe, modeJoin,
    tierJoin, tierRank, tierOfNat, iterStepCand, fpBase, Footprint.muIPV,
    mkCong, mkEqSym, mkEqTrans, eqChainGo, eEvalNorNode, stepEvalNor, eval_nor,
    bnor, bnot, bor, prodPt, unfPt, fPureTree, tyPureTree, tyTwo, tyN1, fN1, ktmFF, ktmTT,
    ktmLeaf, ktmNode, ktmNat, ktmZeroN1, ktmSucc, eAddZeroR, eAddSuccR, eAddComm,
    eSuccLeMonoSwapped, eSuccLeMono, eAddLeMonoR, eAddLeSwap, eNodeNorm, eTwoNormEq,
    eTwoNormLeFF, eBnorComm, eEvalNorLeaf, eEvalNorLeaf_parts]

private theorem step_13 : checkEntry (envAt 13) eNodeSubL = some (entryItem eNodeSubL) := rfl
private theorem step_14 : checkEntry (envAt 14) eNodeSubR = some (entryItem eNodeSubR) := rfl

private theorem step_15 : checkEntry (envAt 15) eSwapBLeaf = some (entryItem eSwapBLeaf) := by
  simp [envAt, solutionEntries, entryItem, checkEntry, wfCtx, checkKFm, synthProof, checkKAxiom,
    checkKArgs, inferKType, inferKBranches, kfmEqErased, ktmEqErased, ktmEqErasedList,
    ktmRen, ktmRenList, ktmSubst, ktmSubstList, ktmShift, ktmSubst0, kfmShift, kfmSubst, kfmSubst0,
    kfmRen, kfmInstArgs, listKtmSubst, upKtm, upRen, scons, wfTy, isClosed, tyInst, tySubst,
    listTySubst, unfoldMu, tySubst0, upTy, tyShift, tyRen, fpLe, fpJoin, modeLe, modeJoin,
    tierJoin, tierRank, tierOfNat, iterStepCand, fpBase, Footprint.muIPV,
    mkCong, mkEqSym, mkEqTrans, eSwapBLeaf, stepSwap, swap_tree_b,
    prodPt, unfPt, fPureTree, tyPureTree, tyTwo, tyN1, fN1, ktmFF, ktmTT,
    ktmLeaf, ktmNode, ktmNat, ktmZeroN1, ktmSucc]

private theorem step_16 : checkEntry (envAt 16) eSwapBNormLe = some (entryItem eSwapBNormLe) := by
  simp [envAt, solutionEntries, entryItem, checkEntry, wfCtx, checkKFm, synthProof, checkKAxiom,
    checkKArgs, inferKType, inferKBranches, kfmEqErased, ktmEqErased, ktmEqErasedList,
    ktmRen, ktmRenList, ktmSubst, ktmSubstList, ktmShift, ktmSubst0, kfmShift, kfmSubst, kfmSubst0,
    kfmRen, kfmInstArgs, listKtmSubst, upKtm, upRen, scons, wfTy, isClosed, tyInst, tySubst,
    listTySubst, unfoldMu, tySubst0, upTy, tyShift, tyRen, usesVar, usesVarList, isDelta0,
    fpLe, fpJoin, modeLe, modeJoin, tierJoin, tierRank, tierOfNat, iterStepCand, fpBase,
    Footprint.muIPV, indHypAnte, mkSubIndFm, kfmBForallSub, kfmBExistsSub, kfmGuardEq, kfmIff, kfmNot,
    mkCong, mkEqSym, mkEqTrans, eqChainGo, mkSumCases, mkSubReflOfTy, mkPureTreeInd,
    selectConstructiveIndAx, kproofRen, kaxiomRen, kproofShiftHyps, kfmLift1, kfmLiftN,
    eSwapBNormLe, mkSwapNodeStep, stepSwap, swap_tree_b, prodPt, unfPt, fPureTree, tyPureTree,
    tyTwo, tyN1, fN1, ktmFF, ktmTT, ktmLeaf, ktmNode, ktmNat, ktmZeroN1, ktmSucc,
    eAddZeroR, eAddSuccR, eAddComm, eSuccLeMonoSwapped, eSuccLeMono, eAddLeMonoR, eAddLeSwap,
    eNodeNorm, eTwoNormEq, eTwoNormLeFF, eBnorComm, eEvalNorLeaf, eEvalNorLeaf_parts,
    eEvalNorNode, eNodeSubL, eNodeSubR, eSwapBLeaf]

private theorem step_17 : checkEntry (envAt 17) eSwapBNode = some (entryItem eSwapBNode) := by
  simp [envAt, solutionEntries, entryItem, checkEntry, wfCtx, checkKFm, synthProof, checkKAxiom,
    checkKArgs, inferKType, inferKBranches, kfmEqErased, ktmEqErased, ktmEqErasedList,
    ktmRen, ktmRenList, ktmSubst, ktmSubstList, ktmShift, ktmSubst0, kfmShift, kfmSubst, kfmSubst0,
    kfmRen, kfmInstArgs, listKtmSubst, upKtm, upRen, scons, wfTy, isClosed, tyInst, tySubst,
    listTySubst, unfoldMu, tySubst0, upTy, tyShift, tyRen, usesVar, usesVarList, isDelta0,
    fpLe, fpJoin, modeLe, modeJoin, tierJoin, tierRank, tierOfNat, iterStepCand, fpBase,
    Footprint.muIPV, indHypAnte, mkSubIndFm, kfmBForallSub, kfmBExistsSub, kfmGuardEq, kfmIff, kfmNot,
    mkCong, mkEqSym, mkEqTrans, eqChainGo, mkSumCases, mkSubReflOfTy, mkPureTreeInd,
    selectConstructiveIndAx, kproofRen, kaxiomRen, kproofShiftHyps, kfmLift1, kfmLiftN,
    eSwapBNode, mkSwapNodeStep, stepSwap, swap_tree_b, prodPt, unfPt, fPureTree, tyPureTree,
    tyTwo, tyN1, fN1, ktmFF, ktmTT, ktmLeaf, ktmNode, ktmNat, ktmZeroN1, ktmSucc,
    eAddZeroR, eAddSuccR, eAddComm, eSuccLeMonoSwapped, eSuccLeMono, eAddLeMonoR, eAddLeSwap,
    eNodeNorm, eTwoNormEq, eTwoNormLeFF, eBnorComm, eEvalNorLeaf, eEvalNorLeaf_parts,
    eEvalNorNode, eNodeSubL, eNodeSubR, eSwapBLeaf, eSwapBNormLe]
end

private theorem step_18 : checkEntry (envAt 18) eSwapBIrrel = some (entryItem eSwapBIrrel) := rfl
private theorem step_19 : checkEntry (envAt 19) eSwapTreeLeaf = some (entryItem eSwapTreeLeaf) := rfl
private theorem step_20 : checkEntry (envAt 20) eSwapTreeNode = some (entryItem eSwapTreeNode) := rfl
private theorem step_21 : checkEntry (envAt 21) eEvalNorSwapSound = some (entryItem eEvalNorSwapSound) := rfl

private theorem chk_all : checkModule solutionEntries = true := by
  unfold checkModule solutionEntries
  refine checkModuleGo_cons _ _ _ _ step_0 ?_
  refine checkModuleGo_cons _ _ _ _ step_1 ?_
  refine checkModuleGo_cons _ _ _ _ step_2 ?_
  refine checkModuleGo_cons _ _ _ _ step_3 ?_
  refine checkModuleGo_cons _ _ _ _ step_4 ?_
  refine checkModuleGo_cons _ _ _ _ step_5 ?_
  refine checkModuleGo_cons _ _ _ _ step_6 ?_
  refine checkModuleGo_cons _ _ _ _ step_7 ?_
  refine checkModuleGo_cons _ _ _ _ step_8 ?_
  refine checkModuleGo_cons _ _ _ _ step_9 ?_
  refine checkModuleGo_cons _ _ _ _ step_10 ?_
  refine checkModuleGo_cons _ _ _ _ step_11 ?_
  refine checkModuleGo_cons _ _ _ _ step_12 ?_
  refine checkModuleGo_cons _ _ _ _ step_13 ?_
  refine checkModuleGo_cons _ _ _ _ step_14 ?_
  refine checkModuleGo_cons _ _ _ _ step_15 ?_
  refine checkModuleGo_cons _ _ _ _ step_16 ?_
  refine checkModuleGo_cons _ _ _ _ step_17 ?_
  refine checkModuleGo_cons _ _ _ _ step_18 ?_
  refine checkModuleGo_cons _ _ _ _ step_19 ?_
  refine checkModuleGo_cons _ _ _ _ step_20 ?_
  refine checkModuleGo_cons _ _ _ _ step_21 ?_
  rfl

private theorem modValid : ModuleValid solutionEntries :=
  checkModule_sound solutionEntries chk_all

theorem eval_nor_leaf :
    NDPrv Footprint.muIPV [tyTwo] [] (.eq tyTwo (eval_nor (.var 0) ktmLeaf) (.var 0)) :=
  modValid.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem eval_nor_node :
    NDPrv Footprint.muIPV [tyTwo, tyPureTree, tyPureTree] []
      (.eq tyTwo (eval_nor (.var 0) (ktmNode (.var 1) (.var 2)))
                 (bnor (eval_nor (.var 0) (.var 1)) (eval_nor (.var 0) (.var 2)))) :=
  modValid.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem swap_tree_leaf :
    NDPrv Footprint.muIPV [] [] (.eq tyPureTree (swap_tree ktmLeaf) ktmLeaf) :=
  modValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem swap_tree_node :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyPureTree (swap_tree (ktmNode (.var 0) (.var 1)))
                      (ktmNode (swap_tree (.var 1)) (swap_tree (.var 0)))) :=
  modValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem eval_nor_swap_sound :
    NDPrv Footprint.muIPV [tyTwo, tyPureTree] []
      (.eq tyTwo (eval_nor (.var 0) (swap_tree (.var 1))) (eval_nor (.var 0) (.var 1))) :=
  modValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
