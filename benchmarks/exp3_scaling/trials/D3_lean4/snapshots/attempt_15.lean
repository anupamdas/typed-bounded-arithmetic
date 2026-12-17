import MuPVLean
open MuPVLean

-- ============================================================================
-- Object-level macros (Stage 1, Stage 2, Stage 3)
-- ============================================================================

private def negStepClean : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.case (KTm.var 0).fst ktmTT ktmFF) (KTm.var 0).snd)

def neg_bits (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w negStepClean w

private def dupStep : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.var 0).fst (ktmCons tyTwo (KTm.var 0).fst (KTm.var 0).snd))

def dup_bits (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w dupStep (w.pair w)

private def falseStep : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo ktmFF (KTm.var 0))

def false_run (n : KTm) : KTm :=
  KTm.iter fN1 tyW2 n falseStep (n.pair (n.pair n))

-- ============================================================================
-- Proof-building helpers for KProof
-- ============================================================================

private def unwrapK (o : Option KProof) : KProof :=
  match o with
  | some p => p
  | none => KProof.topI

private def subRefl (sig : Ty) (t : KTm) : KProof :=
  unwrapK (mkSubReflOfTy sig t)

private def eqChain (sig : Ty) : List (KTm × KProof) → KProof
  | [] => KProof.topI
  | [(_, p)] => p
  | (lhs, p) :: rest => mkEqTrans sig lhs p (eqChain sig rest)

private def succN : Nat → KTm → KTm
  | 0, x => x
  | k + 1, x => ktmSucc (succN k x)

private def congSuccN : Nat → KTm → KProof → KProof
  | 0, _, p => p
  | k + 1, s, p => mkCong tyN1 (ktmSucc (KTm.var 0)) (succN k s) (congSuccN k s p)

private def congConsTwo (h s : KTm) (p : KProof) : KProof :=
  mkCong tyW2 (ktmCons tyTwo (ktmShift h) (KTm.var 0)) s p

private def rwSubL (sig tau : Ty) (_s rhs : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (KTm.var 0) (ktmShift rhs)) pEq pSub

private def rwSubR (sig tau : Ty) (lhs _s : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (ktmShift lhs) (KTm.var 0)) pEq pSub

private def mkEntry (ctx : Ctx) (goal : KFm) (proof : KProof) : KThmEntry :=
  { ctx := ctx, goal := goal, budget := some Footprint.muIPV, proof := proof }

private def mySumCases (sig tau : Ty) (scrut : KTm) (motive : KFm) (leftBranch rightBranch : KProof) : KProof :=
  let sumTy := sig.sum tau
  let goal := kfmSubst0 scrut motive
  let exh := KProof.ax (KAxiom.d3Exhaust scrut)
  let pInlEq := (KProof.hyp 0).andE2
  let pInlSym := mkEqSym sumTy (ktmShift scrut) pInlEq
  let pLBr := kproofRen id (fun h => h + 2) leftBranch
  let pL := KProof.eqE (kfmLift1 motive) pInlSym pLBr
  let innerL := KProof.existsE goal (KProof.hyp 0) pL
  let pInrEq := (KProof.hyp 0).andE2
  let pInrSym := mkEqSym sumTy (ktmShift scrut) pInrEq
  let pRBr := kproofRen id (fun h => h + 2) rightBranch
  let pR := KProof.eqE (kfmLift1 motive) pInrSym pRBr
  let innerR := KProof.existsE goal (KProof.hyp 0) pR
  KProof.orE exh innerL innerR

private def myTwoCases (scrut : KTm) (motive : KFm) (pFF pTT : KProof) : KProof :=
  let motiveLifted := kfmLift1 motive
  let motiveOneL := kfmSubst0 (KTm.inl Ty.one Ty.one (KTm.var 0)) (kfmRen (upRen fun x => x + 1) motiveLifted)
  let pUnitEqVar := mkEqSym Ty.one (KTm.var 0) (KProof.ax (KAxiom.d1One (KTm.var 0)))
  let leftBranch := KProof.eqE motiveOneL pUnitEqVar (kproofRen (fun x => x + 1) id pFF)
  let motiveOneR := kfmSubst0 (KTm.inr Ty.one Ty.one (KTm.var 0)) (kfmRen (upRen fun x => x + 1) motiveLifted)
  let rightBranch := KProof.eqE motiveOneR pUnitEqVar (kproofRen (fun x => x + 1) id pTT)
  mySumCases Ty.one Ty.one scrut motive leftBranch rightBranch

private def myN1Ind (u : KTm) (phi : KFm) (pBase pStepBody : KProof) : KProof :=
  let indAx := KAxiom.subInd Mode.intuitionistic tyN1 u phi
  let unfN1 := unfoldMu fN1
  let outX := (KTm.var 0).out
  let eqMotiveSum := (KFm.eq unfN1 (ktmShift outX) (KTm.var 0)).imp (kfmShift phi)
  let phiMotiveG2 := kfmLiftN phi 2
  let eqGuardL := KFm.eq unfN1 (KTm.var 1).out (KTm.inl Ty.one tyN1 (KTm.var 0))
  let pBaseG2 := kproofRen (fun x => x + 2) (fun x => x + 3) pBase
  let zeroEqInl :=
    mkEqSym tyN1 (KTm.in_ fN1 (KTm.inl Ty.one tyN1 (KTm.var 0)))
      (mkCong tyN1 (KTm.in_ fN1 (KTm.inl Ty.one tyN1 (KTm.var 0))) (KTm.var 0) (KProof.ax (KAxiom.d1One (KTm.var 0))))
  let inlEqOut :=
    mkCong tyN1 (KTm.in_ fN1 (KTm.var 0)) (KTm.inl Ty.one tyN1 (KTm.var 0))
      (mkEqSym unfN1 (KTm.var 1).out (KProof.hyp 0))
  let inlEqX :=
    mkEqTrans tyN1 (KTm.in_ fN1 (KTm.inl Ty.one tyN1 (KTm.var 0))) inlEqOut (KProof.ax (KAxiom.d4Eta (KTm.var 1)))
  let zeroEqX := mkEqTrans tyN1 ktmZeroN1 zeroEqInl inlEqX
  let leftBody := KProof.eqE phiMotiveG2 zeroEqX pBaseG2
  let leftBranch := KProof.impI eqGuardL leftBody
  let eqGuardR := KFm.eq unfN1 (KTm.var 1).out (KTm.inr Ty.one tyN1 (KTm.var 0))
  let yG2 := KTm.var 0
  let inrY := KTm.inr Ty.one tyN1 yG2
  let s3rAx := KProof.ax (KAxiom.s3R Ty.one yG2 yG2)
  let ySubRefl := subRefl tyN1 yG2
  let ySubInr := s3rAx.andE2.impE (KProof.orI2 KFm.bot ySubRefl)
  let ySubOut :=
    KProof.eqE (KFm.sub tyN1 unfN1 (ktmShift yG2) (KTm.var 0)) (mkEqSym unfN1 (KTm.var 1).out (KProof.hyp 0)) ySubInr
  let ihInstY := ((KProof.hyp 1).forallE yG2).impE ySubOut
  let phiYG2r := kfmRen (fun i => if (i == 0) = true then 0 else i + 1) phi
  let pStepG2r :=
    kproofRen (fun i => if (i == 0) = true then 0 else i + 1) (fun h => if (h == 0) = true then 0 else h + 3) pStepBody
  let phiSuccY := (KProof.impI phiYG2r pStepG2r).impE ihInstY
  let inrEqOut := mkCong tyN1 (KTm.in_ fN1 (KTm.var 0)) inrY (mkEqSym unfN1 (KTm.var 1).out (KProof.hyp 0))
  let succEqX := mkEqTrans tyN1 (ktmSucc yG2) inrEqOut (KProof.ax (KAxiom.d4Eta (KTm.var 1)))
  let rightBody := KProof.eqE phiMotiveG2 succEqX phiSuccY
  let rightBranch := KProof.impI eqGuardR rightBody
  let casesPrf := mySumCases Ty.one tyN1 outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := casesPrf.impE (KProof.eqI outX)
  let ihFm := indHypAnte Mode.intuitionistic tyN1 phi
  let bndFm := KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift u)
  let stepPrf := KProof.forallI tyN1 (KProof.impI bndFm (KProof.impI ihFm phiInG1))
  let allSubPhi := (KProof.ax indAx).impE stepPrf
  let subReflU := subRefl tyN1 u
  (allSubPhi.forallE u).impE subReflU

private def myListInd (elemTy : Ty) (u : KTm) (phi : KFm) (pNil pConsBody : KProof) : KProof :=
  let listTy := tyList elemTy
  let indAx := KAxiom.subInd Mode.intuitionistic listTy u phi
  let nilTm := ktmNil elemTy
  let fLst := fList elemTy
  let unfLst := unfoldMu fLst
  let prodHL := elemTy.prod listTy
  let outX := (KTm.var 0).out
  let eqMotiveSum := (KFm.eq unfLst (ktmShift outX) (KTm.var 0)).imp (kfmShift phi)
  let phiMotiveG2 := kfmLiftN phi 2
  let eqGuardL := KFm.eq unfLst (KTm.var 1).out (KTm.inl Ty.one prodHL (KTm.var 0))
  let pNilG2 := kproofRen (fun x => x + 2) (fun x => x + 3) pNil
  let nilEqInl :=
    mkEqSym listTy (KTm.in_ fLst (KTm.inl Ty.one prodHL (KTm.var 0)))
      (mkCong listTy (KTm.in_ fLst (KTm.inl Ty.one prodHL (KTm.var 0))) (KTm.var 0)
        (KProof.ax (KAxiom.d1One (KTm.var 0))))
  let inlEqOut :=
    mkCong listTy (KTm.in_ fLst (KTm.var 0)) (KTm.inl Ty.one prodHL (KTm.var 0))
      (mkEqSym unfLst (KTm.var 1).out (KProof.hyp 0))
  let inlEqX :=
    mkEqTrans listTy (KTm.in_ fLst (KTm.inl Ty.one prodHL (KTm.var 0))) inlEqOut
      (KProof.ax (KAxiom.d4Eta (KTm.var 1)))
  let nilEqX := mkEqTrans listTy nilTm nilEqInl inlEqX
  let leftBody := KProof.eqE phiMotiveG2 nilEqX pNilG2
  let leftBranch := KProof.impI eqGuardL leftBody
  let pG2 := KTm.var 0
  let hG2 := pG2.fst
  let tG2 := pG2.snd
  let pairHT := hG2.pair tG2
  let inrP := KTm.inr Ty.one prodHL pG2
  let eqGuardR := KFm.eq unfLst (KTm.var 1).out inrP
  let s2Ax := KProof.ax (KAxiom.s2 tG2 hG2 tG2)
  let tRefl := subRefl listTy tG2
  let tSubPair := s2Ax.andE2.impE (KProof.orI2 (KFm.bot.or (KFm.sub listTy elemTy tG2 hG2)) tRefl)
  let etaPSym := mkEqSym prodHL pG2 (KProof.ax (KAxiom.d2Eta pG2))
  let tSubP := KProof.eqE (KFm.sub listTy prodHL (ktmShift tG2) (KTm.var 0)) etaPSym tSubPair
  let s3rAx := KProof.ax (KAxiom.s3R Ty.one pG2 pG2)
  let pRefl := subRefl prodHL pG2
  let pSubInr := s3rAx.andE2.impE (KProof.orI2 KFm.bot pRefl)
  let pSubOut :=
    KProof.eqE (KFm.sub prodHL unfLst (ktmShift pG2) (KTm.var 0)) (mkEqSym unfLst (KTm.var 1).out (KProof.hyp 0))
      pSubInr
  let tSubOut := (KProof.ax (KAxiom.s5Trans tG2 pG2 (KTm.var 1).out)).impE (tSubP.andI pSubOut)
  let ihInstT := ((KProof.hyp 1).forallE tG2).impE tSubOut
  let phiT := kfmRen (fun i => if (i == 0) = true then 0 else i + 3) phi
  let pConsG2r :=
    kproofRen (fun i => if i < 2 then i else i + 2) (fun h => if (h == 0) = true then 0 else h + 3) pConsBody
  let stepClosed := KProof.forallI elemTy (KProof.forallI listTy (KProof.impI phiT pConsG2r))
  let stepHT := (stepClosed.forallE hG2).forallE tG2
  let phiConsHT := stepHT.impE ihInstT
  let consHT := ktmCons elemTy hG2 tG2
  let consEqInrP := mkCong listTy (KTm.in_ fLst (KTm.inr Ty.one prodHL (KTm.var 0))) pairHT etaPSym
  let inrPEqOut :=
    mkCong listTy (KTm.in_ fLst (KTm.var 0)) inrP (mkEqSym unfLst (KTm.var 1).out (KProof.hyp 0))
  let inrPEqX := mkEqTrans listTy (KTm.in_ fLst inrP) inrPEqOut (KProof.ax (KAxiom.d4Eta (KTm.var 1)))
  let consEqX := mkEqTrans listTy consHT consEqInrP inrPEqX
  let rightBody := KProof.eqE phiMotiveG2 consEqX phiConsHT
  let rightBranch := KProof.impI eqGuardR rightBody
  let casesPrf := mySumCases Ty.one prodHL outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := casesPrf.impE (KProof.eqI outX)
  let ihFm := indHypAnte Mode.intuitionistic listTy phi
  let bndFm := KFm.sub listTy listTy (KTm.var 0) (ktmShift u)
  let stepPrf := KProof.forallI listTy (KProof.impI bndFm (KProof.impI ihFm phiInG1))
  let allSubPhi := (KProof.ax indAx).impE stepPrf
  let subReflU := subRefl listTy u
  (allSubPhi.forallE u).impE subReflU

private def iterBranchOf (f sig : Ty) (step b : KTm) : KTm :=
  KTm.iter f sig (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)

-- Prove `KTm.map tyTwo [targetTy] h [br] = h` for `h : tyTwo`
private def mkMapTwoId (targetTy : Ty) (h br : KTm) : KProof :=
  let brLift := ktmRen (upRen Nat.succ) br
  let motive := KFm.eq tyTwo (KTm.map tyTwo [targetTy] (KTm.var 0) [brLift]) (KTm.var 0)
  let pFF := eqChain tyTwo [
    (KTm.map tyTwo [targetTy] ktmFF [br], KProof.ax (KAxiom.d5SumL Ty.one Ty.one [targetTy] [br] KTm.unit)),
    (KTm.inl Ty.one Ty.one (KTm.map Ty.one [targetTy] KTm.unit [br]),
      mkCong tyTwo (KTm.inl Ty.one Ty.one (KTm.var 0)) (KTm.map Ty.one [targetTy] KTm.unit [br])
        (KProof.ax (KAxiom.d5One [targetTy] [br])))
  ]
  let pTT := eqChain tyTwo [
    (KTm.map tyTwo [targetTy] ktmTT [br], KProof.ax (KAxiom.d5SumR Ty.one Ty.one [targetTy] [br] KTm.unit)),
    (KTm.inr Ty.one Ty.one (KTm.map Ty.one [targetTy] KTm.unit [br]),
      mkCong tyTwo (KTm.inr Ty.one Ty.one (KTm.var 0)) (KTm.map Ty.one [targetTy] KTm.unit [br])
        (KProof.ax (KAxiom.d5One [targetTy] [br])))
  ]
  myTwoCases h motive pFF pTT

-- Prove `KTm.map (fList tyTwo) [tyW2] (KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit) [br] = KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit`
private def mkMapListNil (br : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let unf := Ty.one.sum prodTy
  eqChain unf [
    (KTm.map (fList tyTwo) [tyW2] (KTm.inl Ty.one prodTy KTm.unit) [br],
      KProof.ax (KAxiom.d5SumL Ty.one ((tyShift tyTwo).prod (Ty.var 0)) [tyW2] [br] KTm.unit)),
    (KTm.inl Ty.one prodTy (KTm.map Ty.one [tyW2] KTm.unit [br]),
      mkCong unf (KTm.inl Ty.one prodTy (KTm.var 0)) (KTm.map Ty.one [tyW2] KTm.unit [br])
        (KProof.ax (KAxiom.d5One [tyW2] [br])))
  ]

-- Prove `KTm.map (fList tyTwo) [tyW2] (KTm.inr Ty.one (tyTwo.prod tyW2) (h.pair t)) [br] = KTm.inr Ty.one (tyTwo.prod tyW2) (h.pair (ktmSubst0 t br))`
private def mkMapListCons (h t br : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let unf := Ty.one.sum prodTy
  let brLift := ktmRen (upRen Nat.succ) br
  let pMapProd := eqChain prodTy [
    (KTm.map ((tyShift tyTwo).prod (Ty.var 0)) [tyW2] (h.pair t) [br],
      KProof.ax (KAxiom.d5Prod (tyShift tyTwo) (Ty.var 0) [tyW2] [br] h t)),
    ((KTm.map tyTwo [tyW2] h [br]).pair (KTm.map (Ty.var 0) [tyW2] t [br]),
      mkCong prodTy ((KTm.var 0).pair (KTm.map (Ty.var 0) [tyW2] (ktmShift t) [brLift]))
        (KTm.map tyTwo [tyW2] h [br]) (mkMapTwoId tyW2 h br)),
    (h.pair (KTm.map (Ty.var 0) [tyW2] t [br]),
      mkCong prodTy ((ktmShift h).pair (KTm.var 0)) (KTm.map (Ty.var 0) [tyW2] t [br])
        (KProof.ax (KAxiom.d5Var [tyW2] [br] 0 t)))
  ]
  eqChain unf [
    (KTm.map (fList tyTwo) [tyW2] (KTm.inr Ty.one prodTy (h.pair t)) [br],
      KProof.ax (KAxiom.d5SumR Ty.one ((tyShift tyTwo).prod (Ty.var 0)) [tyW2] [br] (h.pair t))),
    (KTm.inr Ty.one prodTy (KTm.map ((tyShift tyTwo).prod (Ty.var 0)) [tyW2] (h.pair t) [br]),
      mkCong unf (KTm.inr Ty.one prodTy (KTm.var 0))
        (KTm.map ((tyShift tyTwo).prod (Ty.var 0)) [tyW2] (h.pair t) [br]) pMapProd)
  ]

-- ============================================================================
-- Module entries (all Footprint.muIPV)
-- ============================================================================

-- 0: n1_add_zero_l : 0 + x = x
private def idxAddZeroL : Nat := 0
private def eAddZeroL : KThmEntry :=
  let phi := KFm.eq tyN1 (ktmZeroN1.add (KTm.var 0)) (KTm.var 0)
  let pBase := KProof.ax (KAxiom.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let pStep := eqChain tyN1 [
    (ktmZeroN1.add (ktmSucc k), KProof.ax (KAxiom.n1AddSucc ktmZeroN1 k)),
    (ktmSucc (ktmZeroN1.add k), mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmZeroN1.add k) (KProof.hyp 0))
  ]
  mkEntry [tyN1] (KFm.eq tyN1 (ktmZeroN1.add (KTm.var 0)) (KTm.var 0))
    ((myN1Ind (KTm.var 0) phi pBase pStep))

-- 1: n1_add_succ_l : S x + y = S (x + y)
private def idxAddSuccL : Nat := 1
private def eAddSuccL : KThmEntry :=
  let phi := KFm.eq tyN1 ((ktmSucc (KTm.var 1)).add (KTm.var 0)) (ktmSucc ((KTm.var 1).add (KTm.var 0)))
  let xB := KTm.var 0
  let pBase := eqChain tyN1 [
    ((ktmSucc xB).add ktmZeroN1, KProof.ax (KAxiom.n1AddZero (ktmSucc xB))),
    (ktmSucc xB, mkCong tyN1 (ktmSucc (KTm.var 0)) xB
      (mkEqSym tyN1 (xB.add ktmZeroN1) (KProof.ax (KAxiom.n1AddZero xB))))
  ]
  let k := KTm.var 0
  let xS := KTm.var 1
  let pStep := eqChain tyN1 [
    ((ktmSucc xS).add (ktmSucc k), KProof.ax (KAxiom.n1AddSucc (ktmSucc xS) k)),
    (ktmSucc ((ktmSucc xS).add k), mkCong tyN1 (ktmSucc (KTm.var 0)) ((ktmSucc xS).add k) (KProof.hyp 0)),
    (ktmSucc (ktmSucc (xS.add k)), mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (xS.add k))
      (mkEqSym tyN1 (xS.add (ktmSucc k)) (KProof.ax (KAxiom.n1AddSucc xS k))))
  ]
  mkEntry [tyN1, tyN1] (KFm.eq tyN1 ((ktmSucc (KTm.var 0)).add (KTm.var 1)) (ktmSucc ((KTm.var 0).add (KTm.var 1))))
    ((myN1Ind (KTm.var 1) phi pBase pStep))

-- 2: n1_le_succ : x <= S x
private def idxLeSucc : Nat := 2
private def eLeSucc : KThmEntry :=
  let x := KTm.var 0
  let pInr := (KProof.ax (KAxiom.s3R Ty.one x x)).andE2.impE (KProof.orI2 KFm.bot (subRefl tyN1 x))
  let pSucc := (KProof.ax (KAxiom.s4 fN1 x (KTm.inr Ty.one tyN1 x))).andE2.impE
    (KProof.orI2 (KFm.eq tyN1 x (ktmSucc x)) pInr)
  mkEntry [tyN1] (KFm.sub tyN1 tyN1 x (ktmSucc x)) pSucc

-- 3: n1_le_step : x <= y -> x <= S y
private def idxLeStep : Nat := 3
private def eLeStep : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let p := (KProof.ax (KAxiom.s5Trans x y (ktmSucc y))).impE
    ((KProof.hyp 0).andI (KProof.lemma idxLeSucc [y]))
  mkEntry [tyN1, tyN1] ((KFm.sub tyN1 tyN1 x y).imp (KFm.sub tyN1 tyN1 x (ktmSucc y)))
    (KProof.impI (KFm.sub tyN1 tyN1 x y) p)

-- 4: n1_succ_le_mono : x <= y -> S x <= S y
private def idxSuccLeMono : Nat := 4
private def eSuccLeMono : KThmEntry :=
  let phi := (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 0)).imp
    (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0)))
  let xB := KTm.var 0
  let pBase :=
    let dis := (KProof.ax (KAxiom.s4 fN1 xB (KTm.inl Ty.one tyN1 KTm.unit))).andE1.impE (KProof.hyp 0)
    let brEq := rwSubL tyN1 tyN1 (ktmSucc ktmZeroN1) (ktmSucc ktmZeroN1)
      (mkCong tyN1 (ktmSucc (KTm.var 0)) ktmZeroN1 (mkEqSym tyN1 xB (KProof.hyp 0)))
      (subRefl tyN1 (ktmSucc ktmZeroN1))
    let s3l := (KProof.ax (KAxiom.s3L tyN1 xB KTm.unit)).andE1.impE (KProof.hyp 0)
    let s1 := (KProof.ax (KAxiom.s1 xB)).andE1
    let brInl := KProof.orE s3l (KProof.botE (KFm.sub tyN1 tyN1 (ktmSucc xB) (ktmSucc ktmZeroN1)) (KProof.hyp 0))
      (KProof.botE (KFm.sub tyN1 tyN1 (ktmSucc xB) (ktmSucc ktmZeroN1)) (s1.impE (KProof.hyp 0)))
    KProof.impI (KFm.sub tyN1 tyN1 xB ktmZeroN1) (KProof.orE dis brEq brInl)
  let k := KTm.var 0
  let xS := KTm.var 1
  let pStep :=
    let dis := (KProof.ax (KAxiom.s4 fN1 xS (KTm.inr Ty.one tyN1 k))).andE1.impE (KProof.hyp 0)
    let brEq := rwSubL tyN1 tyN1 (ktmSucc (ktmSucc k)) (ktmSucc (ktmSucc k))
      (mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmSucc k) (mkEqSym tyN1 xS (KProof.hyp 0)))
      (subRefl tyN1 (ktmSucc (ktmSucc k)))
    let s3r := (KProof.ax (KAxiom.s3R Ty.one xS k)).andE1.impE (KProof.hyp 0)
    let leK := KProof.orE s3r (KProof.botE (KFm.sub tyN1 tyN1 xS k) (KProof.hyp 0)) (KProof.hyp 0)
    let leSK := (KProof.hyp 2).impE leK
    let brInr := (KProof.lemma idxLeStep [ktmSucc xS, ktmSucc k]).impE leSK
    KProof.impI (KFm.sub tyN1 tyN1 xS (ktmSucc k)) (KProof.orE dis brEq brInr)
  mkEntry [tyN1, tyN1]
    ((KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1))))
    ((myN1Ind (KTm.var 1) phi pBase pStep))

-- Helper Lean combinators using entries 0..4
private def leStepN (lhs rhs : KTm) : Nat → KProof → KProof
  | 0, p => p
  | k + 1, p => (KProof.lemma idxLeStep [lhs, succN k rhs]).impE (leStepN lhs rhs k p)

private def succLeMonoN (a b : KTm) : Nat → KProof → KProof
  | 0, p => p
  | k + 1, p => (KProof.lemma idxSuccLeMono [succN k a, succN k b]).impE (succLeMonoN a b k p)

-- Pull `k` `ktmSucc`s from the LEFT of `add` (`S^k x + y = S^k (x + y)`)
private def addSuccL_N (x y : KTm) : Nat → KProof
  | 0 => KProof.eqI (x.add y)
  | k + 1 =>
    eqChain tyN1 [
      ((succN (k + 1) x).add y, KProof.lemma idxAddSuccL [succN k x, y]),
      (ktmSucc ((succN k x).add y), mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN k x).add y) (addSuccL_N x y k))
    ]

-- Pull `k` `ktmSucc`s from the RIGHT of `add` (`x + S^k y = S^k (x + y)`)
private def addSuccR_N (x y : KTm) : Nat → KProof
  | 0 => KProof.eqI (x.add y)
  | k + 1 =>
    eqChain tyN1 [
      (x.add (succN (k + 1) y), KProof.ax (KAxiom.n1AddSucc x (succN k y))),
      (ktmSucc (x.add (succN k y)), mkCong tyN1 (ktmSucc (KTm.var 0)) (x.add (succN k y)) (addSuccR_N x y k))
    ]

-- 5: two_norm : h.norm = S^2 0
private def idxTwoNorm : Nat := 5
private def eTwoNorm : KThmEntry :=
  let motive := KFm.eq tyN1 (KTm.var 0).norm (succN 2 ktmZeroN1)
  let pFF := eqChain tyN1 [
    (ktmFF.norm, KProof.ax (KAxiom.n2Inl Ty.one KTm.unit)),
    (ktmSucc KTm.unit.norm, mkCong tyN1 (ktmSucc (KTm.var 0)) KTm.unit.norm (KProof.ax KAxiom.n2Unit))
  ]
  let pTT := eqChain tyN1 [
    (ktmTT.norm, KProof.ax (KAxiom.n2Inr Ty.one KTm.unit)),
    (ktmSucc KTm.unit.norm, mkCong tyN1 (ktmSucc (KTm.var 0)) KTm.unit.norm (KProof.ax KAxiom.n2Unit))
  ]
  mkEntry [tyTwo] (KFm.eq tyN1 (KTm.var 0).norm (succN 2 ktmZeroN1))
    (myTwoCases (KTm.var 0) motive pFF pTT)

-- 6: cons_two_norm : (ktmCons tyTwo h t).norm = S^5 (t.norm)
private def idxConsTwoNorm : Nat := 6
private def eConsTwoNorm : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let prodTy := tyTwo.prod tyW2
  let p := eqChain tyN1 [
    ((ktmCons tyTwo h t).norm, KProof.ax (KAxiom.n2In (fList tyTwo) (KTm.inr Ty.one prodTy (h.pair t)))),
    (ktmSucc (KTm.inr Ty.one prodTy (h.pair t)).norm,
      mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inr Ty.one prodTy (h.pair t)).norm
        (KProof.ax (KAxiom.n2Inr Ty.one (h.pair t)))),
    (succN 2 (h.pair t).norm,
      congSuccN 2 (h.pair t).norm (KProof.ax (KAxiom.n2Pair h t))),
    (succN 3 (h.norm.add t.norm),
      congSuccN 3 (h.norm.add t.norm)
        (mkCong tyN1 ((KTm.var 0).add (ktmShift t).norm) h.norm (KProof.lemma idxTwoNorm [h]))),
    (succN 3 ((succN 2 ktmZeroN1).add t.norm),
      congSuccN 3 ((succN 2 ktmZeroN1).add t.norm) (addSuccL_N ktmZeroN1 t.norm 2)),
    (succN 5 (ktmZeroN1.add t.norm),
      congSuccN 5 (ktmZeroN1.add t.norm) (KProof.lemma idxAddZeroL [t.norm]))
  ]
  mkEntry [tyTwo, tyW2] (KFm.eq tyN1 (ktmCons tyTwo h t).norm (succN 5 t.norm)) p

-- 7: nil_two_norm : (ktmNil tyTwo).norm = S^3 0
private def idxNilTwoNorm : Nat := 7
private def eNilTwoNorm : KThmEntry :=
  let prodTy := tyTwo.prod tyW2
  let p := eqChain tyN1 [
    ((ktmNil tyTwo).norm, KProof.ax (KAxiom.n2In (fList tyTwo) (KTm.inl Ty.one prodTy KTm.unit))),
    (ktmSucc (KTm.inl Ty.one prodTy KTm.unit).norm,
      mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inl Ty.one prodTy KTm.unit).norm
        (KProof.ax (KAxiom.n2Inl prodTy KTm.unit))),
    (succN 2 KTm.unit.norm, congSuccN 2 KTm.unit.norm (KProof.ax KAxiom.n2Unit))
  ]
  mkEntry [] (KFm.eq tyN1 (ktmNil tyTwo).norm (succN 3 ktmZeroN1)) p

-- 8: zero_n1_norm : ktmZeroN1.norm = S^3 0
private def idxZeroN1Norm : Nat := 8
private def eZeroN1Norm : KThmEntry :=
  let p := eqChain tyN1 [
    (ktmZeroN1.norm, KProof.ax (KAxiom.n2In fN1 (KTm.inl Ty.one tyN1 KTm.unit))),
    (ktmSucc (KTm.inl Ty.one tyN1 KTm.unit).norm,
      mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inl Ty.one tyN1 KTm.unit).norm
        (KProof.ax (KAxiom.n2Inl tyN1 KTm.unit))),
    (succN 2 KTm.unit.norm, congSuccN 2 KTm.unit.norm (KProof.ax KAxiom.n2Unit))
  ]
  mkEntry [] (KFm.eq tyN1 ktmZeroN1.norm (succN 3 ktmZeroN1)) p

-- 9: succ_n1_norm : (ktmSucc n).norm = S^2 (n.norm)
private def idxSuccN1Norm : Nat := 9
private def eSuccN1Norm : KThmEntry :=
  let n := KTm.var 0
  let p := eqChain tyN1 [
    ((ktmSucc n).norm, KProof.ax (KAxiom.n2In fN1 (KTm.inr Ty.one tyN1 n))),
    (ktmSucc (KTm.inr Ty.one tyN1 n).norm,
      mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inr Ty.one tyN1 n).norm (KProof.ax (KAxiom.n2Inr Ty.one n)))
  ]
  mkEntry [tyN1] (KFm.eq tyN1 (ktmSucc n).norm (succN 2 n.norm)) p

-- ============================================================================
-- Stage 1: neg_bits
-- ============================================================================

-- Helper: cand(inl unit, negStep, b) = ktmNil tyTwo
private def mkNegCandNil (b : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let br := iterBranchOf (fList tyTwo) tyW2 negStepClean b
  let mapped := KTm.map (fList tyTwo) [tyW2] (KTm.inl Ty.one prodTy KTm.unit) [br]
  let consBr := ktmCons tyTwo (KTm.case (KTm.var 0).fst ktmTT ktmFF) (KTm.var 0).snd
  eqChain tyW2 [
    (KTm.case mapped (ktmNil tyTwo) consBr,
      mkCong tyW2 (KTm.case (KTm.var 0) (ktmNil tyTwo) consBr) mapped (mkMapListNil br)),
    (KTm.case (KTm.inl Ty.one prodTy KTm.unit) (ktmNil tyTwo) consBr,
      KProof.ax (KAxiom.d3BetaL prodTy KTm.unit (ktmNil tyTwo) consBr))
  ]

-- Helper: cand(inr (h, t), negStep, b) = ktmCons tyTwo (.case h ktmTT ktmFF) (iter t negStep b)
private def mkNegCandCons (h t b : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let br := iterBranchOf (fList tyTwo) tyW2 negStepClean b
  let mapped := KTm.map (fList tyTwo) [tyW2] (KTm.inr Ty.one prodTy (h.pair t)) [br]
  let recT := ktmSubst0 t br
  let consBr := ktmCons tyTwo (KTm.case (KTm.var 0).fst ktmTT ktmFF) (KTm.var 0).snd
  let pairRec := h.pair recT
  eqChain tyW2 [
    (KTm.case mapped (ktmNil tyTwo) consBr,
      mkCong tyW2 (KTm.case (KTm.var 0) (ktmNil tyTwo) consBr) mapped (mkMapListCons h t br)),
    (KTm.case (KTm.inr Ty.one prodTy pairRec) (ktmNil tyTwo) consBr,
      KProof.ax (KAxiom.d3BetaR Ty.one pairRec (ktmNil tyTwo) consBr)),
    (ktmCons tyTwo (KTm.case pairRec.fst ktmTT ktmFF) pairRec.snd,
      mkCong tyW2 (ktmCons tyTwo (KTm.case (KTm.var 0) ktmTT ktmFF) (ktmShift pairRec.snd))
        pairRec.fst (KProof.ax (KAxiom.d2Fst h recT))),
    (ktmCons tyTwo (KTm.case h ktmTT ktmFF) pairRec.snd,
      congConsTwo (KTm.case h ktmTT ktmFF) pairRec.snd (KProof.ax (KAxiom.d2Snd h recT)))
  ]

-- 10: neg_iter_unfold : u.norm <= b.norm -> (iter u negStep b).norm <= u.norm
private def idxNegIterUnfold : Nat := 10
private def eNegIterUnfold : KThmEntry :=
  let u := KTm.var 0
  let b := KTm.var 1
  let iterUB := KTm.iter (fList tyTwo) tyW2 u negStepClean b
  let uPhi := KTm.var 0
  let bPhi := KTm.var 2
  let iterPhi := KTm.iter (fList tyTwo) tyW2 uPhi negStepClean bPhi
  let phi := (KFm.sub tyN1 tyN1 uPhi.norm bPhi.norm).imp (KFm.sub tyN1 tyN1 iterPhi.norm uPhi.norm)
  -- Base: ctx = [tyW2, tyW2] (where .var 1 = b)
  let pBase :=
    let bB := KTm.var 1
    let nilTm := ktmNil tyTwo
    let prodTy := tyTwo.prod tyW2
    let nilIn := KTm.inl Ty.one prodTy KTm.unit
    let candNil := iterStepCand (fList tyTwo) tyW2 nilIn negStepClean bB
    let pCand := mkNegCandNil bB
    let pCandLe := rwSubL tyN1 tyN1 nilTm.norm bB.norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 candNil pCand)) (KProof.hyp 0)
    let pIterEq := eqChain tyW2 [
      (KTm.iter (fList tyTwo) tyW2 nilTm negStepClean bB,
        (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 nilIn negStepClean bB)).impE pCandLe),
      (candNil, pCand)
    ]
    let pNormLe := rwSubL tyN1 tyN1 nilTm.norm nilTm.norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 nilTm negStepClean bB) pIterEq))
      (subRefl tyN1 nilTm.norm)
    KProof.impI (KFm.sub tyN1 tyN1 nilTm.norm bB.norm) pNormLe
  -- Step: ctx = [tyW2, tyTwo, tyW2, tyW2] (0=t, 1=h, 2=u_outer, 3=b), Hyp 0 = IH
  let pStep :=
    let t := KTm.var 0
    let h := KTm.var 1
    let bS := KTm.var 3
    let consHT := ktmCons tyTwo h t
    let prodTy := tyTwo.prod tyW2
    let inrHT := KTm.inr Ty.one prodTy (h.pair t)
    let pConsNorm := KProof.lemma idxConsTwoNorm [h, t]
    let pTLeCons := rwSubR tyN1 tyN1 t.norm (succN 5 t.norm)
      (mkEqSym tyN1 consHT.norm pConsNorm) (leStepN t.norm t.norm 5 (subRefl tyN1 t.norm))
    let pTLeB := (KProof.ax (KAxiom.s5Trans t.norm consHT.norm bS.norm)).impE (pTLeCons.andI (KProof.hyp 0))
    let pRecNormLe := (KProof.hyp 1).impE pTLeB
    let recT := KTm.iter (fList tyTwo) tyW2 t negStepClean bS
    let cand := iterStepCand (fList tyTwo) tyW2 inrHT negStepClean bS
    let notH := KTm.case h ktmTT ktmFF
    let pCand := mkNegCandCons h t bS
    let pCandNormEq := eqChain tyN1 [
      (cand.norm, mkCong tyN1 (KTm.var 0).norm cand pCand),
      ((ktmCons tyTwo notH recT).norm, KProof.lemma idxConsTwoNorm [notH, recT])
    ]
    let pCandLeCons := rwSubL tyN1 tyN1 (succN 5 recT.norm) consHT.norm
      (mkEqSym tyN1 cand.norm pCandNormEq)
      (rwSubR tyN1 tyN1 (succN 5 recT.norm) (succN 5 t.norm) (mkEqSym tyN1 consHT.norm pConsNorm)
        (succLeMonoN recT.norm t.norm 5 pRecNormLe))
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm consHT.norm bS.norm)).impE (pCandLeCons.andI (KProof.hyp 0))
    let pIterEq := (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrHT negStepClean bS)).impE pCandLeB
    let pIterNormLe := rwSubL tyN1 tyN1 cand.norm consHT.norm
      (mkCong tyN1 (KTm.var 0).norm cand (mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 consHT negStepClean bS) pIterEq))
      pCandLeCons
    KProof.impI (KFm.sub tyN1 tyN1 consHT.norm bS.norm) pIterNormLe
  mkEntry [tyW2, tyW2] ((KFm.sub tyN1 tyN1 u.norm b.norm).imp (KFm.sub tyN1 tyN1 iterUB.norm u.norm))
    ((myListInd tyTwo u phi pBase pStep))

-- 11: neg_iter_cons : (cons h t).norm <= b.norm -> iter (cons h t) negStep b = ktmCons tyTwo (not h) (iter t negStep b)
private def idxNegIterCons : Nat := 11
private def eNegIterCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let b := KTm.var 2
  let consHT := ktmCons tyTwo h t
  let prodTy := tyTwo.prod tyW2
  let inrHT := KTm.inr Ty.one prodTy (h.pair t)
  let pConsNorm := KProof.lemma idxConsTwoNorm [h, t]
  let pTLeCons := rwSubR tyN1 tyN1 t.norm (succN 5 t.norm)
    (mkEqSym tyN1 consHT.norm pConsNorm) (leStepN t.norm t.norm 5 (subRefl tyN1 t.norm))
  let pTLeB := (KProof.ax (KAxiom.s5Trans t.norm consHT.norm b.norm)).impE (pTLeCons.andI (KProof.hyp 0))
  let pRecNormLe := (KProof.lemma idxNegIterUnfold [t, b]).impE pTLeB
  let recT := KTm.iter (fList tyTwo) tyW2 t negStepClean b
  let cand := iterStepCand (fList tyTwo) tyW2 inrHT negStepClean b
  let notH := KTm.case h ktmTT ktmFF
  let pCand := mkNegCandCons h t b
  let pCandNormEq := eqChain tyN1 [
    (cand.norm, mkCong tyN1 (KTm.var 0).norm cand pCand),
    ((ktmCons tyTwo notH recT).norm, KProof.lemma idxConsTwoNorm [notH, recT])
  ]
  let pCandLeCons := rwSubL tyN1 tyN1 (succN 5 recT.norm) consHT.norm
    (mkEqSym tyN1 cand.norm pCandNormEq)
    (rwSubR tyN1 tyN1 (succN 5 recT.norm) (succN 5 t.norm) (mkEqSym tyN1 consHT.norm pConsNorm)
      (succLeMonoN recT.norm t.norm 5 pRecNormLe))
  let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm consHT.norm b.norm)).impE (pCandLeCons.andI (KProof.hyp 0))
  let pEq := eqChain tyW2 [
    (KTm.iter (fList tyTwo) tyW2 consHT negStepClean b,
      (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrHT negStepClean b)).impE pCandLeB),
    (cand, pCand)
  ]
  mkEntry [tyTwo, tyW2, tyW2]
    ((KFm.sub tyN1 tyN1 consHT.norm b.norm).imp
      (KFm.eq tyW2 (KTm.iter (fList tyTwo) tyW2 consHT negStepClean b) (ktmCons tyTwo notH recT)))
    (KProof.impI (KFm.sub tyN1 tyN1 consHT.norm b.norm) pEq)

-- 12: neg_iter_bound_eq : (u.norm <= b1.norm /\ u.norm <= b2.norm) -> iter u negStep b1 = iter u negStep b2
private def idxNegIterBoundEq : Nat := 12
private def eNegIterBoundEq : KThmEntry :=
  let u := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let ante := (KFm.sub tyN1 tyN1 u.norm b1.norm).and (KFm.sub tyN1 tyN1 u.norm b2.norm)
  let uPhi := KTm.var 0
  let b1Phi := KTm.var 2
  let b2Phi := KTm.var 3
  let antePhi := (KFm.sub tyN1 tyN1 uPhi.norm b1Phi.norm).and (KFm.sub tyN1 tyN1 uPhi.norm b2Phi.norm)
  let phi := antePhi.imp (KFm.eq tyW2 (KTm.iter (fList tyTwo) tyW2 uPhi negStepClean b1Phi)
    (KTm.iter (fList tyTwo) tyW2 uPhi negStepClean b2Phi))
  let pNilFor (b : KTm) (pLe : KProof) : KProof :=
    let nilTm := ktmNil tyTwo
    let prodTy := tyTwo.prod tyW2
    let nilIn := KTm.inl Ty.one prodTy KTm.unit
    let cand := iterStepCand (fList tyTwo) tyW2 nilIn negStepClean b
    let pCand := mkNegCandNil b
    let pCandLe := rwSubL tyN1 tyN1 nilTm.norm b.norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pLe
    eqChain tyW2 [
      (KTm.iter (fList tyTwo) tyW2 nilTm negStepClean b,
        (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 nilIn negStepClean b)).impE pCandLe),
      (cand, pCand)
    ]
  let pBase :=
    let b1B := KTm.var 1
    let b2B := KTm.var 2
    let nilTm := ktmNil tyTwo
    let anteB := (KFm.sub tyN1 tyN1 nilTm.norm b1B.norm).and (KFm.sub tyN1 tyN1 nilTm.norm b2B.norm)
    let p1 := pNilFor b1B (KProof.hyp 0).andE1
    let p2 := pNilFor b2B (KProof.hyp 0).andE2
    KProof.impI anteB (mkEqTrans tyW2 (KTm.iter (fList tyTwo) tyW2 nilTm negStepClean b1B)
      p1 (mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 nilTm negStepClean b2B) p2))
  let pStep :=
    let t := KTm.var 0
    let h := KTm.var 1
    let b1S := KTm.var 3
    let b2S := KTm.var 4
    let consHT := ktmCons tyTwo h t
    let anteS := (KFm.sub tyN1 tyN1 consHT.norm b1S.norm).and (KFm.sub tyN1 tyN1 consHT.norm b2S.norm)
    let pConsNorm := KProof.lemma idxConsTwoNorm [h, t]
    let pTLeCons := rwSubR tyN1 tyN1 t.norm (succN 5 t.norm)
      (mkEqSym tyN1 consHT.norm pConsNorm) (leStepN t.norm t.norm 5 (subRefl tyN1 t.norm))
    let pTLeB1 := (KProof.ax (KAxiom.s5Trans t.norm consHT.norm b1S.norm)).impE (pTLeCons.andI (KProof.hyp 0).andE1)
    let pTLeB2 := (KProof.ax (KAxiom.s5Trans t.norm consHT.norm b2S.norm)).impE (pTLeCons.andI (KProof.hyp 0).andE2)
    let pIH := (KProof.hyp 1).impE (pTLeB1.andI pTLeB2)
    let pUnf1 := (KProof.lemma idxNegIterCons [h, t, b1S]).impE (KProof.hyp 0).andE1
    let pUnf2 := (KProof.lemma idxNegIterCons [h, t, b2S]).impE (KProof.hyp 0).andE2
    let notH := KTm.case h ktmTT ktmFF
    let pMid := congConsTwo notH (KTm.iter (fList tyTwo) tyW2 t negStepClean b1S) pIH
    let pAll := eqChain tyW2 [
      (KTm.iter (fList tyTwo) tyW2 consHT negStepClean b1S, pUnf1),
      (ktmCons tyTwo notH (KTm.iter (fList tyTwo) tyW2 t negStepClean b1S), pMid),
      (ktmCons tyTwo notH (KTm.iter (fList tyTwo) tyW2 t negStepClean b2S),
        mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 consHT negStepClean b2S) pUnf2)
    ]
    KProof.impI anteS pAll
  mkEntry [tyW2, tyW2, tyW2] (ante.imp (KFm.eq tyW2 (KTm.iter (fList tyTwo) tyW2 u negStepClean b1)
    (KTm.iter (fList tyTwo) tyW2 u negStepClean b2)))
    ((myListInd tyTwo u phi pBase pStep))

-- 13: neg_bits_nil
private def idxNegBitsNil : Nat := 13
private def eNegBitsNil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let prodTy := tyTwo.prod tyW2
  let nilIn := KTm.inl Ty.one prodTy KTm.unit
  let cand := iterStepCand (fList tyTwo) tyW2 nilIn negStepClean nilTm
  let pCand := mkNegCandNil nilTm
  let pCandLe := rwSubL tyN1 tyN1 nilTm.norm nilTm.norm
    (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) (subRefl tyN1 nilTm.norm)
  let p := eqChain tyW2 [
    (neg_bits nilTm, (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 nilIn negStepClean nilTm)).impE pCandLe),
    (cand, pCand)
  ]
  mkEntry [] (KFm.eq tyW2 (neg_bits nilTm) nilTm) p

-- 14: neg_bits_cons
private def idxNegBitsCons : Nat := 14
private def eNegBitsCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let notH := KTm.case h ktmTT ktmFF
  let pUnf := (KProof.lemma idxNegIterCons [h, t, consHT]).impE (subRefl tyN1 consHT.norm)
  let pConsNorm := KProof.lemma idxConsTwoNorm [h, t]
  let pTLeCons := rwSubR tyN1 tyN1 t.norm (succN 5 t.norm)
    (mkEqSym tyN1 consHT.norm pConsNorm) (leStepN t.norm t.norm 5 (subRefl tyN1 t.norm))
  let pBnd := (KProof.lemma idxNegIterBoundEq [t, consHT, t]).impE (pTLeCons.andI (subRefl tyN1 t.norm))
  let p := eqChain tyW2 [
    (neg_bits consHT, pUnf),
    (ktmCons tyTwo notH (KTm.iter (fList tyTwo) tyW2 t negStepClean consHT),
      congConsTwo notH (KTm.iter (fList tyTwo) tyW2 t negStepClean consHT) pBnd)
  ]
  mkEntry [tyTwo, tyW2] (KFm.eq tyW2 (neg_bits consHT) (ktmCons tyTwo notH (neg_bits t))) p

-- ============================================================================
-- Stage 2: dup_bits
-- ============================================================================

-- Helper: cand(inl unit, dupStep, b) = ktmNil tyTwo
private def mkDupCandNil (b : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let br := iterBranchOf (fList tyTwo) tyW2 dupStep b
  let mapped := KTm.map (fList tyTwo) [tyW2] (KTm.inl Ty.one prodTy KTm.unit) [br]
  let consBr := ktmCons tyTwo (KTm.var 0).fst (ktmCons tyTwo (KTm.var 0).fst (KTm.var 0).snd)
  eqChain tyW2 [
    (KTm.case mapped (ktmNil tyTwo) consBr,
      mkCong tyW2 (KTm.case (KTm.var 0) (ktmNil tyTwo) consBr) mapped (mkMapListNil br)),
    (KTm.case (KTm.inl Ty.one prodTy KTm.unit) (ktmNil tyTwo) consBr,
      KProof.ax (KAxiom.d3BetaL prodTy KTm.unit (ktmNil tyTwo) consBr))
  ]

-- Helper: cand(inr (h, t), dupStep, b) = ktmCons tyTwo h (ktmCons tyTwo h (iter t dupStep b))
private def mkDupCandCons (h t b : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let br := iterBranchOf (fList tyTwo) tyW2 dupStep b
  let mapped := KTm.map (fList tyTwo) [tyW2] (KTm.inr Ty.one prodTy (h.pair t)) [br]
  let recT := ktmSubst0 t br
  let consBr := ktmCons tyTwo (KTm.var 0).fst (ktmCons tyTwo (KTm.var 0).fst (KTm.var 0).snd)
  let pairRec := h.pair recT
  eqChain tyW2 [
    (KTm.case mapped (ktmNil tyTwo) consBr,
      mkCong tyW2 (KTm.case (KTm.var 0) (ktmNil tyTwo) consBr) mapped (mkMapListCons h t br)),
    (KTm.case (KTm.inr Ty.one prodTy pairRec) (ktmNil tyTwo) consBr,
      KProof.ax (KAxiom.d3BetaR Ty.one pairRec (ktmNil tyTwo) consBr)),
    (ktmCons tyTwo pairRec.fst (ktmCons tyTwo pairRec.fst pairRec.snd),
      mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (ktmCons tyTwo (KTm.var 0) (ktmShift pairRec.snd)))
        pairRec.fst (KProof.ax (KAxiom.d2Fst h recT))),
    (ktmCons tyTwo h (ktmCons tyTwo h pairRec.snd),
      congConsTwo h (ktmCons tyTwo h pairRec.snd)
        (congConsTwo h pairRec.snd (KProof.ax (KAxiom.d2Snd h recT))))
  ]

-- 15: dup_nil_pair_norm : ((ktmNil tyTwo).pair (ktmNil tyTwo)).norm = S^7 0
private def idxDupNilPairNorm : Nat := 15
private def eDupNilPairNorm : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let p := eqChain tyN1 [
    ((nilTm.pair nilTm).norm, KProof.ax (KAxiom.n2Pair nilTm nilTm)),
    (ktmSucc (nilTm.norm.add nilTm.norm),
      mkCong tyN1 (ktmSucc ((KTm.var 0).add nilTm.norm)) nilTm.norm (KProof.lemma idxNilTwoNorm [])),
    (ktmSucc ((succN 3 ktmZeroN1).add nilTm.norm),
      mkCong tyN1 (ktmSucc ((succN 3 ktmZeroN1).add (KTm.var 0))) nilTm.norm (KProof.lemma idxNilTwoNorm [])),
    (ktmSucc ((succN 3 ktmZeroN1).add (succN 3 ktmZeroN1)),
      mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 3 ktmZeroN1).add (succN 3 ktmZeroN1))
        (addSuccL_N ktmZeroN1 (succN 3 ktmZeroN1) 3)),
    (succN 4 (ktmZeroN1.add (succN 3 ktmZeroN1)),
      congSuccN 4 (ktmZeroN1.add (succN 3 ktmZeroN1)) (KProof.lemma idxAddZeroL [succN 3 ktmZeroN1]))
  ]
  mkEntry [] (KFm.eq tyN1 (nilTm.pair nilTm).norm (succN 7 ktmZeroN1)) p

-- 16: dup_cons_pair_norm : ((cons h t).pair (cons h t)).norm = S^10 ((t.pair t).norm)
private def idxDupConsPairNorm : Nat := 16
private def eDupConsPairNorm : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let p := eqChain tyN1 [
    ((consHT.pair consHT).norm, KProof.ax (KAxiom.n2Pair consHT consHT)),
    (ktmSucc (consHT.norm.add consHT.norm),
      mkCong tyN1 (ktmSucc ((KTm.var 0).add (ktmShift consHT).norm)) consHT.norm
        (KProof.lemma idxConsTwoNorm [h, t])),
    (ktmSucc ((succN 5 t.norm).add consHT.norm),
      mkCong tyN1 (ktmSucc ((succN 5 (ktmShift t).norm).add (KTm.var 0))) consHT.norm
        (KProof.lemma idxConsTwoNorm [h, t])),
    (ktmSucc ((succN 5 t.norm).add (succN 5 t.norm)),
      mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 5 t.norm).add (succN 5 t.norm))
        (addSuccL_N t.norm (succN 5 t.norm) 5)),
    (succN 6 (t.norm.add (succN 5 t.norm)),
      congSuccN 6 (t.norm.add (succN 5 t.norm)) (addSuccR_N t.norm t.norm 5)),
    (succN 11 (t.norm.add t.norm),
      congSuccN 10 (ktmSucc (t.norm.add t.norm)) (mkEqSym tyN1 (t.pair t).norm (KProof.ax (KAxiom.n2Pair t t))))
  ]
  mkEntry [tyTwo, tyW2] (KFm.eq tyN1 (consHT.pair consHT).norm (succN 10 (t.pair t).norm)) p

-- 17: dup_iter_unfold : (u.pair u).norm <= b.norm -> (iter u dupStep b).norm <= (u.pair u).norm
private def idxDupIterUnfold : Nat := 17
private def eDupIterUnfold : KThmEntry :=
  let u := KTm.var 0
  let b := KTm.var 1
  let iterUB := KTm.iter (fList tyTwo) tyW2 u dupStep b
  let uPhi := KTm.var 0
  let bPhi := KTm.var 2
  let iterPhi := KTm.iter (fList tyTwo) tyW2 uPhi dupStep bPhi
  let phi := (KFm.sub tyN1 tyN1 (uPhi.pair uPhi).norm bPhi.norm).imp (KFm.sub tyN1 tyN1 iterPhi.norm (uPhi.pair uPhi).norm)
  let pBase :=
    let bB := KTm.var 1
    let nilTm := ktmNil tyTwo
    let prodTy := tyTwo.prod tyW2
    let nilIn := KTm.inl Ty.one prodTy KTm.unit
    let cand := iterStepCand (fList tyTwo) tyW2 nilIn dupStep bB
    let pCand := mkDupCandNil bB
    let pNilLePair := rwSubL tyN1 tyN1 (succN 3 ktmZeroN1) (nilTm.pair nilTm).norm
      (mkEqSym tyN1 nilTm.norm (KProof.lemma idxNilTwoNorm []))
      (rwSubR tyN1 tyN1 (succN 3 ktmZeroN1) (succN 7 ktmZeroN1)
        (mkEqSym tyN1 (nilTm.pair nilTm).norm (KProof.lemma idxDupNilPairNorm []))
        (leStepN (succN 3 ktmZeroN1) (succN 3 ktmZeroN1) 4 (subRefl tyN1 (succN 3 ktmZeroN1))))
    let pCandLePair := rwSubL tyN1 tyN1 nilTm.norm (nilTm.pair nilTm).norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pNilLePair
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (nilTm.pair nilTm).norm bB.norm)).impE
      (pCandLePair.andI (KProof.hyp 0))
    let pIterEq := eqChain tyW2 [
      (KTm.iter (fList tyTwo) tyW2 nilTm dupStep bB,
        (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 nilIn dupStep bB)).impE pCandLeB),
      (cand, pCand)
    ]
    let pNormLe := rwSubL tyN1 tyN1 nilTm.norm (nilTm.pair nilTm).norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 nilTm dupStep bB) pIterEq))
      pNilLePair
    KProof.impI (KFm.sub tyN1 tyN1 (nilTm.pair nilTm).norm bB.norm) pNormLe
  let pStep :=
    let t := KTm.var 0
    let h := KTm.var 1
    let bS := KTm.var 3
    let consHT := ktmCons tyTwo h t
    let prodTy := tyTwo.prod tyW2
    let inrHT := KTm.inr Ty.one prodTy (h.pair t)
    let pPairNorm := KProof.lemma idxDupConsPairNorm [h, t]
    let pTPairLe := rwSubR tyN1 tyN1 (t.pair t).norm (succN 10 (t.pair t).norm)
      (mkEqSym tyN1 (consHT.pair consHT).norm pPairNorm)
      (leStepN (t.pair t).norm (t.pair t).norm 10 (subRefl tyN1 (t.pair t).norm))
    let pTPairLeB := (KProof.ax (KAxiom.s5Trans (t.pair t).norm (consHT.pair consHT).norm bS.norm)).impE
      (pTPairLe.andI (KProof.hyp 0))
    let pRecLe := (KProof.hyp 1).impE pTPairLeB
    let recT := KTm.iter (fList tyTwo) tyW2 t dupStep bS
    let cand := iterStepCand (fList tyTwo) tyW2 inrHT dupStep bS
    let pCand := mkDupCandCons h t bS
    let pCandNormEq := eqChain tyN1 [
      (cand.norm, mkCong tyN1 (KTm.var 0).norm cand pCand),
      ((ktmCons tyTwo h (ktmCons tyTwo h recT)).norm, KProof.lemma idxConsTwoNorm [h, ktmCons tyTwo h recT]),
      (succN 5 (ktmCons tyTwo h recT).norm,
        congSuccN 5 (ktmCons tyTwo h recT).norm (KProof.lemma idxConsTwoNorm [h, recT]))
    ]
    let pCandLeConsPair := rwSubL tyN1 tyN1 (succN 10 recT.norm) (consHT.pair consHT).norm
      (mkEqSym tyN1 cand.norm pCandNormEq)
      (rwSubR tyN1 tyN1 (succN 10 recT.norm) (succN 10 (t.pair t).norm)
        (mkEqSym tyN1 (consHT.pair consHT).norm pPairNorm)
        (succLeMonoN recT.norm (t.pair t).norm 10 pRecLe))
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (consHT.pair consHT).norm bS.norm)).impE
      (pCandLeConsPair.andI (KProof.hyp 0))
    let pIterEq := (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrHT dupStep bS)).impE pCandLeB
    let pIterNormLe := rwSubL tyN1 tyN1 cand.norm (consHT.pair consHT).norm
      (mkCong tyN1 (KTm.var 0).norm cand (mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 consHT dupStep bS) pIterEq))
      pCandLeConsPair
    KProof.impI (KFm.sub tyN1 tyN1 (consHT.pair consHT).norm bS.norm) pIterNormLe
  mkEntry [tyW2, tyW2.prod tyW2]
    ((KFm.sub tyN1 tyN1 (u.pair u).norm b.norm).imp (KFm.sub tyN1 tyN1 iterUB.norm (u.pair u).norm))
    ((myListInd tyTwo u phi pBase pStep))

-- 18: dup_iter_cons : ((cons h t).pair (cons h t)).norm <= b.norm -> iter (cons h t) dupStep b = ktmCons h (ktmCons h (iter t dupStep b))
private def idxDupIterCons : Nat := 18
private def eDupIterCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let b := KTm.var 2
  let consHT := ktmCons tyTwo h t
  let prodTy := tyTwo.prod tyW2
  let inrHT := KTm.inr Ty.one prodTy (h.pair t)
  let pPairNorm := KProof.lemma idxDupConsPairNorm [h, t]
  let pTPairLe := rwSubR tyN1 tyN1 (t.pair t).norm (succN 10 (t.pair t).norm)
    (mkEqSym tyN1 (consHT.pair consHT).norm pPairNorm)
    (leStepN (t.pair t).norm (t.pair t).norm 10 (subRefl tyN1 (t.pair t).norm))
  let pTPairLeB := (KProof.ax (KAxiom.s5Trans (t.pair t).norm (consHT.pair consHT).norm b.norm)).impE
    (pTPairLe.andI (KProof.hyp 0))
  let pRecLe := (KProof.lemma idxDupIterUnfold [t, b]).impE pTPairLeB
  let recT := KTm.iter (fList tyTwo) tyW2 t dupStep b
  let cand := iterStepCand (fList tyTwo) tyW2 inrHT dupStep b
  let pCand := mkDupCandCons h t b
  let pCandNormEq := eqChain tyN1 [
    (cand.norm, mkCong tyN1 (KTm.var 0).norm cand pCand),
    ((ktmCons tyTwo h (ktmCons tyTwo h recT)).norm, KProof.lemma idxConsTwoNorm [h, ktmCons tyTwo h recT]),
    (succN 5 (ktmCons tyTwo h recT).norm,
      congSuccN 5 (ktmCons tyTwo h recT).norm (KProof.lemma idxConsTwoNorm [h, recT]))
  ]
  let pCandLeConsPair := rwSubL tyN1 tyN1 (succN 10 recT.norm) (consHT.pair consHT).norm
    (mkEqSym tyN1 cand.norm pCandNormEq)
    (rwSubR tyN1 tyN1 (succN 10 recT.norm) (succN 10 (t.pair t).norm)
      (mkEqSym tyN1 (consHT.pair consHT).norm pPairNorm)
      (succLeMonoN recT.norm (t.pair t).norm 10 pRecLe))
  let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (consHT.pair consHT).norm b.norm)).impE
    (pCandLeConsPair.andI (KProof.hyp 0))
  let pEq := eqChain tyW2 [
    (KTm.iter (fList tyTwo) tyW2 consHT dupStep b,
      (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrHT dupStep b)).impE pCandLeB),
    (cand, pCand)
  ]
  mkEntry [tyTwo, tyW2, tyW2.prod tyW2]
    ((KFm.sub tyN1 tyN1 (consHT.pair consHT).norm b.norm).imp
      (KFm.eq tyW2 (KTm.iter (fList tyTwo) tyW2 consHT dupStep b) (ktmCons tyTwo h (ktmCons tyTwo h recT))))
    (KProof.impI (KFm.sub tyN1 tyN1 (consHT.pair consHT).norm b.norm) pEq)

-- 19: dup_iter_bound_eq
private def idxDupIterBoundEq : Nat := 19
private def eDupIterBoundEq : KThmEntry :=
  let u := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let ante := (KFm.sub tyN1 tyN1 (u.pair u).norm b1.norm).and (KFm.sub tyN1 tyN1 (u.pair u).norm b2.norm)
  let uPhi := KTm.var 0
  let b1Phi := KTm.var 2
  let b2Phi := KTm.var 3
  let antePhi := (KFm.sub tyN1 tyN1 (uPhi.pair uPhi).norm b1Phi.norm).and (KFm.sub tyN1 tyN1 (uPhi.pair uPhi).norm b2Phi.norm)
  let phi := antePhi.imp (KFm.eq tyW2 (KTm.iter (fList tyTwo) tyW2 uPhi dupStep b1Phi)
    (KTm.iter (fList tyTwo) tyW2 uPhi dupStep b2Phi))
  let pNilFor (b : KTm) (pLe : KProof) : KProof :=
    let nilTm := ktmNil tyTwo
    let prodTy := tyTwo.prod tyW2
    let nilIn := KTm.inl Ty.one prodTy KTm.unit
    let cand := iterStepCand (fList tyTwo) tyW2 nilIn dupStep b
    let pCand := mkDupCandNil b
    let pNilLePair := rwSubL tyN1 tyN1 (succN 3 ktmZeroN1) (nilTm.pair nilTm).norm
      (mkEqSym tyN1 nilTm.norm (KProof.lemma idxNilTwoNorm []))
      (rwSubR tyN1 tyN1 (succN 3 ktmZeroN1) (succN 7 ktmZeroN1)
        (mkEqSym tyN1 (nilTm.pair nilTm).norm (KProof.lemma idxDupNilPairNorm []))
        (leStepN (succN 3 ktmZeroN1) (succN 3 ktmZeroN1) 4 (subRefl tyN1 (succN 3 ktmZeroN1))))
    let pCandLePair := rwSubL tyN1 tyN1 nilTm.norm (nilTm.pair nilTm).norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pNilLePair
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (nilTm.pair nilTm).norm b.norm)).impE (pCandLePair.andI pLe)
    eqChain tyW2 [
      (KTm.iter (fList tyTwo) tyW2 nilTm dupStep b,
        (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 nilIn dupStep b)).impE pCandLeB),
      (cand, pCand)
    ]
  let pBase :=
    let b1B := KTm.var 1
    let b2B := KTm.var 2
    let nilTm := ktmNil tyTwo
    let anteB := (KFm.sub tyN1 tyN1 (nilTm.pair nilTm).norm b1B.norm).and (KFm.sub tyN1 tyN1 (nilTm.pair nilTm).norm b2B.norm)
    let p1 := pNilFor b1B (KProof.hyp 0).andE1
    let p2 := pNilFor b2B (KProof.hyp 0).andE2
    KProof.impI anteB (mkEqTrans tyW2 (KTm.iter (fList tyTwo) tyW2 nilTm dupStep b1B)
      p1 (mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 nilTm dupStep b2B) p2))
  let pStep :=
    let t := KTm.var 0
    let h := KTm.var 1
    let b1S := KTm.var 3
    let b2S := KTm.var 4
    let consHT := ktmCons tyTwo h t
    let anteS := (KFm.sub tyN1 tyN1 (consHT.pair consHT).norm b1S.norm).and
      (KFm.sub tyN1 tyN1 (consHT.pair consHT).norm b2S.norm)
    let pPairNorm := KProof.lemma idxDupConsPairNorm [h, t]
    let pTPairLe := rwSubR tyN1 tyN1 (t.pair t).norm (succN 10 (t.pair t).norm)
      (mkEqSym tyN1 (consHT.pair consHT).norm pPairNorm)
      (leStepN (t.pair t).norm (t.pair t).norm 10 (subRefl tyN1 (t.pair t).norm))
    let pTLeB1 := (KProof.ax (KAxiom.s5Trans (t.pair t).norm (consHT.pair consHT).norm b1S.norm)).impE
      (pTPairLe.andI (KProof.hyp 0).andE1)
    let pTLeB2 := (KProof.ax (KAxiom.s5Trans (t.pair t).norm (consHT.pair consHT).norm b2S.norm)).impE
      (pTPairLe.andI (KProof.hyp 0).andE2)
    let pIH := (KProof.hyp 1).impE (pTLeB1.andI pTLeB2)
    let pUnf1 := (KProof.lemma idxDupIterCons [h, t, b1S]).impE (KProof.hyp 0).andE1
    let pUnf2 := (KProof.lemma idxDupIterCons [h, t, b2S]).impE (KProof.hyp 0).andE2
    let pMid := congConsTwo h (ktmCons tyTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep b1S))
      (congConsTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep b1S) pIH)
    let pAll := eqChain tyW2 [
      (KTm.iter (fList tyTwo) tyW2 consHT dupStep b1S, pUnf1),
      (ktmCons tyTwo h (ktmCons tyTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep b1S)), pMid),
      (ktmCons tyTwo h (ktmCons tyTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep b2S)),
        mkEqSym tyW2 (KTm.iter (fList tyTwo) tyW2 consHT dupStep b2S) pUnf2)
    ]
    KProof.impI anteS pAll
  mkEntry [tyW2, tyW2.prod tyW2, tyW2.prod tyW2]
    (ante.imp (KFm.eq tyW2 (KTm.iter (fList tyTwo) tyW2 u dupStep b1) (KTm.iter (fList tyTwo) tyW2 u dupStep b2)))
    ((myListInd tyTwo u phi pBase pStep))

-- 20: dup_bits_nil
private def idxDupBitsNil : Nat := 20
private def eDupBitsNil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let prodTy := tyTwo.prod tyW2
  let nilIn := KTm.inl Ty.one prodTy KTm.unit
  let b := nilTm.pair nilTm
  let cand := iterStepCand (fList tyTwo) tyW2 nilIn dupStep b
  let pCand := mkDupCandNil b
  let pNilLePair := rwSubL tyN1 tyN1 (succN 3 ktmZeroN1) b.norm
    (mkEqSym tyN1 nilTm.norm (KProof.lemma idxNilTwoNorm []))
    (rwSubR tyN1 tyN1 (succN 3 ktmZeroN1) (succN 7 ktmZeroN1)
      (mkEqSym tyN1 b.norm (KProof.lemma idxDupNilPairNorm []))
      (leStepN (succN 3 ktmZeroN1) (succN 3 ktmZeroN1) 4 (subRefl tyN1 (succN 3 ktmZeroN1))))
  let pCandLe := rwSubL tyN1 tyN1 nilTm.norm b.norm
    (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pNilLePair
  let p := eqChain tyW2 [
    (dup_bits nilTm, (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 nilIn dupStep b)).impE pCandLe),
    (cand, pCand)
  ]
  mkEntry [] (KFm.eq tyW2 (dup_bits nilTm) nilTm) p

-- 21: dup_bits_cons
private def idxDupBitsCons : Nat := 21
private def eDupBitsCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyTwo h t
  let bBig := consHT.pair consHT
  let bSmall := t.pair t
  let pUnf := (KProof.lemma idxDupIterCons [h, t, bBig]).impE (subRefl tyN1 bBig.norm)
  let pPairNorm := KProof.lemma idxDupConsPairNorm [h, t]
  let pTPairLe := rwSubR tyN1 tyN1 bSmall.norm (succN 10 bSmall.norm)
    (mkEqSym tyN1 bBig.norm pPairNorm)
    (leStepN bSmall.norm bSmall.norm 10 (subRefl tyN1 bSmall.norm))
  let pBnd := (KProof.lemma idxDupIterBoundEq [t, bBig, bSmall]).impE (pTPairLe.andI (subRefl tyN1 bSmall.norm))
  let p := eqChain tyW2 [
    (dup_bits consHT, pUnf),
    (ktmCons tyTwo h (ktmCons tyTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep bBig)),
      congConsTwo h (ktmCons tyTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep bBig))
        (congConsTwo h (KTm.iter (fList tyTwo) tyW2 t dupStep bBig) pBnd))
  ]
  mkEntry [tyTwo, tyW2] (KFm.eq tyW2 (dup_bits consHT) (ktmCons tyTwo h (ktmCons tyTwo h (dup_bits t)))) p

-- ============================================================================
-- Stage 3: false_run
-- ============================================================================

private def tyN1Trip : Ty := tyN1.prod (tyN1.prod tyN1)
private def mkTrip (n : KTm) : KTm := n.pair (n.pair n)

private def mkMapN1Nil (br : KTm) : KProof :=
  let unf := Ty.one.sum tyW2
  eqChain unf [
    (KTm.map fN1 [tyN1] (KTm.inl Ty.one tyN1 KTm.unit) [br],
      KProof.ax (KAxiom.d5SumL Ty.one (Ty.var 0) [tyN1] [br] KTm.unit)),
    (KTm.inl Ty.one tyW2 (KTm.map Ty.one [tyN1] KTm.unit [br]),
      mkCong unf (KTm.inl Ty.one tyW2 (KTm.var 0)) (KTm.map Ty.one [tyN1] KTm.unit [br])
        (KProof.ax (KAxiom.d5One [tyN1] [br])))
  ]

private def mkMapN1Succ (k br : KTm) : KProof :=
  let unf := Ty.one.sum tyW2
  eqChain unf [
    (KTm.map fN1 [tyN1] (KTm.inr Ty.one tyN1 k) [br],
      KProof.ax (KAxiom.d5SumR Ty.one (Ty.var 0) [tyN1] [br] k)),
    (KTm.inr Ty.one tyW2 (KTm.map (Ty.var 0) [tyN1] k [br]),
      mkCong unf (KTm.inr Ty.one tyW2 (KTm.var 0)) (KTm.map (Ty.var 0) [tyN1] k [br])
        (KProof.ax (KAxiom.d5Var [tyN1] [br] 0 k)))
  ]

private def mkFalseCandZero (b : KTm) : KProof :=
  let br := iterBranchOf fN1 tyW2 falseStep b
  let mapped := KTm.map fN1 [tyN1] (KTm.inl Ty.one tyN1 KTm.unit) [br]
  let consBr := ktmCons tyTwo ktmFF (KTm.var 0)
  eqChain tyW2 [
    (KTm.case mapped (ktmNil tyTwo) consBr,
      mkCong tyW2 (KTm.case (KTm.var 0) (ktmNil tyTwo) consBr) mapped (mkMapN1Nil br)),
    (KTm.case (KTm.inl Ty.one tyW2 KTm.unit) (ktmNil tyTwo) consBr,
      KProof.ax (KAxiom.d3BetaL tyW2 KTm.unit (ktmNil tyTwo) consBr))
  ]

private def mkFalseCandSucc (k b : KTm) : KProof :=
  let br := iterBranchOf fN1 tyW2 falseStep b
  let mapped := KTm.map fN1 [tyN1] (KTm.inr Ty.one tyN1 k) [br]
  let recK := ktmSubst0 k br
  let consBr := ktmCons tyTwo ktmFF (KTm.var 0)
  eqChain tyW2 [
    (KTm.case mapped (ktmNil tyTwo) consBr,
      mkCong tyW2 (KTm.case (KTm.var 0) (ktmNil tyTwo) consBr) mapped (mkMapN1Succ k br)),
    (KTm.case (KTm.inr Ty.one tyW2 recK) (ktmNil tyTwo) consBr,
      KProof.ax (KAxiom.d3BetaR Ty.one recK (ktmNil tyTwo) consBr))
  ]

-- 22: false_zero_trip_norm : (0, (0, 0)).norm = S^11 0
private def idxFalseZeroTripNorm : Nat := 22
private def eFalseZeroTripNorm : KThmEntry :=
  let z := ktmZeroN1
  let p00 := eqChain tyN1 [
    ((z.pair z).norm, KProof.ax (KAxiom.n2Pair z z)),
    (ktmSucc (z.norm.add z.norm),
      mkCong tyN1 (ktmSucc ((KTm.var 0).add z.norm)) z.norm (KProof.lemma idxZeroN1Norm [])),
    (ktmSucc ((succN 3 ktmZeroN1).add z.norm),
      mkCong tyN1 (ktmSucc ((succN 3 ktmZeroN1).add (KTm.var 0))) z.norm (KProof.lemma idxZeroN1Norm [])),
    (ktmSucc ((succN 3 ktmZeroN1).add (succN 3 ktmZeroN1)),
      mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 3 ktmZeroN1).add (succN 3 ktmZeroN1))
        (addSuccL_N ktmZeroN1 (succN 3 ktmZeroN1) 3)),
    (succN 4 (ktmZeroN1.add (succN 3 ktmZeroN1)),
      congSuccN 4 (ktmZeroN1.add (succN 3 ktmZeroN1)) (KProof.lemma idxAddZeroL [succN 3 ktmZeroN1]))
  ]
  let p := eqChain tyN1 [
    ((mkTrip z).norm, KProof.ax (KAxiom.n2Pair z (z.pair z))),
    (ktmSucc (z.norm.add (z.pair z).norm),
      mkCong tyN1 (ktmSucc ((KTm.var 0).add (z.pair z).norm)) z.norm (KProof.lemma idxZeroN1Norm [])),
    (ktmSucc ((succN 3 ktmZeroN1).add (z.pair z).norm),
      mkCong tyN1 (ktmSucc ((succN 3 ktmZeroN1).add (KTm.var 0))) (z.pair z).norm p00),
    (ktmSucc ((succN 3 ktmZeroN1).add (succN 7 ktmZeroN1)),
      mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 3 ktmZeroN1).add (succN 7 ktmZeroN1))
        (addSuccL_N ktmZeroN1 (succN 7 ktmZeroN1) 3)),
    (succN 4 (ktmZeroN1.add (succN 7 ktmZeroN1)),
      congSuccN 4 (ktmZeroN1.add (succN 7 ktmZeroN1)) (KProof.lemma idxAddZeroL [succN 7 ktmZeroN1]))
  ]
  mkEntry [] (KFm.eq tyN1 (mkTrip z).norm (succN 11 ktmZeroN1)) p

-- 23: false_succ_trip_norm : (mkTrip (S k)).norm = S^6 ((mkTrip k).norm)
private def idxFalseSuccTripNorm : Nat := 23
private def eFalseSuccTripNorm : KThmEntry :=
  let k := KTm.var 0
  let sk := ktmSucc k
  let pInner := eqChain tyN1 [
    ((sk.pair sk).norm, KProof.ax (KAxiom.n2Pair sk sk)),
    (ktmSucc (sk.norm.add sk.norm),
      mkCong tyN1 (ktmSucc ((KTm.var 0).add (ktmShift sk).norm)) sk.norm (KProof.lemma idxSuccN1Norm [k])),
    (ktmSucc ((succN 2 k.norm).add sk.norm),
      mkCong tyN1 (ktmSucc ((succN 2 (ktmShift k).norm).add (KTm.var 0))) sk.norm (KProof.lemma idxSuccN1Norm [k])),
    (ktmSucc ((succN 2 k.norm).add (succN 2 k.norm)),
      mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 2 k.norm).add (succN 2 k.norm))
        (addSuccL_N k.norm (succN 2 k.norm) 2)),
    (succN 3 (k.norm.add (succN 2 k.norm)),
      congSuccN 3 (k.norm.add (succN 2 k.norm)) (addSuccR_N k.norm k.norm 2)),
    (succN 5 (k.norm.add k.norm),
      congSuccN 4 (ktmSucc (k.norm.add k.norm)) (mkEqSym tyN1 (k.pair k).norm (KProof.ax (KAxiom.n2Pair k k))))
  ]
  let pOuter := eqChain tyN1 [
    ((mkTrip sk).norm, KProof.ax (KAxiom.n2Pair sk (sk.pair sk))),
    (ktmSucc (sk.norm.add (sk.pair sk).norm),
      mkCong tyN1 (ktmSucc ((KTm.var 0).add (ktmShift (sk.pair sk)).norm)) sk.norm (KProof.lemma idxSuccN1Norm [k])),
    (ktmSucc ((succN 2 k.norm).add (sk.pair sk).norm),
      mkCong tyN1 (ktmSucc ((succN 2 (ktmShift k).norm).add (KTm.var 0))) (sk.pair sk).norm pInner),
    (ktmSucc ((succN 2 k.norm).add (succN 4 (k.pair k).norm)),
      mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 2 k.norm).add (succN 4 (k.pair k).norm))
        (addSuccL_N k.norm (succN 4 (k.pair k).norm) 2)),
    (succN 3 (k.norm.add (succN 4 (k.pair k).norm)),
      congSuccN 3 (k.norm.add (succN 4 (k.pair k).norm)) (addSuccR_N k.norm (k.pair k).norm 4)),
    (succN 7 (k.norm.add (k.pair k).norm),
      congSuccN 6 (ktmSucc (k.norm.add (k.pair k).norm))
        (mkEqSym tyN1 (mkTrip k).norm (KProof.ax (KAxiom.n2Pair k (k.pair k)))))
  ]
  mkEntry [tyN1] (KFm.eq tyN1 (mkTrip sk).norm (succN 6 (mkTrip k).norm)) pOuter

-- 24: false_iter_unfold : (mkTrip n).norm <= b.norm -> (iter n falseStep b).norm <= (mkTrip n).norm
private def idxFalseIterUnfold : Nat := 24
private def eFalseIterUnfold : KThmEntry :=
  let n := KTm.var 0
  let b := KTm.var 1
  let iterNB := KTm.iter fN1 tyW2 n falseStep b
  let nPhi := KTm.var 0
  let bPhi := KTm.var 2
  let iterPhi := KTm.iter fN1 tyW2 nPhi falseStep bPhi
  let phi := (KFm.sub tyN1 tyN1 (mkTrip nPhi).norm bPhi.norm).imp (KFm.sub tyN1 tyN1 iterPhi.norm (mkTrip nPhi).norm)
  let pBase :=
    let bB := KTm.var 1
    let z := ktmZeroN1
    let zIn := KTm.inl Ty.one tyN1 KTm.unit
    let nilTm := ktmNil tyTwo
    let cand := iterStepCand fN1 tyW2 zIn falseStep bB
    let pCand := mkFalseCandZero bB
    let pNilLeTrip := rwSubL tyN1 tyN1 (succN 3 ktmZeroN1) (mkTrip z).norm
      (mkEqSym tyN1 nilTm.norm (KProof.lemma idxNilTwoNorm []))
      (rwSubR tyN1 tyN1 (succN 3 ktmZeroN1) (succN 11 ktmZeroN1)
        (mkEqSym tyN1 (mkTrip z).norm (KProof.lemma idxFalseZeroTripNorm []))
        (leStepN (succN 3 ktmZeroN1) (succN 3 ktmZeroN1) 8 (subRefl tyN1 (succN 3 ktmZeroN1))))
    let pCandLeTrip := rwSubL tyN1 tyN1 nilTm.norm (mkTrip z).norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pNilLeTrip
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (mkTrip z).norm bB.norm)).impE
      (pCandLeTrip.andI (KProof.hyp 0))
    let pIterEq := eqChain tyW2 [
      (KTm.iter fN1 tyW2 z falseStep bB,
        (KProof.ax (KAxiom.i1 fN1 tyW2 zIn falseStep bB)).impE pCandLeB),
      (cand, pCand)
    ]
    let pNormLe := rwSubL tyN1 tyN1 nilTm.norm (mkTrip z).norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 (KTm.iter fN1 tyW2 z falseStep bB) pIterEq))
      pNilLeTrip
    KProof.impI (KFm.sub tyN1 tyN1 (mkTrip z).norm bB.norm) pNormLe
  let pStep :=
    let k := KTm.var 0
    let bS := KTm.var 2
    let sk := ktmSucc k
    let inrK := KTm.inr Ty.one tyN1 k
    let pTripNorm := KProof.lemma idxFalseSuccTripNorm [k]
    let pKTripLe := rwSubR tyN1 tyN1 (mkTrip k).norm (succN 6 (mkTrip k).norm)
      (mkEqSym tyN1 (mkTrip sk).norm pTripNorm)
      (leStepN (mkTrip k).norm (mkTrip k).norm 6 (subRefl tyN1 (mkTrip k).norm))
    let pKTripLeB := (KProof.ax (KAxiom.s5Trans (mkTrip k).norm (mkTrip sk).norm bS.norm)).impE
      (pKTripLe.andI (KProof.hyp 0))
    let pRecLe := (KProof.hyp 1).impE pKTripLeB
    let recK := KTm.iter fN1 tyW2 k falseStep bS
    let cand := iterStepCand fN1 tyW2 inrK falseStep bS
    let pCand := mkFalseCandSucc k bS
    let pCandNormEq := eqChain tyN1 [
      (cand.norm, mkCong tyN1 (KTm.var 0).norm cand pCand),
      ((ktmCons tyTwo ktmFF recK).norm, KProof.lemma idxConsTwoNorm [ktmFF, recK])
    ]
    let pS5RecLe := succLeMonoN recK.norm (mkTrip k).norm 5 pRecLe
    let pS5ToS6 := leStepN (succN 5 recK.norm) (succN 5 (mkTrip k).norm) 1 pS5RecLe
    let pCandLeSTrip := rwSubL tyN1 tyN1 (succN 5 recK.norm) (mkTrip sk).norm
      (mkEqSym tyN1 cand.norm pCandNormEq)
      (rwSubR tyN1 tyN1 (succN 5 recK.norm) (succN 6 (mkTrip k).norm)
        (mkEqSym tyN1 (mkTrip sk).norm pTripNorm) pS5ToS6)
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (mkTrip sk).norm bS.norm)).impE
      (pCandLeSTrip.andI (KProof.hyp 0))
    let pIterEq := (KProof.ax (KAxiom.i1 fN1 tyW2 inrK falseStep bS)).impE pCandLeB
    let pIterNormLe := rwSubL tyN1 tyN1 cand.norm (mkTrip sk).norm
      (mkCong tyN1 (KTm.var 0).norm cand (mkEqSym tyW2 (KTm.iter fN1 tyW2 sk falseStep bS) pIterEq))
      pCandLeSTrip
    KProof.impI (KFm.sub tyN1 tyN1 (mkTrip sk).norm bS.norm) pIterNormLe
  mkEntry [tyN1, tyN1Trip]
    ((KFm.sub tyN1 tyN1 (mkTrip n).norm b.norm).imp (KFm.sub tyN1 tyN1 iterNB.norm (mkTrip n).norm))
    ((myN1Ind n phi pBase pStep))

-- 25: false_iter_succ : (mkTrip (S k)).norm <= b.norm -> iter (S k) falseStep b = ktmCons FF (iter k falseStep b)
private def idxFalseIterSucc : Nat := 25
private def eFalseIterSucc : KThmEntry :=
  let k := KTm.var 0
  let b := KTm.var 1
  let sk := ktmSucc k
  let inrK := KTm.inr Ty.one tyN1 k
  let pTripNorm := KProof.lemma idxFalseSuccTripNorm [k]
  let pKTripLe := rwSubR tyN1 tyN1 (mkTrip k).norm (succN 6 (mkTrip k).norm)
    (mkEqSym tyN1 (mkTrip sk).norm pTripNorm)
    (leStepN (mkTrip k).norm (mkTrip k).norm 6 (subRefl tyN1 (mkTrip k).norm))
  let pKTripLeB := (KProof.ax (KAxiom.s5Trans (mkTrip k).norm (mkTrip sk).norm b.norm)).impE
    (pKTripLe.andI (KProof.hyp 0))
  let pRecLe := (KProof.lemma idxFalseIterUnfold [k, b]).impE pKTripLeB
  let recK := KTm.iter fN1 tyW2 k falseStep b
  let cand := iterStepCand fN1 tyW2 inrK falseStep b
  let pCand := mkFalseCandSucc k b
  let pCandNormEq := eqChain tyN1 [
    (cand.norm, mkCong tyN1 (KTm.var 0).norm cand pCand),
    ((ktmCons tyTwo ktmFF recK).norm, KProof.lemma idxConsTwoNorm [ktmFF, recK])
  ]
  let pS5RecLe := succLeMonoN recK.norm (mkTrip k).norm 5 pRecLe
  let pS5ToS6 := leStepN (succN 5 recK.norm) (succN 5 (mkTrip k).norm) 1 pS5RecLe
  let pCandLeSTrip := rwSubL tyN1 tyN1 (succN 5 recK.norm) (mkTrip sk).norm
    (mkEqSym tyN1 cand.norm pCandNormEq)
    (rwSubR tyN1 tyN1 (succN 5 recK.norm) (succN 6 (mkTrip k).norm)
      (mkEqSym tyN1 (mkTrip sk).norm pTripNorm) pS5ToS6)
  let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (mkTrip sk).norm b.norm)).impE
    (pCandLeSTrip.andI (KProof.hyp 0))
  let pEq := eqChain tyW2 [
    (KTm.iter fN1 tyW2 sk falseStep b,
      (KProof.ax (KAxiom.i1 fN1 tyW2 inrK falseStep b)).impE pCandLeB),
    (cand, pCand)
  ]
  mkEntry [tyN1, tyN1Trip]
    ((KFm.sub tyN1 tyN1 (mkTrip sk).norm b.norm).imp
      (KFm.eq tyW2 (KTm.iter fN1 tyW2 sk falseStep b) (ktmCons tyTwo ktmFF recK)))
    (KProof.impI (KFm.sub tyN1 tyN1 (mkTrip sk).norm b.norm) pEq)

-- 26: false_iter_bound_eq
private def idxFalseIterBoundEq : Nat := 26
private def eFalseIterBoundEq : KThmEntry :=
  let n := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let ante := (KFm.sub tyN1 tyN1 (mkTrip n).norm b1.norm).and (KFm.sub tyN1 tyN1 (mkTrip n).norm b2.norm)
  let nPhi := KTm.var 0
  let b1Phi := KTm.var 2
  let b2Phi := KTm.var 3
  let antePhi := (KFm.sub tyN1 tyN1 (mkTrip nPhi).norm b1Phi.norm).and (KFm.sub tyN1 tyN1 (mkTrip nPhi).norm b2Phi.norm)
  let phi := antePhi.imp (KFm.eq tyW2 (KTm.iter fN1 tyW2 nPhi falseStep b1Phi) (KTm.iter fN1 tyW2 nPhi falseStep b2Phi))
  let pZeroFor (b : KTm) (pLe : KProof) : KProof :=
    let z := ktmZeroN1
    let zIn := KTm.inl Ty.one tyN1 KTm.unit
    let nilTm := ktmNil tyTwo
    let cand := iterStepCand fN1 tyW2 zIn falseStep b
    let pCand := mkFalseCandZero b
    let pNilLeTrip := rwSubL tyN1 tyN1 (succN 3 ktmZeroN1) (mkTrip z).norm
      (mkEqSym tyN1 nilTm.norm (KProof.lemma idxNilTwoNorm []))
      (rwSubR tyN1 tyN1 (succN 3 ktmZeroN1) (succN 11 ktmZeroN1)
        (mkEqSym tyN1 (mkTrip z).norm (KProof.lemma idxFalseZeroTripNorm []))
        (leStepN (succN 3 ktmZeroN1) (succN 3 ktmZeroN1) 8 (subRefl tyN1 (succN 3 ktmZeroN1))))
    let pCandLeTrip := rwSubL tyN1 tyN1 nilTm.norm (mkTrip z).norm
      (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pNilLeTrip
    let pCandLeB := (KProof.ax (KAxiom.s5Trans cand.norm (mkTrip z).norm b.norm)).impE (pCandLeTrip.andI pLe)
    eqChain tyW2 [
      (KTm.iter fN1 tyW2 z falseStep b,
        (KProof.ax (KAxiom.i1 fN1 tyW2 zIn falseStep b)).impE pCandLeB),
      (cand, pCand)
    ]
  let pBase :=
    let b1B := KTm.var 1
    let b2B := KTm.var 2
    let z := ktmZeroN1
    let anteB := (KFm.sub tyN1 tyN1 (mkTrip z).norm b1B.norm).and (KFm.sub tyN1 tyN1 (mkTrip z).norm b2B.norm)
    let p1 := pZeroFor b1B (KProof.hyp 0).andE1
    let p2 := pZeroFor b2B (KProof.hyp 0).andE2
    KProof.impI anteB (mkEqTrans tyW2 (KTm.iter fN1 tyW2 z falseStep b1B)
      p1 (mkEqSym tyW2 (KTm.iter fN1 tyW2 z falseStep b2B) p2))
  let pStep :=
    let k := KTm.var 0
    let b1S := KTm.var 2
    let b2S := KTm.var 3
    let sk := ktmSucc k
    let anteS := (KFm.sub tyN1 tyN1 (mkTrip sk).norm b1S.norm).and (KFm.sub tyN1 tyN1 (mkTrip sk).norm b2S.norm)
    let pTripNorm := KProof.lemma idxFalseSuccTripNorm [k]
    let pKTripLe := rwSubR tyN1 tyN1 (mkTrip k).norm (succN 6 (mkTrip k).norm)
      (mkEqSym tyN1 (mkTrip sk).norm pTripNorm)
      (leStepN (mkTrip k).norm (mkTrip k).norm 6 (subRefl tyN1 (mkTrip k).norm))
    let pKLeB1 := (KProof.ax (KAxiom.s5Trans (mkTrip k).norm (mkTrip sk).norm b1S.norm)).impE
      (pKTripLe.andI (KProof.hyp 0).andE1)
    let pKLeB2 := (KProof.ax (KAxiom.s5Trans (mkTrip k).norm (mkTrip sk).norm b2S.norm)).impE
      (pKTripLe.andI (KProof.hyp 0).andE2)
    let pIH := (KProof.hyp 1).impE (pKLeB1.andI pKLeB2)
    let pUnf1 := (KProof.lemma idxFalseIterSucc [k, b1S]).impE (KProof.hyp 0).andE1
    let pUnf2 := (KProof.lemma idxFalseIterSucc [k, b2S]).impE (KProof.hyp 0).andE2
    let pMid := congConsTwo ktmFF (KTm.iter fN1 tyW2 k falseStep b1S) pIH
    let pAll := eqChain tyW2 [
      (KTm.iter fN1 tyW2 sk falseStep b1S, pUnf1),
      (ktmCons tyTwo ktmFF (KTm.iter fN1 tyW2 k falseStep b1S), pMid),
      (ktmCons tyTwo ktmFF (KTm.iter fN1 tyW2 k falseStep b2S),
        mkEqSym tyW2 (KTm.iter fN1 tyW2 sk falseStep b2S) pUnf2)
    ]
    KProof.impI anteS pAll
  mkEntry [tyN1, tyN1Trip, tyN1Trip]
    (ante.imp (KFm.eq tyW2 (KTm.iter fN1 tyW2 n falseStep b1) (KTm.iter fN1 tyW2 n falseStep b2)))
    ((myN1Ind n phi pBase pStep))

-- 27: false_run_zero
private def idxFalseRunZero : Nat := 27
private def eFalseRunZero : KThmEntry :=
  let z := ktmZeroN1
  let zIn := KTm.inl Ty.one tyN1 KTm.unit
  let nilTm := ktmNil tyTwo
  let b := mkTrip z
  let cand := iterStepCand fN1 tyW2 zIn falseStep b
  let pCand := mkFalseCandZero b
  let pNilLeTrip := rwSubL tyN1 tyN1 (succN 3 ktmZeroN1) b.norm
    (mkEqSym tyN1 nilTm.norm (KProof.lemma idxNilTwoNorm []))
    (rwSubR tyN1 tyN1 (succN 3 ktmZeroN1) (succN 11 ktmZeroN1)
      (mkEqSym tyN1 b.norm (KProof.lemma idxFalseZeroTripNorm []))
      (leStepN (succN 3 ktmZeroN1) (succN 3 ktmZeroN1) 8 (subRefl tyN1 (succN 3 ktmZeroN1))))
  let pCandLe := rwSubL tyN1 tyN1 nilTm.norm b.norm
    (mkCong tyN1 (KTm.var 0).norm nilTm (mkEqSym tyW2 cand pCand)) pNilLeTrip
  let p := eqChain tyW2 [
    (false_run z, (KProof.ax (KAxiom.i1 fN1 tyW2 zIn falseStep b)).impE pCandLe),
    (cand, pCand)
  ]
  mkEntry [] (KFm.eq tyW2 (false_run z) nilTm) p

-- 28: false_run_succ
private def idxFalseRunSucc : Nat := 28
private def eFalseRunSucc : KThmEntry :=
  let k := KTm.var 0
  let sk := ktmSucc k
  let bBig := mkTrip sk
  let bSmall := mkTrip k
  let pUnf := (KProof.lemma idxFalseIterSucc [k, bBig]).impE (subRefl tyN1 bBig.norm)
  let pTripNorm := KProof.lemma idxFalseSuccTripNorm [k]
  let pKTripLe := rwSubR tyN1 tyN1 bSmall.norm (succN 6 bSmall.norm)
    (mkEqSym tyN1 bBig.norm pTripNorm)
    (leStepN bSmall.norm bSmall.norm 6 (subRefl tyN1 bSmall.norm))
  let pBnd := (KProof.lemma idxFalseIterBoundEq [k, bBig, bSmall]).impE (pKTripLe.andI (subRefl tyN1 bSmall.norm))
  let p := eqChain tyW2 [
    (false_run sk, pUnf),
    (ktmCons tyTwo ktmFF (KTm.iter fN1 tyW2 k falseStep bBig),
      congConsTwo ktmFF (KTm.iter fN1 tyW2 k falseStep bBig) pBnd)
  ]
  mkEntry [tyN1] (KFm.eq tyW2 (false_run sk) (ktmCons tyTwo ktmFF (false_run k))) p

-- ============================================================================
-- Target Composition Theorem: d3_comp
-- ============================================================================

-- 29: d3_comp
private def eD3Comp : KThmEntry :=
  let n := KTm.var 0
  let phi := KFm.eq tyW2 (dup_bits (neg_bits (false_run n))) (neg_bits (false_run (n.add n)))
  let z := ktmZeroN1
  let nilTm := ktmNil tyTwo
  let pBaseL := eqChain tyW2 [
    (dup_bits (neg_bits (false_run z)),
      mkCong tyW2 (dup_bits (neg_bits (KTm.var 0))) (false_run z) (KProof.lemma idxFalseRunZero [])),
    (dup_bits (neg_bits nilTm),
      mkCong tyW2 (dup_bits (KTm.var 0)) (neg_bits nilTm) (KProof.lemma idxNegBitsNil [])),
    (dup_bits nilTm, KProof.lemma idxDupBitsNil [])
  ]
  let pBaseR := eqChain tyW2 [
    (neg_bits (false_run (z.add z)),
      mkCong tyW2 (neg_bits (false_run (KTm.var 0))) (z.add z) (KProof.ax (KAxiom.n1AddZero z))),
    (neg_bits (false_run z),
      mkCong tyW2 (neg_bits (KTm.var 0)) (false_run z) (KProof.lemma idxFalseRunZero [])),
    (neg_bits nilTm, KProof.lemma idxNegBitsNil [])
  ]
  let pBase := mkEqTrans tyW2 (dup_bits (neg_bits (false_run z))) pBaseL
    (mkEqSym tyW2 (neg_bits (false_run (z.add z))) pBaseR)
  let k := KTm.var 0
  let sk := ktmSucc k
  let notFF := KTm.case ktmFF ktmTT ktmFF
  let pNotFF := KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF)
  let pStepL := eqChain tyW2 [
    (dup_bits (neg_bits (false_run sk)),
      mkCong tyW2 (dup_bits (neg_bits (KTm.var 0))) (false_run sk) (KProof.lemma idxFalseRunSucc [k])),
    (dup_bits (neg_bits (ktmCons tyTwo ktmFF (false_run k))),
      mkCong tyW2 (dup_bits (KTm.var 0)) (neg_bits (ktmCons tyTwo ktmFF (false_run k)))
        (KProof.lemma idxNegBitsCons [ktmFF, false_run k])),
    (dup_bits (ktmCons tyTwo notFF (neg_bits (false_run k))),
      mkCong tyW2 (dup_bits (ktmCons tyTwo (KTm.var 0) (neg_bits (false_run (ktmShift k))))) notFF pNotFF),
    (dup_bits (ktmCons tyTwo ktmTT (neg_bits (false_run k))),
      KProof.lemma idxDupBitsCons [ktmTT, neg_bits (false_run k)]),
    (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmTT (dup_bits (neg_bits (false_run k)))),
      congConsTwo ktmTT (ktmCons tyTwo ktmTT (dup_bits (neg_bits (false_run k))))
        (congConsTwo ktmTT (dup_bits (neg_bits (false_run k))) (KProof.hyp 0)))
  ]
  let pAddSS := eqChain tyN1 [
    (sk.add sk, KProof.ax (KAxiom.n1AddSucc sk k)),
    (ktmSucc (sk.add k), mkCong tyN1 (ktmSucc (KTm.var 0)) (sk.add k) (KProof.lemma idxAddSuccL [k, k]))
  ]
  let pStepR := eqChain tyW2 [
    (neg_bits (false_run (sk.add sk)),
      mkCong tyW2 (neg_bits (false_run (KTm.var 0))) (sk.add sk) pAddSS),
    (neg_bits (false_run (succN 2 (k.add k))),
      mkCong tyW2 (neg_bits (KTm.var 0)) (false_run (succN 2 (k.add k)))
        (KProof.lemma idxFalseRunSucc [ktmSucc (k.add k)])),
    (neg_bits (ktmCons tyTwo ktmFF (false_run (ktmSucc (k.add k)))),
      mkCong tyW2 (neg_bits (ktmCons tyTwo ktmFF (KTm.var 0))) (false_run (ktmSucc (k.add k)))
        (KProof.lemma idxFalseRunSucc [k.add k])),
    (neg_bits (ktmCons tyTwo ktmFF (ktmCons tyTwo ktmFF (false_run (k.add k)))),
      KProof.lemma idxNegBitsCons [ktmFF, ktmCons tyTwo ktmFF (false_run (k.add k))]),
    (ktmCons tyTwo notFF (neg_bits (ktmCons tyTwo ktmFF (false_run (k.add k)))),
      mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (neg_bits (ktmCons tyTwo ktmFF (false_run ((ktmShift k).add (ktmShift k))))))
        notFF pNotFF),
    (ktmCons tyTwo ktmTT (neg_bits (ktmCons tyTwo ktmFF (false_run (k.add k)))),
      congConsTwo ktmTT (neg_bits (ktmCons tyTwo ktmFF (false_run (k.add k))))
        (KProof.lemma idxNegBitsCons [ktmFF, false_run (k.add k)])),
    (ktmCons tyTwo ktmTT (ktmCons tyTwo notFF (neg_bits (false_run (k.add k)))),
      congConsTwo ktmTT (ktmCons tyTwo notFF (neg_bits (false_run (k.add k))))
        (mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (neg_bits (false_run ((ktmShift k).add (ktmShift k))))) notFF pNotFF))
  ]
  let pStep := mkEqTrans tyW2 (dup_bits (neg_bits (false_run sk))) pStepL
    (mkEqSym tyW2 (neg_bits (false_run (sk.add sk))) pStepR)
  mkEntry [tyN1] phi (myN1Ind n phi pBase pStep)

private def d3Module : List KThmEntry := [
  eAddZeroL,          -- 0
  eAddSuccL,          -- 1
  eLeSucc,            -- 2
  eLeStep,            -- 3
  eSuccLeMono,        -- 4
  eTwoNorm,           -- 5
  eConsTwoNorm,       -- 6
  eNilTwoNorm,        -- 7
  eZeroN1Norm,        -- 8
  eSuccN1Norm,        -- 9
  eNegIterUnfold,     -- 10
  eNegIterCons,       -- 11
  eNegIterBoundEq,    -- 12
  eNegBitsNil,        -- 13
  eNegBitsCons,       -- 14
  eDupNilPairNorm,    -- 15
  eDupConsPairNorm,   -- 16
  eDupIterUnfold,     -- 17
  eDupIterCons,       -- 18
  eDupIterBoundEq,    -- 19
  eDupBitsNil,        -- 20
  eDupBitsCons,       -- 21
  eFalseZeroTripNorm, -- 22
  eFalseSuccTripNorm, -- 23
  eFalseIterUnfold,   -- 24
  eFalseIterSucc,     -- 25
  eFalseIterBoundEq,  -- 26
  eFalseRunZero,      -- 27
  eFalseRunSucc,      -- 28
  eD3Comp             -- 29
]

private theorem d3Module_ok : checkModule d3Module = true := rfl

private theorem d3Module_valid : ModuleValid d3Module :=
  checkModule_sound d3Module d3Module_ok

-- ============================================================================
-- Required Root-Namespace Exports
-- ============================================================================

theorem neg_bits_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right

theorem neg_bits_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1)))
        (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1)))) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right

theorem dup_bits_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right

theorem dup_bits_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2 (dup_bits (ktmCons tyTwo (.var 0) (.var 1)))
        (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (dup_bits (.var 1))))) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right

theorem false_run_zero :
    NDPrv Footprint.muIPV [] [] (.eq tyW2 (false_run ktmZeroN1) (ktmNil tyTwo)) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right

theorem false_run_succ :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyW2 (false_run (ktmSucc (.var 0))) (ktmCons tyTwo ktmFF (false_run (.var 0)))) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right

theorem d3_comp :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyW2 (dup_bits (neg_bits (false_run (.var 0))))
        (neg_bits (false_run (.add (.var 0) (.var 0))))) :=
  d3Module_valid.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left.right.right
