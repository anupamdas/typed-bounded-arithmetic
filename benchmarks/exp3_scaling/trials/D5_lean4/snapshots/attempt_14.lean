import MuPVLean
open MuPVLean

/-! ## Object-level KTm macros for Stages 1..5 -/

private def negStep : KTm :=
  KTm.case (KTm.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.case (KTm.fst (KTm.var 0)) ktmTT ktmFF) (KTm.snd (KTm.var 0)))

def neg_bits (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w negStep w.norm

private def dupStep : KTm :=
  KTm.case (KTm.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.fst (KTm.var 0)) (ktmCons tyTwo (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0))))

def dup_bits (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w dupStep w.norm

private def falseStep : KTm :=
  KTm.case (KTm.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo ktmFF (KTm.var 0))

def false_run (n : KTm) : KTm :=
  KTm.iter fN1 tyW2 n falseStep n.norm.norm

private def keepStep : KTm :=
  KTm.case (KTm.var 0)
    (ktmNil tyTwo)
    (KTm.case (KTm.fst (KTm.var 0))
      (KTm.snd (KTm.var 1))
      (ktmCons tyTwo ktmTT (KTm.snd (KTm.var 1))))

def keep_tt (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w keepStep w.norm

private def costStep : KTm :=
  KTm.case (KTm.var 0)
    ktmZeroN1
    (KTm.case (KTm.fst (KTm.var 0))
      (ktmSucc (KTm.snd (KTm.var 1)))
      (ktmSucc (ktmSucc (KTm.snd (KTm.var 1)))))

def step_cost (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyN1 w costStep w.norm

/-! ## Basic KProof combinators -/

private def succN : Nat → KTm → KTm
  | 0, t => t
  | n + 1, t => ktmSucc (succN n t)

private def subRefl (sig : Ty) (t : KTm) : KProof :=
  (mkSubReflOfTy sig t).getD KProof.topI

private def mkS5Trans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  (KProof.ax (KAxiom.s5Trans a b c)).impE (KProof.andI p1 p2)

private def mkS5NormMono (a b : KTm) (p : KProof) : KProof :=
  (KProof.ax (KAxiom.s5NormMono a b)).impE p

private def mkSubCongL (sig tau : Ty) (_a1 b : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (KTm.var 0) (ktmShift b)) pEq pSub

private def mkSubCongR (sig tau : Ty) (a : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (ktmShift a) (KTm.var 0)) pEq pSub

private def idLeZeroEq : Nat := 0
private def idLeSucc : Nat := 1
private def idSuccLeMono : Nat := 2
private def idConsSub : Nat := 3
private def idNormTwo : Nat := 4
private def idNormNil : Nat := 5
private def idNormCons : Nat := 6
private def idNormZero : Nat := 7
private def idNormSucc : Nat := 8
private def idAddZeroR : Nat := 9
private def idAddSuccR : Nat := 10
private def idNegNil : Nat := 11
private def idNegCons : Nat := 12
private def idDupNil : Nat := 13
private def idDupCons : Nat := 14
private def idFalseZero : Nat := 15
private def idFalseSucc : Nat := 16
private def idKeepNil : Nat := 17
private def idKeepCons : Nat := 18
private def idCostNil : Nat := 19
private def idCostCons : Nat := 20

private def mkLeSuccK : Nat → KTm → KProof
  | 0, t => subRefl tyN1 t
  | n + 1, t =>
    mkS5Trans t (ktmSucc t) (succN (n + 1) t)
      (KProof.lemma idLeSucc [t])
      (mkLeSuccK n (ktmSucc t))

private def mkSuccLeMonoK : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, p => p
  | n + 1, a, b, p =>
    (KProof.lemma idSuccLeMono [succN n a, succN n b]).impE (mkSuccLeMonoK n a b p)

private def mkNormSuccK : Nat → KTm → KProof
  | 0, t => KProof.eqI t.norm
  | n + 1, t =>
    let pPrev := mkNormSuccK n t
    let pStep := KProof.lemma idNormSucc [succN n t]
    let pCong := mkCong tyN1 (succN 2 (KTm.var 0)) (succN n t).norm pPrev
    mkEqTrans tyN1 (succN (n + 1) t).norm pStep pCong

private def mkTwoCasesScrut (sig : Ty) (scrut aL aR bL bR : KTm) (pFF pTT : KProof) : KProof :=
  let up1 (t : KTm) := ktmRen (upRen Nat.succ) t
  let motive := KFm.eq sig (KTm.case (KTm.var 0) (up1 aL) (up1 aR)) (KTm.case (KTm.var 0) (up1 bL) (up1 bR))
  mkTwoCases scrut motive pFF pTT

private def mkTwoCasesSubCase (scrut aL aR rhs : KTm) (pFF pTT : KProof) : KProof :=
  let up1 (t : KTm) := ktmRen (upRen Nat.succ) t
  let motive := KFm.sub tyN1 tyN1 (KTm.norm (KTm.case (KTm.var 0) (up1 aL) (up1 aR))) (ktmShift rhs)
  mkTwoCases scrut motive pFF pTT

/-! ## Helper Entries 0..10 -/

private def entryLeZeroEq : KThmEntry :=
  let x := KTm.var 0
  let inlU := KTm.inl Ty.one tyN1 KTm.unit
  let z := ktmZeroN1
  let goalEq := KFm.eq tyN1 x z
  let hDisj := (KProof.ax (KAxiom.s4 fN1 x inlU)).andE1.impE (KProof.hyp 0)
  let hDisj2 := (KProof.ax (KAxiom.s3L tyN1 x KTm.unit)).andE1.impE (KProof.hyp 0)
  let pS1Bot := KProof.botE goalEq ((KProof.ax (KAxiom.s1 x)).andE1.impE (KProof.hyp 0))
  let pRight := KProof.orE hDisj2 (KProof.botE goalEq (KProof.hyp 0)) pS1Bot
  { ctx := [tyN1]
    goal := (KFm.sub tyN1 tyN1 x z).imp goalEq
    budget := some Footprint.muIPV
    proof := KProof.impI (KFm.sub tyN1 tyN1 x z) (KProof.orE hDisj (KProof.hyp 0) pRight) }

private def entryLeSucc : KThmEntry :=
  let x := KTm.var 0
  let p0 := subRefl tyN1 x
  let p1 := (KProof.ax (KAxiom.s3R Ty.one x x)).andE2.impE (KProof.orI2 KFm.bot p0)
  let p2 := (KProof.ax (KAxiom.s4 fN1 x (KTm.inr Ty.one tyN1 x))).andE2.impE
    (KProof.orI2 (KFm.eq tyN1 x (ktmSucc x)) p1)
  { ctx := [tyN1]
    goal := KFm.sub tyN1 tyN1 x (ktmSucc x)
    budget := some Footprint.muIPV
    proof := p2 }

private def entrySuccLeMono : KThmEntry :=
  let x := KTm.var 1
  let yk := KTm.var 0
  let phi := (KFm.sub tyN1 tyN1 x yk).imp (KFm.sub tyN1 tyN1 (ktmSucc x) (ktmSucc yk))
  let v0 := KTm.var 0
  let hEqZero := (KProof.lemma idLeZeroEq [v0]).impE (KProof.hyp 0)
  let hEqS := mkCong tyN1 (ktmSucc (KTm.var 0)) v0 hEqZero
  let pBase := KProof.impI (KFm.sub tyN1 tyN1 v0 ktmZeroN1)
    (mkSubCongL tyN1 tyN1 (ktmSucc ktmZeroN1) (ktmSucc ktmZeroN1)
      (mkEqSym tyN1 (ktmSucc v0) hEqS)
      (subRefl tyN1 (ktmSucc ktmZeroN1)))
  let stepGoal := KFm.sub tyN1 tyN1 (ktmSucc x) (ktmSucc (ktmSucc yk))
  let hDisj := (KProof.ax (KAxiom.s4 fN1 x (KTm.inr Ty.one tyN1 yk))).andE1.impE (KProof.hyp 0)
  let pCaseEq :=
    let hEqS := mkCong tyN1 (ktmSucc (KTm.var 0)) x (KProof.hyp 0)
    mkSubCongL tyN1 tyN1 (ktmSucc (ktmSucc yk)) (ktmSucc (ktmSucc yk))
      (mkEqSym tyN1 (ktmSucc x) hEqS)
      (subRefl tyN1 (ktmSucc (ktmSucc yk)))
  let hDisj2 := (KProof.ax (KAxiom.s3R Ty.one x yk)).andE1.impE (KProof.hyp 0)
  let pCaseLe :=
    let pIH := (KProof.hyp 3).impE (KProof.hyp 0)
    let pSucc := KProof.lemma idLeSucc [ktmSucc yk]
    mkS5Trans (ktmSucc x) (ktmSucc yk) (ktmSucc (ktmSucc yk)) pIH pSucc
  let pCaseRight := KProof.orE hDisj2 (KProof.botE stepGoal (KProof.hyp 0)) pCaseLe
  let pStep := KProof.impI (KFm.sub tyN1 tyN1 x (ktmSucc yk)) (KProof.orE hDisj pCaseEq pCaseRight)
  { ctx := [tyN1, tyN1]
    goal := (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1)))
    budget := some Footprint.muIPV
    proof := (mkN1Ind (KTm.var 1) phi pBase pStep).getD KProof.topI }

private def entryConsSub : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let p0 := subRefl tyW2 t
  let p1 := (KProof.ax (KAxiom.s2 t h t)).andE2.impE (KProof.orI2 (KFm.bot.or (KFm.sub tyW2 tyTwo t h)) p0)
  let p2 := (KProof.ax (KAxiom.s3R Ty.one t (h.pair t))).andE2.impE (KProof.orI2 KFm.bot p1)
  let p3 := (KProof.ax (KAxiom.s4 (fList tyTwo) t (KTm.inr Ty.one (tyTwo.prod tyW2) (h.pair t)))).andE2.impE
    (KProof.orI2 (KFm.eq tyW2 t (ktmCons tyTwo h t)) p2)
  { ctx := [tyTwo, tyW2]
    goal := KFm.sub tyW2 tyW2 t (ktmCons tyTwo h t)
    budget := some Footprint.muIPV
    proof := p3 }

private def entryNormTwo : KThmEntry :=
  let motive := KFm.eq tyN1 (KTm.norm (KTm.var 0)) (succN 2 ktmZeroN1)
  let pFF :=
    mkEqTrans tyN1 ktmFF.norm
      (KProof.ax (KAxiom.n2Inl Ty.one KTm.unit))
      (mkCong tyN1 (ktmSucc (KTm.var 0)) KTm.unit.norm (KProof.ax KAxiom.n2Unit))
  let pTT :=
    mkEqTrans tyN1 ktmTT.norm
      (KProof.ax (KAxiom.n2Inr Ty.one KTm.unit))
      (mkCong tyN1 (ktmSucc (KTm.var 0)) KTm.unit.norm (KProof.ax KAxiom.n2Unit))
  { ctx := [tyTwo]
    goal := motive
    budget := some Footprint.muIPV
    proof := mkTwoCases (KTm.var 0) motive pFF pTT }

private def entryNormNil : KThmEntry :=
  let inlU := KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit
  let p1 := KProof.ax (KAxiom.n2In (fList tyTwo) inlU)
  let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) inlU.norm (KProof.ax (KAxiom.n2Inl (tyTwo.prod tyW2) KTm.unit))
  let p3 := mkCong tyN1 (succN 2 (KTm.var 0)) KTm.unit.norm (KProof.ax KAxiom.n2Unit)
  { ctx := []
    goal := KFm.eq tyN1 (ktmNil tyTwo).norm (succN 3 ktmZeroN1)
    budget := some Footprint.muIPV
    proof := mkEqTrans tyN1 (ktmNil tyTwo).norm (mkEqTrans tyN1 (ktmNil tyTwo).norm p1 p2) p3 }

private def entryNormCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let pr := h.pair t
  let inrP := KTm.inr Ty.one (tyTwo.prod tyW2) pr
  let lhs := (ktmCons tyTwo h t).norm
  let p1 := KProof.ax (KAxiom.n2In (fList tyTwo) inrP)
  let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) inrP.norm (KProof.ax (KAxiom.n2Inr Ty.one pr))
  let p3 := mkCong tyN1 (succN 2 (KTm.var 0)) pr.norm (KProof.ax (KAxiom.n2Pair h t))
  let p4 := mkCong tyN1 (succN 3 ((KTm.var 0).add (ktmShift t).norm)) h.norm (KProof.lemma idNormTwo [h])
  let p5 := mkCong tyN1 (succN 3 (KTm.var 0)) ((succN 2 ktmZeroN1).add t.norm)
    (KProof.ax (KAxiom.n1AddSucc (succN 1 ktmZeroN1) t.norm))
  let p6 := mkCong tyN1 (succN 4 (KTm.var 0)) ((succN 1 ktmZeroN1).add t.norm)
    (KProof.ax (KAxiom.n1AddSucc ktmZeroN1 t.norm))
  let p7 := mkCong tyN1 (succN 5 (KTm.var 0)) (ktmZeroN1.add t.norm) (KProof.ax (KAxiom.n1AddZero t.norm))
  { ctx := [tyTwo, tyW2]
    goal := KFm.eq tyN1 lhs (succN 5 t.norm)
    budget := some Footprint.muIPV
    proof := [p2, p3, p4, p5, p6, p7].foldl (mkEqTrans tyN1 lhs) p1 }

private def entryNormZero : KThmEntry :=
  let inlU := KTm.inl Ty.one tyN1 KTm.unit
  let p1 := KProof.ax (KAxiom.n2In fN1 inlU)
  let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) inlU.norm (KProof.ax (KAxiom.n2Inl tyN1 KTm.unit))
  let p3 := mkCong tyN1 (succN 2 (KTm.var 0)) KTm.unit.norm (KProof.ax KAxiom.n2Unit)
  { ctx := []
    goal := KFm.eq tyN1 ktmZeroN1.norm (succN 3 ktmZeroN1)
    budget := some Footprint.muIPV
    proof := mkEqTrans tyN1 ktmZeroN1.norm (mkEqTrans tyN1 ktmZeroN1.norm p1 p2) p3 }

private def entryNormSucc : KThmEntry :=
  let k := KTm.var 0
  let inrK := KTm.inr Ty.one tyN1 k
  let p1 := KProof.ax (KAxiom.n2In fN1 inrK)
  let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) inrK.norm (KProof.ax (KAxiom.n2Inr Ty.one k))
  { ctx := [tyN1]
    goal := KFm.eq tyN1 (ktmSucc k).norm (succN 2 k.norm)
    budget := some Footprint.muIPV
    proof := mkEqTrans tyN1 (ktmSucc k).norm p1 p2 }

private def entryAddZeroR : KThmEntry :=
  let phi := KFm.eq tyN1 ((KTm.var 0).add ktmZeroN1) (KTm.var 0)
  let pBase := KProof.ax (KAxiom.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let p1 := KProof.ax (KAxiom.n1AddSucc k ktmZeroN1)
  let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (k.add ktmZeroN1) (KProof.hyp 0)
  let pStep := mkEqTrans tyN1 ((ktmSucc k).add ktmZeroN1) p1 p2
  { ctx := [tyN1]
    goal := phi
    budget := some Footprint.muIPV
    proof := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI }

private def entryAddSuccR : KThmEntry :=
  let bPhi := KTm.var 2
  let b := KTm.var 1
  let phi := KFm.eq tyN1 ((KTm.var 0).add (ktmSucc bPhi)) (ktmSucc ((KTm.var 0).add bPhi))
  let pBase :=
    let p1 := KProof.ax (KAxiom.n1AddZero (ktmSucc b))
    let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmZeroN1.add b) (KProof.ax (KAxiom.n1AddZero b))
    mkEqTrans tyN1 (ktmZeroN1.add (ktmSucc b)) p1 (mkEqSym tyN1 (ktmSucc (ktmZeroN1.add b)) p2)
  let k := KTm.var 0
  let pStep :=
    let p1 := KProof.ax (KAxiom.n1AddSucc k (ktmSucc bPhi))
    let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (k.add (ktmSucc bPhi)) (KProof.hyp 0)
    let p3 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((ktmSucc k).add bPhi) (KProof.ax (KAxiom.n1AddSucc k bPhi))
    mkEqTrans tyN1 ((ktmSucc k).add (ktmSucc bPhi))
      (mkEqTrans tyN1 ((ktmSucc k).add (ktmSucc bPhi)) p1 p2)
      (mkEqSym tyN1 (ktmSucc ((ktmSucc k).add bPhi)) p3)
  { ctx := [tyN1, tyN1]
    goal := KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 1))) (ktmSucc ((KTm.var 0).add (KTm.var 1)))
    budget := some Footprint.muIPV
    proof := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI }

/-! ## Generic `map` reduction helpers -/

private def mkMapTwoId (h iterBranch : KTm) : KProof :=
  let motive := KFm.eq tyTwo (KTm.map tyTwo [tyW2] (KTm.var 0) [ktmRen (upRen Nat.succ) iterBranch]) (KTm.var 0)
  let pFF :=
    mkEqTrans tyTwo (KTm.map tyTwo [tyW2] ktmFF [iterBranch])
      (KProof.ax (KAxiom.d5SumL Ty.one Ty.one [tyW2] [iterBranch] KTm.unit))
      (mkCong tyTwo (KTm.inl Ty.one Ty.one (KTm.var 0)) (KTm.map Ty.one [tyW2] KTm.unit [iterBranch])
        (KProof.ax (KAxiom.d5One [tyW2] [iterBranch])))
  let pTT :=
    mkEqTrans tyTwo (KTm.map tyTwo [tyW2] ktmTT [iterBranch])
      (KProof.ax (KAxiom.d5SumR Ty.one Ty.one [tyW2] [iterBranch] KTm.unit))
      (mkCong tyTwo (KTm.inr Ty.one Ty.one (KTm.var 0)) (KTm.map Ty.one [tyW2] KTm.unit [iterBranch])
        (KProof.ax (KAxiom.d5One [tyW2] [iterBranch])))
  mkTwoCases h motive pFF pTT

private def mkMapListNil (sig : Ty) (iterBranch : KTm) : KProof :=
  let v := KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit
  let p1 := KProof.ax (KAxiom.d5SumL Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [iterBranch] KTm.unit)
  let p2 := mkCong (Ty.one.sum (tyTwo.prod sig)) (KTm.inl Ty.one (tyTwo.prod sig) (KTm.var 0))
    (KTm.map Ty.one [tyW2] KTm.unit [iterBranch]) (KProof.ax (KAxiom.d5One [tyW2] [iterBranch]))
  mkEqTrans (Ty.one.sum (tyTwo.prod sig)) (KTm.map (fList tyTwo) [tyW2] v [iterBranch]) p1 p2

private def mkMapListCons (sig : Ty) (h t iterBranch : KTm) : KProof :=
  let pr := h.pair t
  let v := KTm.inr Ty.one (tyTwo.prod tyW2) pr
  let p1 := KProof.ax (KAxiom.d5SumR Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [iterBranch] pr)
  let p2 := mkCong (Ty.one.sum (tyTwo.prod sig)) (KTm.inr Ty.one (tyTwo.prod sig) (KTm.var 0))
    (KTm.map (tyTwo.prod (Ty.var 0)) [tyW2] pr [iterBranch])
    (KProof.ax (KAxiom.d5Prod tyTwo (Ty.var 0) [tyW2] [iterBranch] h t))
  let p3 := mkCong (Ty.one.sum (tyTwo.prod sig))
    (KTm.inr Ty.one (tyTwo.prod sig) ((KTm.var 0).pair (KTm.map (Ty.var 0) [tyW2] (ktmShift t) [ktmRen (upRen Nat.succ) iterBranch])))
    (KTm.map tyTwo [tyW2] h [iterBranch]) (mkMapTwoId h iterBranch)
  let p4 := mkCong (Ty.one.sum (tyTwo.prod sig))
    (KTm.inr Ty.one (tyTwo.prod sig) ((ktmShift h).pair (KTm.var 0)))
    (KTm.map (Ty.var 0) [tyW2] t [iterBranch]) (KProof.ax (KAxiom.d5Var [tyW2] [iterBranch] 0 t))
  [p2, p3, p4].foldl (mkEqTrans (Ty.one.sum (tyTwo.prod sig)) (KTm.map (fList tyTwo) [tyW2] v [iterBranch])) p1

private def mkCandListNil (sig : Ty) (step b : KTm) : KProof :=
  let v := KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit
  let iterBr := KTm.iter (fList tyTwo) sig (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let mapped := KTm.map (fList tyTwo) [tyW2] v [iterBr]
  let cand := ktmSubst0 mapped step
  let p1 := mkCong sig (ktmSubst0 (KTm.var 0) step) mapped (mkMapListNil sig iterBr)
  let p2 := match step with
    | KTm.case (KTm.var 0) u vStep => KProof.ax (KAxiom.d3BetaL (tyTwo.prod sig) KTm.unit u vStep)
    | _ => KProof.topI
  mkEqTrans sig cand p1 p2

/-! ## Generic List Stage Unfolding Builder -/

private structure ListStageSpec where
  sig : Ty
  step : KTm
  nilVal : KTm
  nilNormEq : KProof
  mkStepEq : KTm → KTm → KTm → KProof → KTm × KProof
  mkStepNormBound : KTm → KTm → KTm → KProof → KProof

private def mkCandListCons (spec : ListStageSpec) (h t b r : KTm) (pRecEq : KProof) : KTm × KProof :=
  let v := KTm.inr Ty.one (tyTwo.prod tyW2) (h.pair t)
  let iterBr := KTm.iter (fList tyTwo) spec.sig (KTm.var 0) (ktmRen (upRen Nat.succ) spec.step) (ktmShift b)
  let mapped := KTm.map (fList tyTwo) [tyW2] v [iterBr]
  let cand := ktmSubst0 mapped spec.step
  let p1 := mkCong spec.sig (ktmSubst0 (KTm.var 0) spec.step) mapped (mkMapListCons spec.sig h t iterBr)
  let recTm := KTm.iter (fList tyTwo) spec.sig t spec.step b
  let p2 := match spec.step with
    | KTm.case (KTm.var 0) u vStep =>
      KProof.ax (KAxiom.d3BetaR Ty.one (h.pair recTm) u vStep)
    | _ => KProof.topI
  let (rhs, pStep) := spec.mkStepEq h recTm r pRecEq
  (rhs, mkEqTrans spec.sig cand (mkEqTrans spec.sig cand p1 p2) pStep)

private def mkListNilEntry (spec : ListStageSpec) : KThmEntry :=
  let nilW := ktmNil tyTwo
  let b := nilW.norm
  let v := KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit
  let iterBr := KTm.iter (fList tyTwo) spec.sig (KTm.var 0) (ktmRen (upRen Nat.succ) spec.step) (ktmShift b)
  let cand := ktmSubst0 (KTm.map (fList tyTwo) [tyW2] v [iterBr]) spec.step
  let pCandEq := mkCandListNil spec.sig spec.step b
  let pCandNormEq := mkEqTrans tyN1 cand.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq) spec.nilNormEq
  let pBNormEq := mkEqTrans tyN1 b.norm
    (mkCong tyN1 (KTm.norm (KTm.var 0)) b (KProof.lemma idNormNil []))
    (mkEqTrans tyN1 (succN 3 ktmZeroN1).norm
      (mkNormSuccK 3 ktmZeroN1)
      (mkCong tyN1 (succN 6 (KTm.var 0)) ktmZeroN1.norm (KProof.lemma idNormZero [])))
  let pGuard := mkSubCongL tyN1 tyN1 (succN 3 ktmZeroN1) b.norm
    (mkEqSym tyN1 cand.norm pCandNormEq)
    (mkSubCongR tyN1 tyN1 (succN 3 ktmZeroN1) (mkEqSym tyN1 b.norm pBNormEq) (mkLeSuccK 6 (succN 3 ktmZeroN1)))
  let pI1 := (KProof.ax (KAxiom.i1 (fList tyTwo) spec.sig v spec.step b)).impE pGuard
  { ctx := []
    goal := KFm.eq spec.sig (KTm.iter (fList tyTwo) spec.sig nilW spec.step b) spec.nilVal
    budget := some Footprint.muIPV
    proof := mkEqTrans spec.sig (KTm.iter (fList tyTwo) spec.sig nilW spec.step b) pI1 pCandEq }

private def mkListConsEntry (spec : ListStageSpec) (finalGoal : KFm) : KThmEntry :=
  let it (x bound : KTm) : KTm := KTm.iter (fList tyTwo) spec.sig x spec.step bound
  let hOut := KTm.var 0
  let tOut := KTm.var 1
  let wOut := ktmCons tyTwo hOut tOut
  let uPhi := KTm.var 0
  let wPhi := ktmCons tyTwo (KTm.var 1) (KTm.var 2)
  let bBigPhi := wPhi.norm
  let uInB := KTm.var 1
  let bInB := KTm.var 0
  let phi :=
    (KFm.sub tyW2 tyW2 uPhi wPhi).imp
      (kfmBForallSub tyN1 tyN1 bBigPhi
        ((KFm.sub tyN1 tyN1 uInB.norm bInB).imp
          ((KFm.eq spec.sig (it uInB bInB) (it uInB uInB.norm)).and
            (KFm.sub tyN1 tyN1 (it uInB uInB.norm).norm uInB.norm.norm))))
  let mkNilCase (bTm : KTm) (pNormLeB : KProof) : KProof :=
    let nilW := ktmNil tyTwo
    let vNil := KTm.inl Ty.one (tyTwo.prod tyW2) KTm.unit
    let iterBr := KTm.iter (fList tyTwo) spec.sig (KTm.var 0) (ktmRen (upRen Nat.succ) spec.step) (ktmShift bTm)
    let cand := ktmSubst0 (KTm.map (fList tyTwo) [tyW2] vNil [iterBr]) spec.step
    let pCandEq := mkCandListNil spec.sig spec.step bTm
    let pCandNormEq := mkEqTrans tyN1 cand.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq) spec.nilNormEq
    let pNorm3LeB := mkSubCongL tyN1 tyN1 nilW.norm bTm (KProof.lemma idNormNil []) pNormLeB
    let pNorm3NormLeBNorm := mkS5NormMono (succN 3 ktmZeroN1) bTm pNorm3LeB
    let p3NormEq9 := mkEqTrans tyN1 (succN 3 ktmZeroN1).norm (mkNormSuccK 3 ktmZeroN1)
      (mkCong tyN1 (succN 6 (KTm.var 0)) ktmZeroN1.norm (KProof.lemma idNormZero []))
    let p9LeBNorm := mkSubCongL tyN1 tyN1 (succN 3 ktmZeroN1).norm bTm.norm p3NormEq9 pNorm3NormLeBNorm
    let p3LeBNorm := mkS5Trans (succN 3 ktmZeroN1) (succN 9 ktmZeroN1) bTm.norm (mkLeSuccK 6 (succN 3 ktmZeroN1)) p9LeBNorm
    let pGuard := mkSubCongL tyN1 tyN1 (succN 3 ktmZeroN1) bTm.norm (mkEqSym tyN1 cand.norm pCandNormEq) p3LeBNorm
    let pI1 := (KProof.ax (KAxiom.i1 (fList tyTwo) spec.sig vNil spec.step bTm)).impE pGuard
    mkEqTrans spec.sig (it nilW bTm) pI1 pCandEq
  let nilW := ktmNil tyTwo
  let pNil :=
    let bTm := KTm.var 0
    let pEqB := mkNilCase bTm (KProof.hyp 0)
    let pEqNilN := mkNilCase nilW.norm (subRefl tyN1 nilW.norm)
    let pEq := mkEqTrans spec.sig (it nilW bTm) pEqB (mkEqSym spec.sig (it nilW nilW.norm) pEqNilN)
    let pNilNorm2 := mkEqTrans tyN1 nilW.norm.norm
      (mkCong tyN1 (KTm.norm (KTm.var 0)) nilW.norm (KProof.lemma idNormNil []))
      (mkEqTrans tyN1 (succN 3 ktmZeroN1).norm (mkNormSuccK 3 ktmZeroN1)
        (mkCong tyN1 (succN 6 (KTm.var 0)) ktmZeroN1.norm (KProof.lemma idNormZero [])))
    let pValNorm := mkEqTrans tyN1 (it nilW nilW.norm).norm
      (mkCong tyN1 (KTm.norm (KTm.var 0)) (it nilW nilW.norm) pEqNilN) spec.nilNormEq
    let pSub := mkSubCongL tyN1 tyN1 (succN 3 ktmZeroN1) nilW.norm.norm
      (mkEqSym tyN1 (it nilW nilW.norm).norm pValNorm)
      (mkSubCongR tyN1 tyN1 (succN 3 ktmZeroN1) (mkEqSym tyN1 nilW.norm.norm pNilNorm2) (mkLeSuccK 6 (succN 3 ktmZeroN1)))
    KProof.impI (KFm.sub tyW2 tyW2 nilW wOut)
      (KProof.forallI tyN1
        (KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift wOut.norm))
          (KProof.impI (KFm.sub tyN1 tyN1 nilW.norm (KTm.var 0))
            (KProof.andI pEq pSub))))
  let pCons :=
    let bTm := KTm.var 0
    let tS := KTm.var 1
    let hS := KTm.var 2
    let uS := ktmCons tyTwo hS tS
    let wS := ktmCons tyTwo (KTm.var 3) (KTm.var 4)
    let pTSubU := KProof.lemma idConsSub [hS, tS]
    let pTSubW := mkS5Trans tS uS wS pTSubU (KProof.hyp 2)
    let pUNormEq := KProof.lemma idNormCons [hS, tS]
    let pUNorm2Eq := mkEqTrans tyN1 uS.norm.norm
      (mkCong tyN1 (KTm.norm (KTm.var 0)) uS.norm pUNormEq) (mkNormSuccK 5 tS.norm)
    let pTNormLeU := mkSubCongR tyN1 tyN1 tS.norm (mkEqSym tyN1 uS.norm pUNormEq) (mkLeSuccK 5 tS.norm)
    let pTNormLeB := mkS5Trans tS.norm uS.norm bTm pTNormLeU (KProof.hyp 0)
    let pIHAtB := ((((KProof.hyp 3).impE pTSubW).forallE bTm).impE (KProof.hyp 1)).impE pTNormLeB
    let pUNormLeW := mkS5NormMono uS wS (KProof.hyp 2)
    let pIHAtU := ((((KProof.hyp 3).impE pTSubW).forallE uS.norm).impE pUNormLeW).impE pTNormLeU
    let pEqB := pIHAtB.andE1
    let pNormBound := pIHAtB.andE2
    let pEqU := pIHAtU.andE1
    let fnT := it tS tS.norm
    let vU := KTm.inr Ty.one (tyTwo.prod tyW2) (hS.pair tS)
    let (rhs, pCandB) := mkCandListCons spec hS tS bTm fnT pEqB
    let (_, pCandU) := mkCandListCons spec hS tS uS.norm fnT pEqU
    let pRhsNormLeS10 := spec.mkStepNormBound hS tS fnT pNormBound
    let pRhsNormLeUNorm2 := mkSubCongR tyN1 tyN1 rhs.norm (mkEqSym tyN1 uS.norm.norm pUNorm2Eq) pRhsNormLeS10
    let pRhsNormLeBNorm := mkS5Trans rhs.norm uS.norm.norm bTm.norm pRhsNormLeUNorm2 (mkS5NormMono uS.norm bTm (KProof.hyp 0))
    let iterBrB := KTm.iter (fList tyTwo) spec.sig (KTm.var 0) (ktmRen (upRen Nat.succ) spec.step) (ktmShift bTm)
    let candB := ktmSubst0 (KTm.map (fList tyTwo) [tyW2] vU [iterBrB]) spec.step
    let iterBrU := KTm.iter (fList tyTwo) spec.sig (KTm.var 0) (ktmRen (upRen Nat.succ) spec.step) (ktmShift uS.norm)
    let candU := ktmSubst0 (KTm.map (fList tyTwo) [tyW2] vU [iterBrU]) spec.step
    let pGuardB := mkSubCongL tyN1 tyN1 rhs.norm bTm.norm
      (mkEqSym tyN1 candB.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) candB pCandB)) pRhsNormLeBNorm
    let pGuardU := mkSubCongL tyN1 tyN1 rhs.norm uS.norm.norm
      (mkEqSym tyN1 candU.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) candU pCandU)) pRhsNormLeUNorm2
    let pIterB := mkEqTrans spec.sig (it uS bTm)
      ((KProof.ax (KAxiom.i1 (fList tyTwo) spec.sig vU spec.step bTm)).impE pGuardB) pCandB
    let pIterU := mkEqTrans spec.sig (it uS uS.norm)
      ((KProof.ax (KAxiom.i1 (fList tyTwo) spec.sig vU spec.step uS.norm)).impE pGuardU) pCandU
    let pFinalEq := mkEqTrans spec.sig (it uS bTm) pIterB (mkEqSym spec.sig (it uS uS.norm) pIterU)
    let pFinalNorm := mkSubCongL tyN1 tyN1 rhs.norm uS.norm.norm
      (mkEqSym tyN1 (it uS uS.norm).norm (mkCong tyN1 (KTm.norm (KTm.var 0)) (it uS uS.norm) pIterU))
      pRhsNormLeUNorm2
    let uPre := ktmCons tyTwo (KTm.var 1) (KTm.var 0)
    let wPre := ktmCons tyTwo (KTm.var 2) (KTm.var 3)
    KProof.impI (KFm.sub tyW2 tyW2 uPre wPre)
      (KProof.forallI tyN1
        (KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift wPre.norm))
          (KProof.impI (KFm.sub tyN1 tyN1 uS.norm (KTm.var 0))
            (KProof.andI pFinalEq pFinalNorm))))
  let pInd := (mkListInd tyTwo tOut phi pNil pCons).getD KProof.topI
  let pTSubW := KProof.lemma idConsSub [hOut, tOut]
  let pInst := (((pInd.impE pTSubW).forallE wOut.norm).impE (subRefl tyN1 wOut.norm)).impE (mkS5NormMono tOut wOut pTSubW)
  let pEqT := pInst.andE1
  let pNormT := pInst.andE2
  let fnTOut := it tOut tOut.norm
  let vW := KTm.inr Ty.one (tyTwo.prod tyW2) (hOut.pair tOut)
  let (rhsW, pCandW) := mkCandListCons spec hOut tOut wOut.norm fnTOut pEqT
  let pWNorm2Eq := mkEqTrans tyN1 wOut.norm.norm
    (mkCong tyN1 (KTm.norm (KTm.var 0)) wOut.norm (KProof.lemma idNormCons [hOut, tOut]))
    (mkNormSuccK 5 tOut.norm)
  let pRhsNormLe := mkSubCongR tyN1 tyN1 rhsW.norm (mkEqSym tyN1 wOut.norm.norm pWNorm2Eq)
    (spec.mkStepNormBound hOut tOut fnTOut pNormT)
  let iterBrW := KTm.iter (fList tyTwo) spec.sig (KTm.var 0) (ktmRen (upRen Nat.succ) spec.step) (ktmShift wOut.norm)
  let candW := ktmSubst0 (KTm.map (fList tyTwo) [tyW2] vW [iterBrW]) spec.step
  let pGuardW := mkSubCongL tyN1 tyN1 rhsW.norm wOut.norm.norm
    (mkEqSym tyN1 candW.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) candW pCandW)) pRhsNormLe
  let pIterW := mkEqTrans spec.sig (it wOut wOut.norm)
    ((KProof.ax (KAxiom.i1 (fList tyTwo) spec.sig vW spec.step wOut.norm)).impE pGuardW) pCandW
  { ctx := [tyTwo, tyW2]
    goal := finalGoal
    budget := some Footprint.muIPV
    proof := pIterW }

/-! ## Concrete Specs for Stages 1, 2, 4, 5 -/

private def specNeg : ListStageSpec where
  sig := tyW2
  step := negStep
  nilVal := ktmNil tyTwo
  nilNormEq := KProof.lemma idNormNil []
  mkStepEq h recTm r pRecEq :=
    let init := ktmCons tyTwo (KTm.case (KTm.fst (h.pair recTm)) ktmTT ktmFF) (KTm.snd (h.pair recTm))
    let rhs := ktmCons tyTwo (KTm.case h ktmTT ktmFF) r
    let hS := ktmShift h
    let recS := ktmShift recTm
    let p1 := mkCong tyW2 (ktmCons tyTwo (KTm.case (KTm.var 0) ktmTT ktmFF) (KTm.snd (hS.pair recS)))
      (KTm.fst (h.pair recTm)) (KProof.ax (KAxiom.d2Fst h recTm))
    let p2 := mkCong tyW2 (ktmCons tyTwo (KTm.case hS ktmTT ktmFF) (KTm.var 0))
      (KTm.snd (h.pair recTm)) (KProof.ax (KAxiom.d2Snd h recTm))
    let p3 := mkCong tyW2 (ktmCons tyTwo (KTm.case hS ktmTT ktmFF) (KTm.var 0)) recTm pRecEq
    (rhs, mkEqTrans tyW2 init (mkEqTrans tyW2 init p1 p2) p3)
  mkStepNormBound h t r pNorm :=
    let rhs := ktmCons tyTwo (KTm.case h ktmTT ktmFF) r
    let pNormEq := KProof.lemma idNormCons [KTm.case h ktmTT ktmFF, r]
    let pLeS5 := mkSuccLeMonoK 5 r.norm t.norm.norm pNorm
    let pLeS10 := mkS5Trans (succN 5 r.norm) (succN 5 t.norm.norm) (succN 10 t.norm.norm)
      pLeS5 (mkLeSuccK 5 (succN 5 t.norm.norm))
    mkSubCongL tyN1 tyN1 (succN 5 r.norm) (succN 10 t.norm.norm) (mkEqSym tyN1 rhs.norm pNormEq) pLeS10

private def specDup : ListStageSpec where
  sig := tyW2
  step := dupStep
  nilVal := ktmNil tyTwo
  nilNormEq := KProof.lemma idNormNil []
  mkStepEq h recTm r pRecEq :=
    let pr := h.pair recTm
    let prS := ktmShift pr
    let hS := ktmShift h
    let init := ktmCons tyTwo (KTm.fst pr) (ktmCons tyTwo (KTm.fst pr) (KTm.snd pr))
    let rhs := ktmCons tyTwo h (ktmCons tyTwo h r)
    let p1 := mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (ktmCons tyTwo (KTm.fst prS) (KTm.snd prS))) (KTm.fst pr) (KProof.ax (KAxiom.d2Fst h recTm))
    let p2 := mkCong tyW2 (ktmCons tyTwo hS (ktmCons tyTwo (KTm.var 0) (KTm.snd prS))) (KTm.fst pr) (KProof.ax (KAxiom.d2Fst h recTm))
    let p3 := mkCong tyW2 (ktmCons tyTwo hS (ktmCons tyTwo hS (KTm.var 0))) (KTm.snd pr) (KProof.ax (KAxiom.d2Snd h recTm))
    let p4 := mkCong tyW2 (ktmCons tyTwo hS (ktmCons tyTwo hS (KTm.var 0))) recTm pRecEq
    (rhs, [p2, p3, p4].foldl (mkEqTrans tyW2 init) p1)
  mkStepNormBound h t r pNorm :=
    let inner := ktmCons tyTwo h r
    let rhs := ktmCons tyTwo h inner
    let p1 := KProof.lemma idNormCons [h, inner]
    let p2 := mkCong tyN1 (succN 5 (KTm.var 0)) inner.norm (KProof.lemma idNormCons [h, r])
    let pNormEq := mkEqTrans tyN1 rhs.norm p1 p2
    let pLeS10 := mkSuccLeMonoK 10 r.norm t.norm.norm pNorm
    mkSubCongL tyN1 tyN1 (succN 10 r.norm) (succN 10 t.norm.norm) (mkEqSym tyN1 rhs.norm pNormEq) pLeS10

private def specKeep : ListStageSpec where
  sig := tyW2
  step := keepStep
  nilVal := ktmNil tyTwo
  nilNormEq := KProof.lemma idNormNil []
  mkStepEq h recTm r pRecEq :=
    let pr := h.pair recTm
    let aL := KTm.snd (ktmShift pr)
    let aR := ktmCons tyTwo ktmTT (KTm.snd (ktmShift pr))
    let bL := ktmShift r
    let bR := ktmCons tyTwo ktmTT (ktmShift r)
    let init := KTm.case (KTm.fst pr) aL aR
    let rhs := KTm.case h bL bR
    let up1 (tm : KTm) := ktmRen (upRen Nat.succ) tm
    let p1 := mkCong tyW2 (KTm.case (KTm.var 0) (up1 aL) (up1 aR)) (KTm.fst pr) (KProof.ax (KAxiom.d2Fst h recTm))
    let pFF :=
      let pL := mkEqTrans tyW2 (ktmFF.case aL aR)
        (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit aL aR))
        (mkEqTrans tyW2 (KTm.snd pr) (KProof.ax (KAxiom.d2Snd h recTm)) pRecEq)
      let pR := KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit bL bR)
      mkEqTrans tyW2 (ktmFF.case aL aR) pL (mkEqSym tyW2 (ktmFF.case bL bR) pR)
    let pTT :=
      let pL := mkEqTrans tyW2 (ktmTT.case aL aR)
        (KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit aL aR))
        (mkEqTrans tyW2 (ktmCons tyTwo ktmTT (KTm.snd pr))
          (mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (KTm.snd pr) (KProof.ax (KAxiom.d2Snd h recTm)))
          (mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) recTm pRecEq))
      let pR := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit bL bR)
      mkEqTrans tyW2 (ktmTT.case aL aR) pL (mkEqSym tyW2 (ktmTT.case bL bR) pR)
    let p2 := mkTwoCasesScrut tyW2 h aL aR bL bR pFF pTT
    (rhs, mkEqTrans tyW2 init p1 p2)
  mkStepNormBound h t r pNorm :=
    let bL := ktmShift r
    let bR := ktmCons tyTwo ktmTT (ktmShift r)
    let goalBnd := succN 10 t.norm.norm
    let pFF :=
      let pBeta := KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit bL bR)
      let pSub := mkS5Trans r.norm t.norm.norm goalBnd pNorm (mkLeSuccK 10 t.norm.norm)
      mkSubCongL tyN1 tyN1 r.norm goalBnd
        (mkEqSym tyN1 (ktmFF.case bL bR).norm (mkCong tyN1 (KTm.norm (KTm.var 0)) (ktmFF.case bL bR) pBeta)) pSub
    let pTT :=
      let pBeta := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit bL bR)
      let pNormCons := KProof.lemma idNormCons [ktmTT, r]
      let pNormEq := mkEqTrans tyN1 (ktmTT.case bL bR).norm
        (mkCong tyN1 (KTm.norm (KTm.var 0)) (ktmTT.case bL bR) pBeta) pNormCons
      let pSub := mkS5Trans (succN 5 r.norm) (succN 5 t.norm.norm) goalBnd
        (mkSuccLeMonoK 5 r.norm t.norm.norm pNorm) (mkLeSuccK 5 (succN 5 t.norm.norm))
      mkSubCongL tyN1 tyN1 (succN 5 r.norm) goalBnd
        (mkEqSym tyN1 (ktmTT.case bL bR).norm pNormEq) pSub
    mkTwoCasesSubCase h bL bR goalBnd pFF pTT

private def specCost : ListStageSpec where
  sig := tyN1
  step := costStep
  nilVal := ktmZeroN1
  nilNormEq := KProof.lemma idNormZero []
  mkStepEq h recTm r pRecEq :=
    let pr := h.pair recTm
    let aL := ktmSucc (KTm.snd (ktmShift pr))
    let aR := ktmSucc (ktmSucc (KTm.snd (ktmShift pr)))
    let bL := ktmSucc (ktmShift r)
    let bR := ktmSucc (ktmSucc (ktmShift r))
    let init := KTm.case (KTm.fst pr) aL aR
    let up1 (tm : KTm) := ktmRen (upRen Nat.succ) tm
    let p1 := mkCong tyN1 (KTm.case (KTm.var 0) (up1 aL) (up1 aR)) (KTm.fst pr) (KProof.ax (KAxiom.d2Fst h recTm))
    let pFF :=
      let pL := mkEqTrans tyN1 (ktmFF.case aL aR)
        (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit aL aR))
        (mkEqTrans tyN1 (ktmSucc (KTm.snd pr))
          (mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.snd pr) (KProof.ax (KAxiom.d2Snd h recTm)))
          (mkCong tyN1 (ktmSucc (KTm.var 0)) recTm pRecEq))
      let pR := KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit bL bR)
      mkEqTrans tyN1 (ktmFF.case aL aR) pL (mkEqSym tyN1 (ktmFF.case bL bR) pR)
    let pTT :=
      let pL := mkEqTrans tyN1 (ktmTT.case aL aR)
        (KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit aL aR))
        (mkEqTrans tyN1 (succN 2 (KTm.snd pr))
          (mkCong tyN1 (succN 2 (KTm.var 0)) (KTm.snd pr) (KProof.ax (KAxiom.d2Snd h recTm)))
          (mkCong tyN1 (succN 2 (KTm.var 0)) recTm pRecEq))
      let pR := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit bL bR)
      mkEqTrans tyN1 (ktmTT.case aL aR) pL (mkEqSym tyN1 (ktmTT.case bL bR) pR)
    let p2 := mkTwoCasesScrut tyN1 h aL aR bL bR pFF pTT
    (KTm.case h bL bR, mkEqTrans tyN1 init p1 p2)
  mkStepNormBound h t r pNorm :=
    let bL := ktmSucc (ktmShift r)
    let bR := ktmSucc (ktmSucc (ktmShift r))
    let goalBnd := succN 10 t.norm.norm
    let pFF :=
      let pBeta := KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit bL bR)
      let pNormEq := mkEqTrans tyN1 (ktmFF.case bL bR).norm
        (mkCong tyN1 (KTm.norm (KTm.var 0)) (ktmFF.case bL bR) pBeta) (mkNormSuccK 1 r)
      let pSub := mkS5Trans (succN 2 r.norm) (succN 2 t.norm.norm) goalBnd
        (mkSuccLeMonoK 2 r.norm t.norm.norm pNorm) (mkLeSuccK 8 (succN 2 t.norm.norm))
      mkSubCongL tyN1 tyN1 (succN 2 r.norm) goalBnd
        (mkEqSym tyN1 (ktmFF.case bL bR).norm pNormEq) pSub
    let pTT :=
      let pBeta := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit bL bR)
      let pNormEq := mkEqTrans tyN1 (ktmTT.case bL bR).norm
        (mkCong tyN1 (KTm.norm (KTm.var 0)) (ktmTT.case bL bR) pBeta) (mkNormSuccK 2 r)
      let pSub := mkS5Trans (succN 4 r.norm) (succN 4 t.norm.norm) goalBnd
        (mkSuccLeMonoK 4 r.norm t.norm.norm pNorm) (mkLeSuccK 6 (succN 4 t.norm.norm))
      mkSubCongL tyN1 tyN1 (succN 4 r.norm) goalBnd
        (mkEqSym tyN1 (ktmTT.case bL bR).norm pNormEq) pSub
    mkTwoCasesSubCase h bL bR goalBnd pFF pTT

/-! ## Stage 3 (`false_run`) Entries -/

private def mkCandN1Zero (b : KTm) : KProof :=
  let v := KTm.inl Ty.one tyN1 KTm.unit
  let iterBr := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift b)
  let mapped := KTm.map fN1 [tyN1] v [iterBr]
  let cand := ktmSubst0 mapped falseStep
  let pMap1 := KProof.ax (KAxiom.d5SumL Ty.one (Ty.var 0) [tyN1] [iterBr] KTm.unit)
  let pMap2 := mkCong (Ty.one.sum tyW2) (KTm.inl Ty.one tyW2 (KTm.var 0))
    (KTm.map Ty.one [tyN1] KTm.unit [iterBr]) (KProof.ax (KAxiom.d5One [tyN1] [iterBr]))
  let pMap := mkEqTrans (Ty.one.sum tyW2) mapped pMap1 pMap2
  let p1 := mkCong tyW2 (ktmSubst0 (KTm.var 0) falseStep) mapped pMap
  let p2 := KProof.ax (KAxiom.d3BetaL tyW2 KTm.unit (ktmNil tyTwo) (ktmCons tyTwo ktmFF (KTm.var 0)))
  mkEqTrans tyW2 cand p1 p2

private def mkCandN1Succ (k b _r : KTm) (pRecEq : KProof) : KProof :=
  let v := KTm.inr Ty.one tyN1 k
  let iterBr := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift b)
  let mapped := KTm.map fN1 [tyN1] v [iterBr]
  let cand := ktmSubst0 mapped falseStep
  let pMap1 := KProof.ax (KAxiom.d5SumR Ty.one (Ty.var 0) [tyN1] [iterBr] k)
  let pMap2 := mkCong (Ty.one.sum tyW2) (KTm.inr Ty.one tyW2 (KTm.var 0))
    (KTm.map (Ty.var 0) [tyN1] k [iterBr]) (KProof.ax (KAxiom.d5Var [tyN1] [iterBr] 0 k))
  let pMap := mkEqTrans (Ty.one.sum tyW2) mapped pMap1 pMap2
  let p1 := mkCong tyW2 (ktmSubst0 (KTm.var 0) falseStep) mapped pMap
  let recTm := KTm.iter fN1 tyW2 k falseStep b
  let p2 := KProof.ax (KAxiom.d3BetaR Ty.one recTm (ktmNil tyTwo) (ktmCons tyTwo ktmFF (KTm.var 0)))
  let p3 := mkCong tyW2 (ktmCons tyTwo ktmFF (KTm.var 0)) recTm pRecEq
  mkEqTrans tyW2 cand (mkEqTrans tyW2 cand p1 p2) p3

private def mkZeroNorm3Eq21 : KProof :=
  let z := ktmZeroN1
  let p1 := KProof.lemma idNormZero []
  let p2 := mkEqTrans tyN1 z.norm.norm
    (mkCong tyN1 (KTm.norm (KTm.var 0)) z.norm p1)
    (mkEqTrans tyN1 (succN 3 z).norm (mkNormSuccK 3 z)
      (mkCong tyN1 (succN 6 (KTm.var 0)) z.norm p1))
  let p3 := mkEqTrans tyN1 z.norm.norm.norm
    (mkCong tyN1 (KTm.norm (KTm.var 0)) z.norm.norm p2)
    (mkEqTrans tyN1 (succN 9 z).norm (mkNormSuccK 9 z)
      (mkCong tyN1 (succN 18 (KTm.var 0)) z.norm p1))
  p3

private def entryFalseZero : KThmEntry :=
  let z := ktmZeroN1
  let b := z.norm.norm
  let v := KTm.inl Ty.one tyN1 KTm.unit
  let iterBr := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift b)
  let cand := ktmSubst0 (KTm.map fN1 [tyN1] v [iterBr]) falseStep
  let pCandEq := mkCandN1Zero b
  let pCandNormEq := mkEqTrans tyN1 cand.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq) (KProof.lemma idNormNil [])
  let pGuard := mkSubCongL tyN1 tyN1 (succN 3 z) b.norm (mkEqSym tyN1 cand.norm pCandNormEq)
    (mkSubCongR tyN1 tyN1 (succN 3 z) (mkEqSym tyN1 b.norm mkZeroNorm3Eq21) (mkLeSuccK 18 (succN 3 z)))
  let pI1 := (KProof.ax (KAxiom.i1 fN1 tyW2 v falseStep b)).impE pGuard
  { ctx := []
    goal := KFm.eq tyW2 (false_run z) (ktmNil tyTwo)
    budget := some Footprint.muIPV
    proof := mkEqTrans tyW2 (false_run z) pI1 pCandEq }

private def entryFalseSucc : KThmEntry :=
  let it (x bound : KTm) : KTm := KTm.iter fN1 tyW2 x falseStep bound
  let kOut := KTm.var 0
  let nOut := ktmSucc kOut
  let uPhi := KTm.var 0
  let nPhi := ktmSucc (KTm.var 1)
  let bBigPhi := nPhi.norm.norm
  let uInB := KTm.var 1
  let bInB := KTm.var 0
  let phi :=
    (KFm.sub tyN1 tyN1 uPhi nPhi).imp
      (kfmBForallSub tyN1 tyN1 bBigPhi
        ((KFm.sub tyN1 tyN1 uInB.norm.norm bInB).imp
          ((KFm.eq tyW2 (it uInB bInB) (it uInB uInB.norm.norm)).and
            (KFm.sub tyN1 tyN1 (it uInB uInB.norm.norm).norm uInB.norm.norm.norm))))
  let mkZeroCase (bTm : KTm) (pNorm2LeB : KProof) : KProof :=
    let z := ktmZeroN1
    let v := KTm.inl Ty.one tyN1 KTm.unit
    let iterBr := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift bTm)
    let cand := ktmSubst0 (KTm.map fN1 [tyN1] v [iterBr]) falseStep
    let pCandEq := mkCandN1Zero bTm
    let pCandNormEq := mkEqTrans tyN1 cand.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq) (KProof.lemma idNormNil [])
    let p3Le21 := mkLeSuccK 18 (succN 3 z)
    let p21LeBNorm := mkSubCongL tyN1 tyN1 z.norm.norm.norm bTm.norm mkZeroNorm3Eq21 (mkS5NormMono z.norm.norm bTm pNorm2LeB)
    let p3LeBNorm := mkS5Trans (succN 3 z) (succN 21 z) bTm.norm p3Le21 p21LeBNorm
    let pGuard := mkSubCongL tyN1 tyN1 (succN 3 z) bTm.norm (mkEqSym tyN1 cand.norm pCandNormEq) p3LeBNorm
    let pI1 := (KProof.ax (KAxiom.i1 fN1 tyW2 v falseStep bTm)).impE pGuard
    mkEqTrans tyW2 (it z bTm) pI1 pCandEq
  let z := ktmZeroN1
  let pBase :=
    let bTm := KTm.var 0
    let pEqB := mkZeroCase bTm (KProof.hyp 0)
    let pEqZN := mkZeroCase z.norm.norm (subRefl tyN1 z.norm.norm)
    let pEq := mkEqTrans tyW2 (it z bTm) pEqB (mkEqSym tyW2 (it z z.norm.norm) pEqZN)
    let pValNorm := mkEqTrans tyN1 (it z z.norm.norm).norm
      (mkCong tyN1 (KTm.norm (KTm.var 0)) (it z z.norm.norm) pEqZN) (KProof.lemma idNormNil [])
    let pSub := mkSubCongL tyN1 tyN1 (succN 3 z) z.norm.norm.norm
      (mkEqSym tyN1 (it z z.norm.norm).norm pValNorm)
      (mkSubCongR tyN1 tyN1 (succN 3 z) (mkEqSym tyN1 z.norm.norm.norm mkZeroNorm3Eq21) (mkLeSuccK 18 (succN 3 z)))
    KProof.impI (KFm.sub tyN1 tyN1 z nOut)
      (KProof.forallI tyN1
        (KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift nOut.norm.norm))
          (KProof.impI (KFm.sub tyN1 tyN1 z.norm.norm (KTm.var 0))
            (KProof.andI pEq pSub))))
  let pStep :=
    let bTm := KTm.var 0
    let kS := KTm.var 1
    let uS := ktmSucc kS
    let nS := ktmSucc (KTm.var 2)
    let pKSubU := KProof.lemma idLeSucc [kS]
    let pKSubN := mkS5Trans kS uS nS pKSubU (KProof.hyp 2)
    let pUNorm1 := KProof.lemma idNormSucc [kS]
    let pUNorm2 := mkEqTrans tyN1 uS.norm.norm
      (mkCong tyN1 (KTm.norm (KTm.var 0)) uS.norm pUNorm1) (mkNormSuccK 2 kS.norm)
    let pUNorm3 := mkEqTrans tyN1 uS.norm.norm.norm
      (mkCong tyN1 (KTm.norm (KTm.var 0)) uS.norm.norm pUNorm2) (mkNormSuccK 4 kS.norm.norm)
    let pK2LeU2 := mkSubCongR tyN1 tyN1 kS.norm.norm (mkEqSym tyN1 uS.norm.norm pUNorm2) (mkLeSuccK 4 kS.norm.norm)
    let pK2LeB := mkS5Trans kS.norm.norm uS.norm.norm bTm pK2LeU2 (KProof.hyp 0)
    let pU2LeN2 := mkS5NormMono uS.norm nS.norm (mkS5NormMono uS nS (KProof.hyp 2))
    let pIHAtB := ((((KProof.hyp 3).impE pKSubN).forallE bTm).impE (KProof.hyp 1)).impE pK2LeB
    let pIHAtU := ((((KProof.hyp 3).impE pKSubN).forallE uS.norm.norm).impE pU2LeN2).impE pK2LeU2
    let pEqB := pIHAtB.andE1
    let pNormBound := pIHAtB.andE2
    let pEqU := pIHAtU.andE1
    let fnK := it kS kS.norm.norm
    let vU := KTm.inr Ty.one tyN1 kS
    let rhs := ktmCons tyTwo ktmFF fnK
    let pCandB := mkCandN1Succ kS bTm fnK pEqB
    let pCandU := mkCandN1Succ kS uS.norm.norm fnK pEqU
    let pRhsNormEq := KProof.lemma idNormCons [ktmFF, fnK]
    let pRhsLeS5 := mkSubCongL tyN1 tyN1 (succN 5 fnK.norm) (succN 5 kS.norm.norm.norm) (mkEqSym tyN1 rhs.norm pRhsNormEq)
      (mkSuccLeMonoK 5 fnK.norm kS.norm.norm.norm pNormBound)
    let pS5LeS8 := mkLeSuccK 3 (succN 5 kS.norm.norm.norm)
    let pRhsLeU3 := mkSubCongR tyN1 tyN1 rhs.norm (mkEqSym tyN1 uS.norm.norm.norm pUNorm3)
      (mkS5Trans rhs.norm (succN 5 kS.norm.norm.norm) (succN 8 kS.norm.norm.norm) pRhsLeS5 pS5LeS8)
    let pRhsLeBNorm := mkS5Trans rhs.norm uS.norm.norm.norm bTm.norm pRhsLeU3 (mkS5NormMono uS.norm.norm bTm (KProof.hyp 0))
    let iterBrB := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift bTm)
    let candB := ktmSubst0 (KTm.map fN1 [tyN1] vU [iterBrB]) falseStep
    let iterBrU := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift uS.norm.norm)
    let candU := ktmSubst0 (KTm.map fN1 [tyN1] vU [iterBrU]) falseStep
    let pGuardB := mkSubCongL tyN1 tyN1 rhs.norm bTm.norm
      (mkEqSym tyN1 candB.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) candB pCandB)) pRhsLeBNorm
    let pGuardU := mkSubCongL tyN1 tyN1 rhs.norm uS.norm.norm.norm
      (mkEqSym tyN1 candU.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) candU pCandU)) pRhsLeU3
    let pIterB := mkEqTrans tyW2 (it uS bTm) ((KProof.ax (KAxiom.i1 fN1 tyW2 vU falseStep bTm)).impE pGuardB) pCandB
    let pIterU := mkEqTrans tyW2 (it uS uS.norm.norm) ((KProof.ax (KAxiom.i1 fN1 tyW2 vU falseStep uS.norm.norm)).impE pGuardU) pCandU
    let pFinalEq := mkEqTrans tyW2 (it uS bTm) pIterB (mkEqSym tyW2 (it uS uS.norm.norm) pIterU)
    let pFinalNorm := mkSubCongL tyN1 tyN1 rhs.norm uS.norm.norm.norm
      (mkEqSym tyN1 (it uS uS.norm.norm).norm (mkCong tyN1 (KTm.norm (KTm.var 0)) (it uS uS.norm.norm) pIterU))
      pRhsLeU3
    let uPre := ktmSucc (KTm.var 0)
    let nPre := ktmSucc (KTm.var 1)
    KProof.impI (KFm.sub tyN1 tyN1 uPre nPre)
      (KProof.forallI tyN1
        (KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift nPre.norm.norm))
          (KProof.impI (KFm.sub tyN1 tyN1 uS.norm.norm (KTm.var 0))
            (KProof.andI pFinalEq pFinalNorm))))
  let pInd := (mkN1Ind kOut phi pBase pStep).getD KProof.topI
  let pKSubN := KProof.lemma idLeSucc [kOut]
  let pInst := (((pInd.impE pKSubN).forallE nOut.norm.norm).impE (subRefl tyN1 nOut.norm.norm)).impE
    (mkS5NormMono kOut.norm nOut.norm (mkS5NormMono kOut nOut pKSubN))
  let pEqK := pInst.andE1
  let pNormK := pInst.andE2
  let fnKOut := it kOut kOut.norm.norm
  let vN := KTm.inr Ty.one tyN1 kOut
  let rhsN := ktmCons tyTwo ktmFF fnKOut
  let pCandN := mkCandN1Succ kOut nOut.norm.norm fnKOut pEqK
  let pN3Eq := mkEqTrans tyN1 nOut.norm.norm.norm
    (mkCong tyN1 (KTm.norm (KTm.var 0)) nOut.norm.norm
      (mkEqTrans tyN1 nOut.norm.norm
        (mkCong tyN1 (KTm.norm (KTm.var 0)) nOut.norm (KProof.lemma idNormSucc [kOut]))
        (mkNormSuccK 2 kOut.norm)))
    (mkNormSuccK 4 kOut.norm.norm)
  let pRhsLe := mkSubCongR tyN1 tyN1 rhsN.norm (mkEqSym tyN1 nOut.norm.norm.norm pN3Eq)
    (mkS5Trans rhsN.norm (succN 5 kOut.norm.norm.norm) (succN 8 kOut.norm.norm.norm)
      (mkSubCongL tyN1 tyN1 (succN 5 fnKOut.norm) (succN 5 kOut.norm.norm.norm)
        (mkEqSym tyN1 rhsN.norm (KProof.lemma idNormCons [ktmFF, fnKOut]))
        (mkSuccLeMonoK 5 fnKOut.norm kOut.norm.norm.norm pNormK))
      (mkLeSuccK 3 (succN 5 kOut.norm.norm.norm)))
  let iterBrN := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) falseStep) (ktmShift nOut.norm.norm)
  let candN := ktmSubst0 (KTm.map fN1 [tyN1] vN [iterBrN]) falseStep
  let pGuardN := mkSubCongL tyN1 tyN1 rhsN.norm nOut.norm.norm.norm
    (mkEqSym tyN1 candN.norm (mkCong tyN1 (KTm.norm (KTm.var 0)) candN pCandN)) pRhsLe
  let pIterN := mkEqTrans tyW2 (it nOut nOut.norm.norm)
    ((KProof.ax (KAxiom.i1 fN1 tyW2 vN falseStep nOut.norm.norm)).impE pGuardN) pCandN
  { ctx := [tyN1]
    goal := KFm.eq tyW2 (false_run (ktmSucc (KTm.var 0))) (ktmCons tyTwo ktmFF (false_run (KTm.var 0)))
    budget := some Footprint.muIPV
    proof := pIterN }

/-! ## Target Composition Entry (`d5_comp`) -/

private def entryD5Comp : KThmEntry :=
  let comp (n : KTm) : KTm := step_cost (keep_tt (dup_bits (neg_bits (false_run n))))
  let rhs (n : KTm) : KTm := KTm.add (KTm.add n n) (KTm.add n n)
  let phi := KFm.eq tyN1 (comp (KTm.var 0)) (rhs (KTm.var 0))
  let pBase :=
    let z := ktmZeroN1
    let f0 := false_run z
    let f1 := neg_bits f0
    let f2 := dup_bits f1
    let f3 := keep_tt f2
    let p0 := KProof.lemma idFalseZero []
    let p1 := mkEqTrans tyW2 f1 (mkCong tyW2 (neg_bits (KTm.var 0)) f0 p0) (KProof.lemma idNegNil [])
    let p2 := mkEqTrans tyW2 f2 (mkCong tyW2 (dup_bits (KTm.var 0)) f1 p1) (KProof.lemma idDupNil [])
    let p3 := mkEqTrans tyW2 f3 (mkCong tyW2 (keep_tt (KTm.var 0)) f2 p2) (KProof.lemma idKeepNil [])
    let pLHS := mkEqTrans tyN1 (comp z) (mkCong tyN1 (step_cost (KTm.var 0)) f3 p3) (KProof.lemma idCostNil [])
    let pZ := KProof.ax (KAxiom.n1AddZero z)
    let pR1 := mkCong tyN1 ((KTm.var 0).add (z.add z)) (z.add z) pZ
    let pR2 := mkCong tyN1 (z.add (KTm.var 0)) (z.add z) pZ
    let pRHS := mkEqTrans tyN1 (rhs z) (mkEqTrans tyN1 (rhs z) pR1 pR2) pZ
    mkEqTrans tyN1 (comp z) pLHS (mkEqSym tyN1 (rhs z) pRHS)
  let pStep :=
    let k := KTm.var 0
    let sk := ktmSucc k
    let f0 := false_run k
    let f1 := neg_bits f0
    let f2 := dup_bits f1
    let f3 := keep_tt f2
    let f4 := step_cost f3
    let p0 := KProof.lemma idFalseSucc [k]
    let p1a := mkCong tyW2 (neg_bits (KTm.var 0)) (false_run sk) p0
    let p1b := KProof.lemma idNegCons [ktmFF, f0]
    let p1c := mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (ktmShift f1)) (KTm.case ktmFF ktmTT ktmFF)
      (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF))
    let p1 := mkEqTrans tyW2 (neg_bits (false_run sk)) (mkEqTrans tyW2 (neg_bits (false_run sk)) p1a p1b) p1c
    let p2a := mkCong tyW2 (dup_bits (KTm.var 0)) (neg_bits (false_run sk)) p1
    let p2b := KProof.lemma idDupCons [ktmTT, f1]
    let p2 := mkEqTrans tyW2 (dup_bits (neg_bits (false_run sk))) p2a p2b
    let pKeepTT (w : KTm) : KProof :=
      let pK1 := KProof.lemma idKeepCons [ktmTT, w]
      let pK2 := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmShift (keep_tt w)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt w))))
      mkEqTrans tyW2 (keep_tt (ktmCons tyTwo ktmTT w)) pK1 pK2
    let p3a := mkCong tyW2 (keep_tt (KTm.var 0)) (dup_bits (neg_bits (false_run sk))) p2
    let p3b := pKeepTT (ktmCons tyTwo ktmTT f2)
    let p3c := mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (keep_tt (ktmCons tyTwo ktmTT f2)) (pKeepTT f2)
    let p3 := mkEqTrans tyW2 (keep_tt (dup_bits (neg_bits (false_run sk))))
      (mkEqTrans tyW2 (keep_tt (dup_bits (neg_bits (false_run sk)))) p3a p3b) p3c
    let pCostTT (w : KTm) : KProof :=
      let pC1 := KProof.lemma idCostCons [ktmTT, w]
      let pC2 := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmSucc (ktmShift (step_cost w))) (succN 2 (ktmShift (step_cost w))))
      mkEqTrans tyN1 (step_cost (ktmCons tyTwo ktmTT w)) pC1 pC2
    let p4a := mkCong tyN1 (step_cost (KTm.var 0)) (keep_tt (dup_bits (neg_bits (false_run sk)))) p3
    let p4b := pCostTT (ktmCons tyTwo ktmTT f3)
    let p4c := mkCong tyN1 (succN 2 (KTm.var 0)) (step_cost (ktmCons tyTwo ktmTT f3)) (pCostTT f3)
    let p4d := mkCong tyN1 (succN 4 (KTm.var 0)) f4 (KProof.hyp 0)
    let pLHS := [p4b, p4c, p4d].foldl (mkEqTrans tyN1 (comp sk)) p4a
    let pSkSk := mkEqTrans tyN1 (sk.add sk)
      (KProof.ax (KAxiom.n1AddSucc k sk))
      (mkCong tyN1 (ktmSucc (KTm.var 0)) (k.add sk) (KProof.lemma idAddSuccR [k, k]))
    let kk := k.add k
    let skS := ktmShift sk
    let kkS := ktmShift kk
    let pR1 := mkCong tyN1 ((KTm.var 0).add (skS.add skS)) (sk.add sk) pSkSk
    let pR2 := mkCong tyN1 ((succN 2 kkS).add (KTm.var 0)) (sk.add sk) pSkSk
    let pR3 := KProof.ax (KAxiom.n1AddSucc (succN 1 kk) (succN 2 kk))
    let pR4 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((succN 1 kk).add (succN 2 kk)) (KProof.ax (KAxiom.n1AddSucc kk (succN 2 kk)))
    let pR5 := mkCong tyN1 (succN 2 (KTm.var 0)) (kk.add (succN 2 kk)) (KProof.lemma idAddSuccR [kk, ktmSucc kk])
    let pR6 := mkCong tyN1 (succN 3 (KTm.var 0)) (kk.add (ktmSucc kk)) (KProof.lemma idAddSuccR [kk, kk])
    let pRHS := [pR2, pR3, pR4, pR5, pR6].foldl (mkEqTrans tyN1 (rhs sk)) pR1
    mkEqTrans tyN1 (comp sk) pLHS (mkEqSym tyN1 (rhs sk) pRHS)
  { ctx := [tyN1]
    goal := phi
    budget := some Footprint.muIPV
    proof := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI }

/-! ## Complete Module & Diagnostic -/

private def allEntries : List KThmEntry :=
  [ entryLeZeroEq
  , entryLeSucc
  , entrySuccLeMono
  , entryConsSub
  , entryNormTwo
  , entryNormNil
  , entryNormCons
  , entryNormZero
  , entryNormSucc
  , entryAddZeroR
  , entryAddSuccR
  , mkListNilEntry specNeg
  , mkListConsEntry specNeg (KFm.eq tyW2 (neg_bits (ktmCons tyTwo (KTm.var 0) (KTm.var 1))) (ktmCons tyTwo (KTm.case (KTm.var 0) ktmTT ktmFF) (neg_bits (KTm.var 1))))
  , mkListNilEntry specDup
  , mkListConsEntry specDup (KFm.eq tyW2 (dup_bits (ktmCons tyTwo (KTm.var 0) (KTm.var 1))) (ktmCons tyTwo (KTm.var 0) (ktmCons tyTwo (KTm.var 0) (dup_bits (KTm.var 1)))))
  , entryFalseZero
  , entryFalseSucc
  , mkListNilEntry specKeep
  , mkListConsEntry specKeep (KFm.eq tyW2 (keep_tt (ktmCons tyTwo (KTm.var 0) (KTm.var 1))) (KTm.case (KTm.var 0) (ktmShift (keep_tt (KTm.var 1))) (ktmCons tyTwo ktmTT (ktmShift (keep_tt (KTm.var 1))))))
  , mkListNilEntry specCost
  , mkListConsEntry specCost (KFm.eq tyN1 (step_cost (ktmCons tyTwo (KTm.var 0) (KTm.var 1))) (KTm.case (KTm.var 0) (ktmSucc (ktmShift (step_cost (KTm.var 1)))) (ktmSucc (ktmSucc (ktmShift (step_cost (KTm.var 1)))))))
  , entryD5Comp
  ]

private def ppTmD : KTm → String
  | .var n => s!"v{n}" | .absurd _ _ => "abs" | .unit => "()"
  | .pair a b => s!"({ppTmD a},{ppTmD b})" | .fst r => s!"fst({ppTmD r})" | .snd r => s!"snd({ppTmD r})"
  | .inl _ _ r => s!"inl({ppTmD r})" | .inr _ _ r => s!"inr({ppTmD r})" | .case r u v => s!"case({ppTmD r},{ppTmD u},{ppTmD v})"
  | .in_ _ r => s!"in({ppTmD r})" | .out r => s!"out({ppTmD r})" | .map _ _ r _ => s!"map({ppTmD r})"
  | .norm r => s!"norm({ppTmD r})" | .add m n => s!"({ppTmD m}+{ppTmD n})" | .mul m n => s!"({ppTmD m}*{ppTmD n})"
  | .iter _ _ r _ b => s!"iter({ppTmD r},{ppTmD b})"

private def ppFmD : KFm → String
  | .bot => "bot" | .top => "top" | .eq _ s t => s!"({ppTmD s}={ppTmD t})" | .sub _ _ s t => s!"({ppTmD s}<={ppTmD t})"
  | .and a b => s!"({ppFmD a}/\\{ppFmD b})" | .or a b => s!"({ppFmD a}\\/{ppFmD b})" | .imp a b => s!"({ppFmD a}->{ppFmD b})"
  | .forall_ _ b => s!"(A.{ppFmD b})" | .exists_ _ b => s!"(E.{ppFmD b})"

private def diagProof (env : List EnvEntry) (G : Ctx) (Delta : List KFm) (p : KProof) : String :=
  match synthProof env G Delta p with
  | some _ => "OK"
  | none =>
    match p with
    | .ax _ => s!"AX_FAIL"
    | .hyp idx => s!"HYP_FAIL({idx}, len={Delta.length})"
    | .lemma lid args =>
      match env[lid]? with
      | none => s!"LEMMA_MISSING({lid})"
      | some e => s!"LEMMA_ARGS_FAIL({lid}, ok={checkKArgs G args e.ctx})"
    | .botE phi q => s!"botE(wf={checkKFm G phi}) -> {diagProof env G Delta q}"
    | .andI p1 p2 =>
      let r1 := diagProof env G Delta p1
      let r2 := diagProof env G Delta p2
      if r1 != "OK" then s!"andI.1 -> {r1}" else s!"andI.2 -> {r2}"
    | .andE1 q => s!"andE1 -> {diagProof env G Delta q}"
    | .andE2 q => s!"andE2 -> {diagProof env G Delta q}"
    | .orI1 psi q => s!"orI1(wf={checkKFm G psi}) -> {diagProof env G Delta q}"
    | .orI2 phi q => s!"orI2(wf={checkKFm G phi}) -> {diagProof env G Delta q}"
    | .orE p0 pL pR =>
      match synthProof env G Delta p0 with
      | none => s!"orE.0 -> {diagProof env G Delta p0}"
      | some (KFm.or phi psi, _) =>
        let rL := diagProof env G (phi :: Delta) pL
        let rR := diagProof env G (psi :: Delta) pR
        if rL != "OK" then s!"orE.L -> {rL}"
        else if rR != "OK" then s!"orE.R -> {rR}"
        else "orE.mismatch"
      | some (f, _) => s!"orE.notOr({ppFmD f})"
    | .impI phi q => s!"impI(wf={checkKFm G phi}, {ppFmD phi}) -> {diagProof env G (phi :: Delta) q}"
    | .impE p1 p2 =>
      match synthProof env G Delta p1, synthProof env G Delta p2 with
      | none, _ => s!"impE.1 -> {diagProof env G Delta p1}"
      | _, none => s!"impE.2 -> {diagProof env G Delta p2}"
      | some (KFm.imp a _, _), some (a', _) => s!"impE.mismatch({ppFmD a} vs {ppFmD a'})"
      | some (f, _), _ => s!"impE.notImp({ppFmD f})"
    | .forallI sig q => s!"forallI -> {diagProof env (sig :: G) (Delta.map kfmShift) q}"
    | .forallE q t =>
      match synthProof env G Delta q with
      | none => s!"forallE.q -> {diagProof env G Delta q}"
      | some (KFm.forall_ sig _, _) => s!"forallE.ty({inferKType G t |>.isSome}, sig==)"
      | some (f, _) => s!"forallE.notForall({ppFmD f})"
    | .eqE phi pEq pSub =>
      match synthProof env G Delta pEq, synthProof env G Delta pSub with
      | none, _ => s!"eqE.eq -> {diagProof env G Delta pEq}"
      | _, none => s!"eqE.sub -> {diagProof env G Delta pSub}"
      | some (KFm.eq sig s _, _), some (subR, _) =>
        s!"eqE.mismatch(wf={checkKFm (sig :: G) phi}, sub={ppFmD subR} vs {ppFmD (kfmSubst0 s phi)})"
      | some (f, _), _ => s!"eqE.notEq({ppFmD f})"
    | _ => "OTHER_FAIL"

private def runDiag : IO Unit := do
  let mut env : List EnvEntry := []
  for (e, idx) in allEntries.zipIdx do
    match checkEntry env e with
    | some item =>
      IO.println s!"[{idx}] PASS"
      env := env ++ [item]
    | none =>
      let wf := wfCtx e.ctx && checkKFm e.ctx e.goal
      let sp := synthProof env e.ctx [] e.proof
      let eqg := match sp with | some (f, _) => s!"res={ppFmD f} vs goal={ppFmD e.goal} eq={kfmEqErased f e.goal}" | none => diagProof env e.ctx [] e.proof
      IO.println s!"[{idx}] FAIL wf={wf} {eqg}"
      env := env ++ [{ ctx := e.ctx, goal := e.goal, fp := Footprint.muIPV }]

#eval runDiag

def _diag : Nat := ()
