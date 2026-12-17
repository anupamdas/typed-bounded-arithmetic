import MuPVLean
open MuPVLean

-- ============================================================================
-- Object-level macros (Stages 1-4)
-- ============================================================================

private def negStep : KTm :=
  .case (.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0)))

def neg_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w negStep w

private def dupStep : KTm :=
  .case (.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo (.fst (.var 0)) (ktmCons tyTwo (.fst (.var 0)) (.snd (.var 0))))

def dup_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w dupStep (.pair w w)

private def falseRunStep : KTm :=
  .case (.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo ktmFF (.var 0))

def false_run (n : KTm) : KTm :=
  .iter fN1 tyW2 n falseRunStep (.pair (.pair n n) n)

private def keepTTStep : KTm :=
  .case (.var 0) (ktmNil tyTwo)
    (.case (.fst (.var 0)) (.snd (.var 1)) (ktmCons tyTwo ktmTT (.snd (.var 1))))

def keep_tt (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w keepTTStep w

-- ============================================================================
-- Bundled N1 arithmetic hypotheses from Basic.lean
-- ============================================================================

private def fmAddZeroR : KFm :=
  .forall_ tyN1 (.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0))

private def fmAddSuccR : KFm :=
  .forall_ tyN1 (.forall_ tyN1
    (.eq tyN1 (.add (.var 0) (ktmSucc (.var 1))) (ktmSucc (.add (.var 0) (.var 1)))))

private def fmAddComm : KFm :=
  .forall_ tyN1 (.forall_ tyN1
    (.eq tyN1 (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))))

private def fmLeZero : KFm :=
  .forall_ tyN1 (.sub tyN1 tyN1 ktmZeroN1 (.var 0))

private def fmLeSucc : KFm :=
  .forall_ tyN1 (.sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0)))

private def fmSuccLe : KFm :=
  .forall_ tyN1 (.forall_ tyN1
    ((.sub tyN1 tyN1 (.var 0) (.var 1)).imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))))

private def H_n1_fm : KFm :=
  fmAddZeroR.and (fmAddSuccR.and (fmAddComm.and (fmLeZero.and (fmLeSucc.and fmSuccLe))))

private def pAddZeroR (h : KProof) (a : KTm) : KProof :=
  h.andE1.forallE a

private def pAddSuccR (h : KProof) (a b : KTm) : KProof :=
  (h.andE2.andE1.forallE b).forallE a

private def pAddComm (h : KProof) (a b : KTm) : KProof :=
  (h.andE2.andE2.andE1.forallE b).forallE a

private def pLeZero (h : KProof) (a : KTm) : KProof :=
  h.andE2.andE2.andE2.andE1.forallE a

private def pLeSucc (h : KProof) (a : KTm) : KProof :=
  h.andE2.andE2.andE2.andE2.andE1.forallE a

private def pSuccLe (h : KProof) (a b : KTm) (p : KProof) : KProof :=
  ((h.andE2.andE2.andE2.andE2.andE2.forallE b).forallE a).impE p

-- ============================================================================
-- General KProof combinators
-- ============================================================================

private def pSuccN : Nat → KTm → KTm
  | 0, t => t
  | k + 1, t => ktmSucc (pSuccN k t)

private def pEqChain (sig : Ty) (s : KTm) : List KProof → KProof
  | [] => .eqI s
  | p :: ps => ps.foldl (mkEqTrans sig s) p

private def pSubRefl (ty : Ty) (t : KTm) : KProof :=
  (mkSubReflOfTy ty t).getD .topI

private def pLeTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  (.ax (.s5Trans a b c)).impE (p1.andI p2)

private def pNormMono (a b : KTm) (p : KProof) : KProof :=
  (.ax (.s5NormMono a b)).impE p

private def pSubEqL (rhs : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift rhs)) pEq pSub

private def pSubEqR (lhs : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (ktmShift lhs) (.var 0)) pEq pSub

private def pLeSuccK (h : KProof) : Nat → KTm → KProof
  | 0, a => pSubRefl tyN1 a
  | k + 1, a => pLeTrans a (pSuccN k a) (pSuccN (k + 1) a) (pLeSuccK h k a) (pLeSucc h (pSuccN k a))

private def pSuccLeK (h : KProof) : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, p => p
  | k + 1, a, b, p => pSuccLe h (pSuccN k a) (pSuccN k b) (pSuccLeK h k a b p)

private def pAddSuccLAll (wrap : KTm → KTm) (k : Nat) (a b : KTm) : KProof :=
  let rec go : Nat → (KTm → KTm) → List KProof
    | 0, _ => []
    | m + 1, w =>
      mkCong tyN1 (w (.var 0)) _ (.ax (.n1AddSucc (pSuccN m a) b)) :: go m (fun x => w (ktmSucc x))
  pEqChain tyN1 (wrap ((pSuccN k a).add b)) (go k wrap)

private def pAddSuccRAll (h : KProof) (wrap : KTm → KTm) (k : Nat) (a b : KTm) : KProof :=
  let rec go : Nat → (KTm → KTm) → List KProof
    | 0, _ => []
    | m + 1, w =>
      mkCong tyN1 (w (.var 0)) _ (pAddSuccR h a (pSuccN m b)) :: go m (fun x => w (ktmSucc x))
  pEqChain tyN1 (wrap (a.add (pSuccN k b))) (go k wrap)

-- ============================================================================
-- Norm helpers
-- ============================================================================

private def pNormFF : KProof :=
  pEqChain tyN1 ktmFF.norm
    [ .ax (.n2Inl .one .unit)
    , mkCong tyN1 (ktmSucc (.var 0)) _ (.ax .n2Unit) ]

private def pNormTT : KProof :=
  pEqChain tyN1 ktmTT.norm
    [ .ax (.n2Inr .one .unit)
    , mkCong tyN1 (ktmSucc (.var 0)) _ (.ax .n2Unit) ]

private def pTwoNorm (h : KTm) : KProof :=
  mkTwoCases h (.eq tyN1 (.var 0).norm (pSuccN 2 ktmZeroN1)) pNormFF pNormTT

private def pNormNil : KProof :=
  pEqChain tyN1 (ktmNil tyTwo).norm
    [ .ax (.n2In (fList tyTwo) (.inl .one (.prod tyTwo tyW2) .unit))
    , mkCong tyN1 (ktmSucc (.var 0)) _ (.ax (.n2Inl (.prod tyTwo tyW2) .unit))
    , mkCong tyN1 (pSuccN 2 (.var 0)) _ (.ax .n2Unit) ]

private def pNormZero : KProof :=
  pEqChain tyN1 ktmZeroN1.norm
    [ .ax (.n2In fN1 (.inl .one tyN1 .unit))
    , mkCong tyN1 (ktmSucc (.var 0)) _ (.ax (.n2Inl tyN1 .unit))
    , mkCong tyN1 (pSuccN 2 (.var 0)) _ (.ax .n2Unit) ]

private def pNormSucc (k : KTm) : KProof :=
  pEqChain tyN1 (ktmSucc k).norm
    [ .ax (.n2In fN1 (.inr .one tyN1 k))
    , mkCong tyN1 (ktmSucc (.var 0)) _ (.ax (.n2Inr .one k)) ]

private def pNormCons (a b : KTm) : KProof :=
  pEqChain tyN1 (ktmCons tyTwo a b).norm
    [ .ax (.n2In (fList tyTwo) (.inr .one (.prod tyTwo tyW2) (.pair a b)))
    , mkCong tyN1 (ktmSucc (.var 0)) _ (.ax (.n2Inr .one (.pair a b)))
    , mkCong tyN1 (pSuccN 2 (.var 0)) _ (.ax (.n2Pair a b)) ]

private def pConsTwoNorm (h t : KTm) : KProof :=
  pEqChain tyN1 (ktmCons tyTwo h t).norm
    [ pNormCons h t
    , mkCong tyN1 (pSuccN 3 ((.var 0).add (ktmShift t.norm))) h.norm (pTwoNorm h)
    , pAddSuccLAll (pSuccN 3) 2 ktmZeroN1 t.norm
    , mkCong tyN1 (pSuccN 5 (.var 0)) _ (.ax (.n1AddZero t.norm)) ]

private def pPairConsTwoNorm (hN1 : KProof) (h t : KTm) : KProof :=
  pEqChain tyN1 ((ktmCons tyTwo h t).pair (ktmCons tyTwo h t)).norm
    [ .ax (.n2Pair (ktmCons tyTwo h t) (ktmCons tyTwo h t))
    , mkCong tyN1 (ktmSucc ((.var 0).add (ktmShift (ktmCons tyTwo h t).norm))) _ (pConsTwoNorm h t)
    , mkCong tyN1 (ktmSucc ((ktmShift (pSuccN 5 t.norm)).add (.var 0))) _ (pConsTwoNorm h t)
    , pAddSuccLAll ktmSucc 5 t.norm (pSuccN 5 t.norm)
    , pAddSuccRAll hN1 (pSuccN 6) 5 t.norm t.norm
    , mkCong tyN1 (pSuccN 10 (.var 0)) _ (mkEqSym tyN1 (t.pair t).norm (.ax (.n2Pair t t))) ]

private def pTriplePairSuccNorm (hN1 : KProof) (k : KTm) : KProof :=
  let sk := ktmSucc k
  let base := ((k.pair k).pair k).norm
  pEqChain tyN1 ((sk.pair sk).pair sk).norm
    [ .ax (.n2Pair (sk.pair sk) sk)
    , mkCong tyN1 (ktmSucc ((.var 0).add (ktmShift sk.norm))) _ (.ax (.n2Pair sk sk))
    , mkCong tyN1 (ktmSucc ((ktmSucc ((.var 0).add (ktmShift sk.norm))).add (ktmShift sk.norm))) _ (pNormSucc k)
    , mkCong tyN1 (ktmSucc ((ktmSucc ((ktmShift (pSuccN 2 k.norm)).add (.var 0))).add (ktmShift sk.norm))) _ (pNormSucc k)
    , mkCong tyN1 (ktmSucc ((ktmSucc ((ktmShift (pSuccN 2 k.norm)).add (ktmShift (pSuccN 2 k.norm)))).add (.var 0))) _ (pNormSucc k)
    , pAddSuccLAll (fun x => ktmSucc ((ktmSucc x).add (ktmShift (pSuccN 2 k.norm)))) 2 k.norm (pSuccN 2 k.norm)
    , pAddSuccRAll hN1 (fun x => ktmSucc ((pSuccN 3 x).add (ktmShift (pSuccN 2 k.norm)))) 2 k.norm k.norm
    , pAddSuccLAll ktmSucc 5 (k.norm.add k.norm) (pSuccN 2 k.norm)
    , pAddSuccRAll hN1 (pSuccN 6) 2 (k.norm.add k.norm) k.norm
    , mkCong tyN1 (pSuccN 6 (ktmSucc ((.var 0).add (ktmShift k.norm)))) _ (mkEqSym tyN1 (k.pair k).norm (.ax (.n2Pair k k)))
    , mkCong tyN1 (pSuccN 6 (.var 0)) _ (mkEqSym tyN1 base (.ax (.n2Pair (k.pair k) k))) ]

-- ============================================================================
-- List tail substructure norm lemma: t.norm <= (cons h t).norm
-- ============================================================================

private def pTailNormLeCons (h t : KTm) : KProof :=
  let prodTy := tyTwo.prod tyW2
  let inrP := KTm.inr .one prodTy (h.pair t)
  let s2Ax := KProof.ax (.s2 t h t)
  let tSubPair := s2Ax.andE2.impE (.orI2 (.bot.or (.sub tyW2 tyTwo t h)) (pSubRefl tyW2 t))
  let s3rAx := KProof.ax (.s3R .one t (h.pair t))
  let tSubInr := s3rAx.andE2.impE (.orI2 .bot tSubPair)
  let s4Ax := KProof.ax (.s4 (fList tyTwo) t inrP)
  let tSubCons := s4Ax.andE2.impE (.orI2 .bot tSubInr)
  pNormMono t (ktmCons tyTwo h t) tSubCons

-- ============================================================================
-- Map & I1 step simplification helpers
-- ============================================================================

private def pMapTyTwoId (alphas : List Ty) (bs : List KTm) (h : KTm) : KProof :=
  let pFF := pEqChain tyTwo (KTm.map tyTwo alphas ktmFF bs)
    [ .ax (.d5SumL .one .one alphas bs .unit)
    , mkCong tyTwo (.inl .one .one (.var 0)) _ (.ax (.d5One alphas bs)) ]
  let pTT := pEqChain tyTwo (KTm.map tyTwo alphas ktmTT bs)
    [ .ax (.d5SumR .one .one alphas bs .unit)
    , mkCong tyTwo (.inr .one .one (.var 0)) _ (.ax (.d5One alphas bs)) ]
  mkTwoCases h (.eq tyTwo (KTm.map tyTwo alphas (.var 0) bs) (.var 0)) pFF pTT

private def pListCandNilFromBranches (step nilBr consBr b : KTm) : KProof :=
  let fLst := fList tyTwo
  let prodTy := tyTwo.prod tyW2
  let iterBr := KTm.iter fLst tyW2 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let inlU := KTm.inl .one prodTy .unit
  let pMapped := pEqChain (unfoldMu fLst) (KTm.map fLst [tyW2] inlU [iterBr])
    [ .ax (.d5SumL .one (.prod tyTwo (.var 0)) [tyW2] [iterBr] .unit)
    , mkCong (unfoldMu fLst) (.inl .one prodTy (.var 0)) _ (.ax (.d5One [tyW2] [iterBr])) ]
  pEqChain tyW2 (iterStepCand fLst tyW2 inlU step b)
    [ mkCong tyW2 step _ pMapped
    , .ax (.d3BetaL prodTy .unit nilBr consBr) ]

private def pListCandConsFromBranches (step nilBr consBr h t b : KTm) : KProof :=
  let fLst := fList tyTwo
  let prodTy := tyTwo.prod tyW2
  let iterBr := KTm.iter fLst tyW2 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let recTm := KTm.iter fLst tyW2 t step b
  let inrP := KTm.inr .one prodTy (h.pair t)
  let pProd := pEqChain prodTy (KTm.map (.prod tyTwo (.var 0)) [tyW2] (h.pair t) [iterBr])
    [ .ax (.d5Prod tyTwo (.var 0) [tyW2] [iterBr] h t)
    , mkCong prodTy ((.var 0).pair (ktmShift (KTm.map (.var 0) [tyW2] t [iterBr]))) _ (pMapTyTwoId [tyW2] [iterBr] h)
    , mkCong prodTy ((ktmShift h).pair (.var 0)) _ (.ax (.d5Var [tyW2] [iterBr] 0 t)) ]
  let pMapped := pEqChain (unfoldMu fLst) (KTm.map fLst [tyW2] inrP [iterBr])
    [ .ax (.d5SumR .one (.prod tyTwo (.var 0)) [tyW2] [iterBr] (h.pair t))
    , mkCong (unfoldMu fLst) (.inr .one prodTy (.var 0)) _ pProd ]
  pEqChain tyW2 (iterStepCand fLst tyW2 inrP step b)
    [ mkCong tyW2 step _ pMapped
    , .ax (.d3BetaR .one (h.pair recTm) nilBr consBr) ]

private def pN1CandZeroFromBranches (step zeroBr succBr b : KTm) : KProof :=
  let iterBr := KTm.iter fN1 tyW2 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let inlU := KTm.inl .one tyN1 .unit
  let pMapped := pEqChain (unfoldMu fN1) (KTm.map fN1 [tyN1] inlU [iterBr])
    [ .ax (.d5SumL .one (.var 0) [tyN1] [iterBr] .unit)
    , mkCong (unfoldMu fN1) (.inl .one tyW2 (.var 0)) _ (.ax (.d5One [tyN1] [iterBr])) ]
  pEqChain tyW2 (iterStepCand fN1 tyW2 inlU step b)
    [ mkCong tyW2 step _ pMapped
    , .ax (.d3BetaL tyW2 .unit zeroBr succBr) ]

private def pN1CandSuccFromBranches (step zeroBr succBr k b : KTm) : KProof :=
  let iterBr := KTm.iter fN1 tyW2 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let recTm := KTm.iter fN1 tyW2 k step b
  let inrK := KTm.inr .one tyN1 k
  let pMapped := pEqChain (unfoldMu fN1) (KTm.map fN1 [tyN1] inrK [iterBr])
    [ .ax (.d5SumR .one (.var 0) [tyN1] [iterBr] k)
    , mkCong (unfoldMu fN1) (.inr .one tyW2 (.var 0)) _ (.ax (.d5Var [tyN1] [iterBr] 0 k)) ]
  pEqChain tyW2 (iterStepCand fN1 tyW2 inrK step b)
    [ mkCong tyW2 step _ pMapped
    , .ax (.d3BetaR .one recTm zeroBr succBr) ]

-- ============================================================================
-- Stage-specific cand normalizers
-- ============================================================================

private def pNegCandNil (b : KTm) : KProof :=
  pListCandNilFromBranches negStep (ktmNil tyTwo)
    (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0))) b

private def pNegCandCons (h t b : KTm) : KProof :=
  let recTm := KTm.iter (fList tyTwo) tyW2 t negStep b
  let pBeta := pListCandConsFromBranches negStep (ktmNil tyTwo)
    (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0))) h t b
  pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep b)
    [ pBeta
    , mkCong tyW2 (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (ktmShift ((h.pair recTm).snd))) _ (.ax (.d2Fst h recTm))
    , mkCong tyW2 (ktmCons tyTwo (.case (ktmShift h) ktmTT ktmFF) (.var 0)) _ (.ax (.d2Snd h recTm)) ]

private def pDupCandNil (b : KTm) : KProof :=
  pListCandNilFromBranches dupStep (ktmNil tyTwo)
    (ktmCons tyTwo (.fst (.var 0)) (ktmCons tyTwo (.fst (.var 0)) (.snd (.var 0)))) b

private def pDupCandCons (h t b : KTm) : KProof :=
  let recTm := KTm.iter (fList tyTwo) tyW2 t dupStep b
  let pBeta := pListCandConsFromBranches dupStep (ktmNil tyTwo)
    (ktmCons tyTwo (.fst (.var 0)) (ktmCons tyTwo (.fst (.var 0)) (.snd (.var 0)))) h t b
  pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) dupStep b)
    [ pBeta
    , mkCong tyW2 (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (ktmShift ((h.pair recTm).snd)))) _ (.ax (.d2Fst h recTm))
    , mkCong tyW2 (ktmCons tyTwo (ktmShift h) (ktmCons tyTwo (ktmShift h) (.var 0))) _ (.ax (.d2Snd h recTm)) ]

private def pFalseRunCandZero (b : KTm) : KProof :=
  pN1CandZeroFromBranches falseRunStep (ktmNil tyTwo) (ktmCons tyTwo ktmFF (.var 0)) b

private def pFalseRunCandSucc (k b : KTm) : KProof :=
  pN1CandSuccFromBranches falseRunStep (ktmNil tyTwo) (ktmCons tyTwo ktmFF (.var 0)) k b

private def pKeepTTCandNil (b : KTm) : KProof :=
  pListCandNilFromBranches keepTTStep (ktmNil tyTwo)
    (.case (.fst (.var 0)) (.snd (.var 1)) (ktmCons tyTwo ktmTT (.snd (.var 1)))) b

private def pKeepTTCandCons (h t b : KTm) : KProof :=
  let recTm := KTm.iter (fList tyTwo) tyW2 t keepTTStep b
  let pBeta := pListCandConsFromBranches keepTTStep (ktmNil tyTwo)
    (.case (.fst (.var 0)) (.snd (.var 1)) (ktmCons tyTwo ktmTT (.snd (.var 1)))) h t b
  let h2 := ktmShift (ktmShift h)
  let r2 := ktmShift (ktmShift recTm)
  let pCaseFst := pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) keepTTStep b)
    [ pBeta
    , mkCong tyW2 (.case (.var 0) (.snd (.pair h2 r2)) (ktmCons tyTwo ktmTT (.snd (.pair h2 r2)))) _ (.ax (.d2Fst h recTm)) ]
  let pFF := pEqChain tyW2 (.case ktmFF (.snd (.pair ktmFF (ktmShift recTm)))
        (ktmCons tyTwo ktmTT (.snd (.pair ktmFF (ktmShift recTm)))))
    [ .ax (.d3BetaL .one .unit (.snd (.pair ktmFF (ktmShift recTm)))
        (ktmCons tyTwo ktmTT (.snd (.pair ktmFF (ktmShift recTm)))))
    , .ax (.d2Snd ktmFF recTm) ]
  let pTT := pEqChain tyW2 (.case ktmTT (.snd (.pair ktmTT (ktmShift recTm)))
        (ktmCons tyTwo ktmTT (.snd (.pair ktmTT (ktmShift recTm)))))
    [ .ax (.d3BetaR .one .unit (.snd (.pair ktmTT (ktmShift recTm)))
        (ktmCons tyTwo ktmTT (.snd (.pair ktmTT (ktmShift recTm)))))
    , mkCong tyW2 (ktmCons tyTwo ktmTT (.var 0)) _ (.ax (.d2Snd ktmTT recTm)) ]
  let pTarget := mkTwoCases h
    (.eq tyW2 (.case (.var 0) (.snd (.pair (ktmShift (.var 0)) r2))
        (ktmCons tyTwo ktmTT (.snd (.pair (ktmShift (.var 0)) r2))))
      (.case (.var 0) (ktmShift recTm) (ktmCons tyTwo ktmTT (ktmShift recTm))))
    (pEqChain tyW2 _ [pFF, mkEqSym tyW2 _ (.ax (.d3BetaL .one .unit (ktmShift recTm) (ktmCons tyTwo ktmTT (ktmShift recTm))))])
    (pEqChain tyW2 _ [pTT, mkEqSym tyW2 _ (.ax (.d3BetaR .one .unit (ktmShift recTm) (ktmCons tyTwo ktmTT (ktmShift recTm))))])
  pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) keepTTStep b)
    [ pCaseFst, pTarget ]

private def pCaseBitNorm (h : KTm) : KProof :=
  let pFF := pEqChain tyN1 (KTm.case ktmFF ktmTT ktmFF).norm
    [ mkCong tyN1 (.var 0).norm _ (.ax (.d3BetaL .one .unit ktmTT ktmFF))
    , pNormTT
    , mkEqSym tyN1 ktmFF.norm pNormFF ]
  let pTT := pEqChain tyN1 (KTm.case ktmTT ktmTT ktmFF).norm
    [ mkCong tyN1 (.var 0).norm _ (.ax (.d3BetaR .one .unit ktmTT ktmFF))
    , pNormFF
    , mkEqSym tyN1 ktmTT.norm pNormTT ]
  mkTwoCases h (.eq tyN1 (KTm.case (.var 0) ktmTT ktmFF).norm (.var 0).norm) pFF pTT

-- ============================================================================
-- Module entries (with KProof.lemma chaining)
-- ============================================================================

-- Entry 0: n1_le_add_r : [tyN1, tyN1] |- H_n1_fm -> v0 <= v0 + v1
private def e0_le_add_r : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let phi := KFm.sub tyN1 tyN1 (KTm.var 1) ((KTm.var 1).add (.var 0))
  let pBase :=
    let h := KProof.hyp 0
    pSubEqR a (mkEqSym tyN1 (a.add ktmZeroN1) (pAddZeroR h a)) (pSubRefl tyN1 a)
  let pStep :=
    let k := KTm.var 0
    let aS := KTm.var 1
    let ih := KProof.hyp 0
    let h := KProof.hyp 1
    let pLeS := pLeTrans aS (aS.add k) (ktmSucc (aS.add k)) ih (pLeSucc h (aS.add k))
    pSubEqR aS (mkEqSym tyN1 (aS.add (ktmSucc k)) (pAddSuccR h aS k)) pLeS
  let prf := KProof.impI H_n1_fm ((mkN1Ind b phi pBase pStep).getD .topI)
  ⟨[tyN1, tyN1], H_n1_fm.imp (.sub tyN1 tyN1 a (a.add b)), some .muIPV, prf⟩

-- Entry 1: neg_bits_nil : [] |- neg_bits (nil) = nil
private def e1_neg_bits_nil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let pCand := pNegCandNil nilTm
  let pBnd := pSubEqL nilTm.norm (mkCong tyN1 (.var 0).norm _ pCand) (pSubRefl tyN1 nilTm.norm)
  let pI1 := (KProof.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) negStep nilTm)).impE pBnd
  let prf := pEqChain tyW2 (neg_bits nilTm) [pI1, pCand]
  ⟨[], .eq tyW2 (neg_bits nilTm) nilTm, some .muIPV, prf⟩

-- Entry 2: neg_bits_bnd_indep : [tyW2, tyW2, tyW2] |- ...
private def e2_neg_bnd_indep : KThmEntry :=
  let v := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x negStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    ((.sub tyN1 tyN1 x.norm c1.norm).and (.sub tyN1 tyN1 x.norm c2.norm)).imp
      ((.eq tyW2 (it x c1) (it x c2)).and (.eq tyN1 (it x c1).norm x.norm))
  let phi := mkPhi (.var 0) (.var 2) (.var 3)
  let pNil :=
    let g := KProof.hyp 0
    let nilTm := ktmNil tyTwo
    let c1 := pNegCandNil b1
    let c2 := pNegCandNil b2
    let le1 := pSubEqL b1.norm (mkCong tyN1 (.var 0).norm _ c1) g.andE1
    let le2 := pSubEqL b2.norm (mkCong tyN1 (.var 0).norm _ c2) g.andE2
    let u1 := pEqChain tyW2 (it nilTm b1) [(.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) negStep b1)).impE le1, c1]
    let u2 := pEqChain tyW2 (it nilTm b2) [(.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) negStep b2)).impE le2, c2]
    let eq12 := pEqChain tyW2 (it nilTm b1) [u1, mkEqSym tyW2 (it nilTm b2) u2]
    let eqN := mkCong tyN1 (.var 0).norm _ u1
    KProof.impI ((.sub tyN1 tyN1 nilTm.norm b1.norm).and (.sub tyN1 tyN1 nilTm.norm b2.norm)) (eq12.andI eqN)
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1 := KTm.var 3
    let c2 := KTm.var 4
    let ct := ktmCons tyTwo h t
    let ant := KProof.hyp 0
    let ih := KProof.hyp 1
    let tLeCt := pTailNormLeCons h t
    let ihRes := ih.impE ((pLeTrans t.norm ct.norm c1.norm tLeCt ant.andE1).andI (pLeTrans t.norm ct.norm c2.norm tLeCt ant.andE2))
    let eqRec := ihRes.andE1
    let normRec1 := ihRes.andE2
    let cand1 := iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep c1
    let cand2 := iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep c2
    let pc1 := pNegCandCons h t c1
    let pc2 := pNegCandCons h t c2
    let pCandNorm1 := pEqChain tyN1 cand1.norm
      [ mkCong tyN1 (.var 0).norm _ pc1
      , pNormCons (.case h ktmTT ktmFF) (it t c1)
      , mkCong tyN1 (pSuccN 3 ((.var 0).add (ktmShift (it t c1).norm))) _ (pCaseBitNorm h)
      , mkCong tyN1 (pSuccN 3 ((ktmShift h.norm).add (.var 0))) _ normRec1
      , mkEqSym tyN1 ct.norm (pNormCons h t) ]
    let normRec2 := pEqChain tyN1 (it t c2).norm [mkCong tyN1 (.var 0).norm _ (mkEqSym tyW2 (it t c1) eqRec), normRec1]
    let pCandNorm2 := pEqChain tyN1 cand2.norm
      [ mkCong tyN1 (.var 0).norm _ pc2
      , pNormCons (.case h ktmTT ktmFF) (it t c2)
      , mkCong tyN1 (pSuccN 3 ((.var 0).add (ktmShift (it t c2).norm))) _ (pCaseBitNorm h)
      , mkCong tyN1 (pSuccN 3 ((ktmShift h.norm).add (.var 0))) _ normRec2
      , mkEqSym tyN1 ct.norm (pNormCons h t) ]
    let le1 := pSubEqL c1.norm (mkEqSym tyN1 cand1.norm pCandNorm1) ant.andE1
    let le2 := pSubEqL c2.norm (mkEqSym tyN1 cand2.norm pCandNorm2) ant.andE2
    let u1 := pEqChain tyW2 (it ct c1) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep c1)).impE le1, pc1]
    let u2 := pEqChain tyW2 (it ct c2) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep c2)).impE le2, pc2]
    let eq12 := pEqChain tyW2 (it ct c1)
      [ u1
      , mkCong tyW2 (ktmCons tyTwo (.case (ktmShift h) ktmTT ktmFF) (.var 0)) _ eqRec
      , mkEqSym tyW2 (it ct c2) u2 ]
    let eqN := pEqChain tyN1 (it ct c1).norm
      [ mkCong tyN1 (.var 0).norm _ ((.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep c1)).impE le1)
      , pCandNorm1 ]
    KProof.impI ((.sub tyN1 tyN1 ct.norm c1.norm).and (.sub tyN1 tyN1 ct.norm c2.norm)) (eq12.andI eqN)
  ⟨[tyW2, tyW2, tyW2], mkPhi v b1 b2, some .muIPV, (mkListInd tyTwo v phi pNil pCons).getD .topI⟩

-- Entry 3: neg_bits_cons : [tyTwo, tyW2] |- neg_bits (cons v0 v1) = cons (.case v0 TT FF) (neg_bits v1)
private def e3_neg_bits_cons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let ct := ktmCons tyTwo h t
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x negStep b
  let lem := (KProof.lemma 2 [t, ct, t]).impE ((pTailNormLeCons h t).andI (pSubRefl tyN1 t.norm))
  let eqRec := lem.andE1
  let normRec := lem.andE2
  let cand := iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep ct
  let pc := pNegCandCons h t ct
  let pCandNorm := pEqChain tyN1 cand.norm
    [ mkCong tyN1 (.var 0).norm _ pc
    , pNormCons (.case h ktmTT ktmFF) (it t ct)
    , mkCong tyN1 (pSuccN 3 ((.var 0).add (ktmShift (it t ct).norm))) _ (pCaseBitNorm h)
    , mkCong tyN1 (pSuccN 3 ((ktmShift h.norm).add (.var 0))) _ normRec
    , mkEqSym tyN1 ct.norm (pNormCons h t) ]
  let le := pSubEqL ct.norm (mkEqSym tyN1 cand.norm pCandNorm) (pSubRefl tyN1 ct.norm)
  let prf := pEqChain tyW2 (neg_bits ct)
    [ (.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (h.pair t)) negStep ct)).impE le
    , pc
    , mkCong tyW2 (ktmCons tyTwo (.case (ktmShift h) ktmTT ktmFF) (.var 0)) _ eqRec ]
  ⟨[tyTwo, tyW2], .eq tyW2 (neg_bits ct) (ktmCons tyTwo (.case h ktmTT ktmFF) (neg_bits t)), some .muIPV, prf⟩

-- Entry 4: dup_bits_nil : [] |- H_n1_fm -> dup_bits nil = nil
private def e4_dup_bits_nil : KThmEntry :=
  let hN1 := KProof.hyp 0
  let nilTm := ktmNil tyTwo
  let pPair := pEqChain tyN1 (nilTm.pair nilTm).norm
    [ .ax (.n2Pair nilTm nilTm)
    , mkCong tyN1 (ktmSucc ((.var 0).add (ktmShift nilTm.norm))) _ pNormNil
    , pAddSuccLAll ktmSucc 3 ktmZeroN1 nilTm.norm
    , mkCong tyN1 (pSuccN 4 (.var 0)) _ (.ax (.n1AddZero nilTm.norm)) ]
  let cand := iterStepCand (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) dupStep (nilTm.pair nilTm)
  let pc := pDupCandNil (nilTm.pair nilTm)
  let pCandLe := pSubEqL (nilTm.pair nilTm).norm (mkEqSym tyN1 cand.norm (mkCong tyN1 (.var 0).norm _ pc))
    (pSubEqR nilTm.norm (mkEqSym tyN1 (nilTm.pair nilTm).norm pPair) (pLeSuccK hN1 4 nilTm.norm))
  let pI1 := (KProof.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) dupStep (nilTm.pair nilTm))).impE pCandLe
  let prf := KProof.impI H_n1_fm (pEqChain tyW2 (dup_bits nilTm) [pI1, pc])
  ⟨[], H_n1_fm.imp (.eq tyW2 (dup_bits nilTm) nilTm), some .muIPV, prf⟩

-- Entry 5: dup_bits_bnd_indep : [tyW2, tyW2.prod tyW2, tyW2.prod tyW2] |- H_n1_fm -> ...
private def e5_dup_bnd_indep : KThmEntry :=
  let bTy := tyW2.prod tyW2
  let v := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x dupStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    ((.sub tyN1 tyN1 (x.pair x).norm c1.norm).and (.sub tyN1 tyN1 (x.pair x).norm c2.norm)).imp
      ((.eq tyW2 (it x c1) (it x c2)).and (.eq tyN1 (pSuccN 4 (it x c1).norm) (x.pair x).norm))
  let phi := mkPhi (.var 0) (.var 2) (.var 3)
  let pNil :=
    let nilTm := ktmNil tyTwo
    let body :=
      let ant := KProof.hyp 0
      let hN1' := KProof.hyp 1
      let pPair := pEqChain tyN1 (nilTm.pair nilTm).norm
        [ .ax (.n2Pair nilTm nilTm)
        , mkCong tyN1 (ktmSucc ((.var 0).add (ktmShift nilTm.norm))) _ pNormNil
        , pAddSuccLAll ktmSucc 3 ktmZeroN1 nilTm.norm
        , mkCong tyN1 (pSuccN 4 (.var 0)) _ (.ax (.n1AddZero nilTm.norm)) ]
      let c1 := pDupCandNil b1
      let c2 := pDupCandNil b2
      let pBase1 := pSubEqL (nilTm.pair nilTm).norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ c1))
        (pSubEqR nilTm.norm (mkEqSym tyN1 _ pPair) (pLeSuccK hN1' 4 nilTm.norm))
      let pBase2 := pSubEqL (nilTm.pair nilTm).norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ c2))
        (pSubEqR nilTm.norm (mkEqSym tyN1 _ pPair) (pLeSuccK hN1' 4 nilTm.norm))
      let le1 := pLeTrans _ (nilTm.pair nilTm).norm b1.norm pBase1 ant.andE1
      let le2 := pLeTrans _ (nilTm.pair nilTm).norm b2.norm pBase2 ant.andE2
      let u1 := pEqChain tyW2 (it nilTm b1) [(.ax (.i1 (fList tyTwo) tyW2 (.inl .one bTy .unit) dupStep b1)).impE le1, c1]
      let u2 := pEqChain tyW2 (it nilTm b2) [(.ax (.i1 (fList tyTwo) tyW2 (.inl .one bTy .unit) dupStep b2)).impE le2, c2]
      let eq12 := pEqChain tyW2 (it nilTm b1) [u1, mkEqSym tyW2 (it nilTm b2) u2]
      let eqN := pEqChain tyN1 (pSuccN 4 (it nilTm b1).norm)
        [ mkCong tyN1 (pSuccN 4 (.var 0).norm) _ u1
        , mkEqSym tyN1 (nilTm.pair nilTm).norm pPair ]
      eq12.andI eqN
    KProof.impI ((.sub tyN1 tyN1 (nilTm.pair nilTm).norm b1.norm).and (.sub tyN1 tyN1 (nilTm.pair nilTm).norm b2.norm)) body
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1 := KTm.var 3
    let c2 := KTm.var 4
    let ct := ktmCons tyTwo h t
    let body :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let hN1 := KProof.hyp 2
      let pPairEq := pPairConsTwoNorm hN1 h t
      let pPairLe := pSubEqR (t.pair t).norm (mkEqSym tyN1 _ pPairEq) (pLeSuccK hN1 10 (t.pair t).norm)
      let ihRes := ih.impE ((pLeTrans (t.pair t).norm (ct.pair ct).norm c1.norm pPairLe ant.andE1).andI
        (pLeTrans (t.pair t).norm (ct.pair ct).norm c2.norm pPairLe ant.andE2))
      let eqRec := ihRes.andE1
      let normRec1 := ihRes.andE2
      let normRec2 := pEqChain tyN1 (pSuccN 4 (it t c2).norm)
        [ mkCong tyN1 (pSuccN 4 (.var 0).norm) _ (mkEqSym tyW2 (it t c1) eqRec)
        , normRec1 ]
      let mkCandProof (ci : KTm) (normRecI : KProof) : KProof × KProof :=
        let recI := it t ci
        let candI := iterStepCand (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep ci
        let pcI := pDupCandCons h t ci
        let pCandNormI := pEqChain tyN1 candI.norm
          [ mkCong tyN1 (.var 0).norm _ pcI
          , pConsTwoNorm h (ktmCons tyTwo h recI)
          , mkCong tyN1 (pSuccN 5 (.var 0)) _ (pConsTwoNorm h recI) ]
        let pSucc4Cand := pEqChain tyN1 (pSuccN 4 candI.norm)
          [ mkCong tyN1 (pSuccN 4 (.var 0)) _ pCandNormI
          , mkCong tyN1 (pSuccN 10 (.var 0)) _ normRecI
          , mkEqSym tyN1 _ pPairEq ]
        let pCandLe := pSubEqL (ct.pair ct).norm (mkEqSym tyN1 _ pSucc4Cand) (pLeSuccK hN1 4 candI.norm)
        (pcI, pCandLe)
      let (pc1, pCandLe1) := mkCandProof c1 normRec1
      let (pc2, pCandLe2) := mkCandProof c2 normRec2
      let le1 := pLeTrans _ (ct.pair ct).norm c1.norm pCandLe1 ant.andE1
      let le2 := pLeTrans _ (ct.pair ct).norm c2.norm pCandLe2 ant.andE2
      let u1 := pEqChain tyW2 (it ct c1) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep c1)).impE le1, pc1]
      let u2 := pEqChain tyW2 (it ct c2) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep c2)).impE le2, pc2]
      let eq12 := pEqChain tyW2 (it ct c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo (ktmShift h) (ktmCons tyTwo (ktmShift h) (.var 0))) _ eqRec
        , mkEqSym tyW2 (it ct c2) u2 ]
      let cand1 := iterStepCand (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep c1
      let pCand1Eq := pEqChain tyN1 (pSuccN 4 cand1.norm)
        [ mkCong tyN1 (pSuccN 4 (.var 0)) _ (pEqChain tyN1 cand1.norm
            [ mkCong tyN1 (.var 0).norm _ pc1
            , pConsTwoNorm h (ktmCons tyTwo h (it t c1))
            , mkCong tyN1 (pSuccN 5 (.var 0)) _ (pConsTwoNorm h (it t c1)) ])
        , mkCong tyN1 (pSuccN 10 (.var 0)) _ normRec1
        , mkEqSym tyN1 _ pPairEq ]
      let eqN := pEqChain tyN1 (pSuccN 4 (it ct c1).norm)
        [ mkCong tyN1 (pSuccN 4 (.var 0).norm) _ ((.ax (.i1 (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep c1)).impE le1)
        , pCand1Eq ]
      eq12.andI eqN
    KProof.impI ((.sub tyN1 tyN1 (ct.pair ct).norm c1.norm).and (.sub tyN1 tyN1 (ct.pair ct).norm c2.norm)) body
  ⟨[tyW2, bTy, bTy], H_n1_fm.imp (mkPhi v b1 b2), some .muIPV, KProof.impI H_n1_fm ((mkListInd tyTwo v phi pNil pCons).getD .topI)⟩

-- Entry 6: dup_bits_cons : [tyTwo, tyW2] |- H_n1_fm -> dup_bits (cons v0 v1) = cons v0 (cons v0 (dup_bits v1))
private def e6_dup_bits_cons : KThmEntry :=
  let hN1 := KProof.hyp 0
  let h := KTm.var 0
  let t := KTm.var 1
  let ct := ktmCons tyTwo h t
  let bTy := tyW2.prod tyW2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x dupStep b
  let pPairEq := pPairConsTwoNorm hN1 h t
  let pPairLe := pSubEqR (t.pair t).norm (mkEqSym tyN1 _ pPairEq) (pLeSuccK hN1 10 (t.pair t).norm)
  let lem := ((KProof.lemma 5 [t, ct.pair ct, t.pair t]).impE hN1).impE (pPairLe.andI (pSubRefl tyN1 (t.pair t).norm))
  let eqRec := lem.andE1
  let normRec := lem.andE2
  let cand := iterStepCand (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep (ct.pair ct)
  let pc := pDupCandCons h t (ct.pair ct)
  let pCandNorm := pEqChain tyN1 cand.norm
    [ mkCong tyN1 (.var 0).norm _ pc
    , pConsTwoNorm h (ktmCons tyTwo h (it t (ct.pair ct)))
    , mkCong tyN1 (pSuccN 5 (.var 0)) _ (pConsTwoNorm h (it t (ct.pair ct))) ]
  let pSucc4Cand := pEqChain tyN1 (pSuccN 4 cand.norm)
    [ mkCong tyN1 (pSuccN 4 (.var 0)) _ pCandNorm
    , mkCong tyN1 (pSuccN 10 (.var 0)) _ normRec
    , mkEqSym tyN1 _ pPairEq ]
  let pLe := pSubEqL (ct.pair ct).norm (mkEqSym tyN1 _ pSucc4Cand) (pLeSuccK hN1 4 cand.norm)
  let prf := pEqChain tyW2 (dup_bits ct)
    [ (.ax (.i1 (fList tyTwo) tyW2 (.inr .one bTy (h.pair t)) dupStep (ct.pair ct))).impE pLe
    , pc
    , mkCong tyW2 (ktmCons tyTwo (ktmShift h) (ktmCons tyTwo (ktmShift h) (.var 0))) _ eqRec ]
  ⟨[tyTwo, tyW2], H_n1_fm.imp (.eq tyW2 (dup_bits ct) (ktmCons tyTwo h (ktmCons tyTwo h (dup_bits t)))), some .muIPV, KProof.impI H_n1_fm prf⟩

-- Entry 7: false_run_zero : [] |- H_n1_fm -> false_run zero = nil
private def e7_false_run_zero : KThmEntry :=
  let hN1 := KProof.hyp 0
  let nilTm := ktmNil tyTwo
  let b0 := (ktmZeroN1.pair ktmZeroN1).pair ktmZeroN1
  let pB0 := pEqChain tyN1 b0.norm
    [ .ax (.n2Pair (ktmZeroN1.pair ktmZeroN1) ktmZeroN1)
    , mkCong tyN1 (ktmSucc ((.var 0).add (ktmShift ktmZeroN1.norm))) _ (.ax (.n2Pair ktmZeroN1 ktmZeroN1))
    , mkCong tyN1 (ktmSucc ((ktmSucc ((.var 0).add (ktmShift ktmZeroN1.norm))).add (ktmShift ktmZeroN1.norm))) _ pNormZero
    , mkCong tyN1 (ktmSucc ((ktmSucc ((pSuccN 3 ktmZeroN1).add (.var 0))).add (ktmShift ktmZeroN1.norm))) _ pNormZero
    , mkCong tyN1 (ktmSucc ((ktmSucc ((pSuccN 3 ktmZeroN1).add (pSuccN 3 ktmZeroN1))).add (.var 0))) _ pNormZero
    , pAddSuccLAll (fun x => ktmSucc ((ktmSucc x).add (pSuccN 3 ktmZeroN1))) 3 ktmZeroN1 (pSuccN 3 ktmZeroN1)
    , mkCong tyN1 (ktmSucc ((pSuccN 4 (.var 0)).add (pSuccN 3 ktmZeroN1))) _ (.ax (.n1AddZero (pSuccN 3 ktmZeroN1)))
    , pAddSuccLAll ktmSucc 7 ktmZeroN1 (pSuccN 3 ktmZeroN1)
    , mkCong tyN1 (pSuccN 8 (.var 0)) _ (.ax (.n1AddZero (pSuccN 3 ktmZeroN1)))
    , mkCong tyN1 (pSuccN 8 (.var 0)) _ (mkEqSym tyN1 nilTm.norm pNormNil) ]
  let cand := iterStepCand fN1 tyW2 (.inl .one tyN1 .unit) falseRunStep b0
  let pc := pFalseRunCandZero b0
  let pLe := pSubEqL b0.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ pc))
    (pSubEqR nilTm.norm (mkEqSym tyN1 _ pB0) (pLeSuccK hN1 8 nilTm.norm))
  let pI1 := (KProof.ax (.i1 fN1 tyW2 (.inl .one tyN1 .unit) falseRunStep b0)).impE pLe
  ⟨[], H_n1_fm.imp (.eq tyW2 (false_run ktmZeroN1) nilTm), some .muIPV, KProof.impI H_n1_fm (pEqChain tyW2 (false_run ktmZeroN1) [pI1, pc])⟩

-- Entry 8: false_run_bnd_indep : [tyN1, bTy, bTy] |- H_n1_fm -> ...
private def e8_false_run_bnd_indep : KThmEntry :=
  let bTy := (tyN1.prod tyN1).prod tyN1
  let bFn (x : KTm) : KTm := (x.pair x).pair x
  let it (x b : KTm) := KTm.iter fN1 tyW2 x falseRunStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    ((.sub tyN1 tyN1 (bFn x).norm c1.norm).and (.sub tyN1 tyN1 (bFn x).norm c2.norm)).imp
      ((.eq tyW2 (it x c1) (it x c2)).and (.eq tyN1 (pSuccN 8 ((it x c1).norm.add x)) (bFn x).norm))
  let phi := mkPhi (.var 0) (.var 2) (.var 3)
  let pZero :=
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    let nilTm := ktmNil tyTwo
    let b0 := bFn ktmZeroN1
    let body :=
      let ant := KProof.hyp 0
      let hN1 := KProof.hyp 1
      let pB0 := pEqChain tyN1 b0.norm
        [ .ax (.n2Pair (ktmZeroN1.pair ktmZeroN1) ktmZeroN1)
        , mkCong tyN1 (ktmSucc ((.var 0).add (ktmShift ktmZeroN1.norm))) _ (.ax (.n2Pair ktmZeroN1 ktmZeroN1))
        , mkCong tyN1 (ktmSucc ((ktmSucc ((.var 0).add (ktmShift ktmZeroN1.norm))).add (ktmShift ktmZeroN1.norm))) _ pNormZero
        , mkCong tyN1 (ktmSucc ((ktmSucc ((pSuccN 3 ktmZeroN1).add (.var 0))).add (ktmShift ktmZeroN1.norm))) _ pNormZero
        , mkCong tyN1 (ktmSucc ((ktmSucc ((pSuccN 3 ktmZeroN1).add (pSuccN 3 ktmZeroN1))).add (.var 0))) _ pNormZero
        , pAddSuccLAll (fun x => ktmSucc ((ktmSucc x).add (pSuccN 3 ktmZeroN1))) 3 ktmZeroN1 (pSuccN 3 ktmZeroN1)
        , mkCong tyN1 (ktmSucc ((pSuccN 4 (.var 0)).add (pSuccN 3 ktmZeroN1))) _ (.ax (.n1AddZero (pSuccN 3 ktmZeroN1)))
        , pAddSuccLAll ktmSucc 7 ktmZeroN1 (pSuccN 3 ktmZeroN1)
        , mkCong tyN1 (pSuccN 8 (.var 0)) _ (.ax (.n1AddZero (pSuccN 3 ktmZeroN1)))
        , mkCong tyN1 (pSuccN 8 (.var 0)) _ (mkEqSym tyN1 nilTm.norm pNormNil) ]
      let c1 := pFalseRunCandZero b1
      let c2 := pFalseRunCandZero b2
      let pNilEqB0 := pEqChain tyN1 (pSuccN 8 (nilTm.norm.add ktmZeroN1))
        [ mkCong tyN1 (pSuccN 8 (.var 0)) _ (pAddZeroR hN1 nilTm.norm)
        , mkEqSym tyN1 b0.norm pB0 ]
      let pBaseLe1 := pSubEqL b0.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ c1))
        (pSubEqR nilTm.norm (mkEqSym tyN1 _ pB0) (pLeSuccK hN1 8 nilTm.norm))
      let pBaseLe2 := pSubEqL b0.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ c2))
        (pSubEqR nilTm.norm (mkEqSym tyN1 _ pB0) (pLeSuccK hN1 8 nilTm.norm))
      let le1 := pLeTrans _ b0.norm b1.norm pBaseLe1 ant.andE1
      let le2 := pLeTrans _ b0.norm b2.norm pBaseLe2 ant.andE2
      let u1 := pEqChain tyW2 (it ktmZeroN1 b1) [(.ax (.i1 fN1 tyW2 (.inl .one tyN1 .unit) falseRunStep b1)).impE le1, c1]
      let u2 := pEqChain tyW2 (it ktmZeroN1 b2) [(.ax (.i1 fN1 tyW2 (.inl .one tyN1 .unit) falseRunStep b2)).impE le2, c2]
      let eq12 := pEqChain tyW2 (it ktmZeroN1 b1) [u1, mkEqSym tyW2 (it ktmZeroN1 b2) u2]
      let eqN := pEqChain tyN1 (pSuccN 8 ((it ktmZeroN1 b1).norm.add ktmZeroN1))
        [ mkCong tyN1 (pSuccN 8 ((.var 0).norm.add ktmZeroN1)) _ u1
        , pNilEqB0 ]
      eq12.andI eqN
    KProof.impI ((.sub tyN1 tyN1 b0.norm b1.norm).and (.sub tyN1 tyN1 b0.norm b2.norm)) body
  let pSucc :=
    let k := KTm.var 0
    let c1 := KTm.var 2
    let c2 := KTm.var 3
    let sk := ktmSucc k
    let body :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let hN1 := KProof.hyp 2
      let pBkEq := pTriplePairSuccNorm hN1 k
      let pBkLe := pSubEqR (bFn k).norm (mkEqSym tyN1 _ pBkEq) (pLeSuccK hN1 6 (bFn k).norm)
      let ihRes := ih.impE ((pLeTrans (bFn k).norm (bFn sk).norm c1.norm pBkLe ant.andE1).andI
        (pLeTrans (bFn k).norm (bFn sk).norm c2.norm pBkLe ant.andE2))
      let eqRec := ihRes.andE1
      let normRec1 := ihRes.andE2
      let normRec2 := pEqChain tyN1 (pSuccN 8 ((it k c2).norm.add k))
        [ mkCong tyN1 (pSuccN 8 ((.var 0).norm.add (ktmShift k))) _ (mkEqSym tyW2 (it k c1) eqRec)
        , normRec1 ]
      let mkCandProof (ci : KTm) (normRecI : KProof) : KProof × KProof :=
        let recI := it k ci
        let candI := iterStepCand fN1 tyW2 (.inr .one tyN1 k) falseRunStep ci
        let pcI := pFalseRunCandSucc k ci
        let pCandNormI := pEqChain tyN1 candI.norm
          [ mkCong tyN1 (.var 0).norm _ pcI
          , pConsTwoNorm ktmFF recI ]
        let pSucc8 := pEqChain tyN1 (pSuccN 8 (candI.norm.add sk))
          [ mkCong tyN1 (pSuccN 8 ((.var 0).add (ktmShift sk))) _ pCandNormI
          , pAddSuccLAll (pSuccN 8) 5 recI.norm sk
          , pAddSuccRAll hN1 (pSuccN 13) 1 recI.norm k
          , mkCong tyN1 (pSuccN 6 (.var 0)) _ normRecI
          , mkEqSym tyN1 _ pBkEq ]
        let pCandLeAdd := (KProof.lemma 0 [candI.norm, sk]).impE hN1
        let pCandLe8 := pLeTrans candI.norm (candI.norm.add sk) (pSuccN 8 (candI.norm.add sk))
          pCandLeAdd (pLeSuccK hN1 8 (candI.norm.add sk))
        let pCandLe := pSubEqR (pSuccN 8 (candI.norm.add sk)) pSucc8 pCandLe8
        (pcI, pCandLe)
      let (pc1, pCandLe1) := mkCandProof c1 normRec1
      let (pc2, pCandLe2) := mkCandProof c2 normRec2
      let le1 := pLeTrans _ (bFn sk).norm c1.norm pCandLe1 ant.andE1
      let le2 := pLeTrans _ (bFn sk).norm c2.norm pCandLe2 ant.andE2
      let u1 := pEqChain tyW2 (it sk c1) [(.ax (.i1 fN1 tyW2 (.inr .one tyN1 k) falseRunStep c1)).impE le1, pc1]
      let u2 := pEqChain tyW2 (it sk c2) [(.ax (.i1 fN1 tyW2 (.inr .one tyN1 k) falseRunStep c2)).impE le2, pc2]
      let eq12 := pEqChain tyW2 (it sk c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo ktmFF (.var 0)) _ eqRec
        , mkEqSym tyW2 (it sk c2) u2 ]
      let cand1 := iterStepCand fN1 tyW2 (.inr .one tyN1 k) falseRunStep c1
      let pCand1Norm := pEqChain tyN1 (pSuccN 8 (cand1.norm.add sk))
        [ mkCong tyN1 (pSuccN 8 ((.var 0).add (ktmShift sk))) _ (pEqChain tyN1 cand1.norm
            [ mkCong tyN1 (.var 0).norm _ pc1
            , pConsTwoNorm ktmFF (it k c1) ])
        , pAddSuccLAll (pSuccN 8) 5 (it k c1).norm sk
        , pAddSuccRAll hN1 (pSuccN 13) 1 (it k c1).norm k
        , mkCong tyN1 (pSuccN 6 (.var 0)) _ normRec1
        , mkEqSym tyN1 _ pBkEq ]
      let eqN := pEqChain tyN1 (pSuccN 8 ((it sk c1).norm.add sk))
        [ mkCong tyN1 (pSuccN 8 ((.var 0).norm.add (ktmShift sk))) _ ((.ax (.i1 fN1 tyW2 (.inr .one tyN1 k) falseRunStep c1)).impE le1)
        , pCand1Norm ]
      eq12.andI eqN
    KProof.impI ((.sub tyN1 tyN1 (bFn sk).norm c1.norm).and (.sub tyN1 tyN1 (bFn sk).norm c2.norm)) body
  ⟨[tyN1, bTy, bTy], H_n1_fm.imp (mkPhi (.var 0) (.var 1) (.var 2)), some .muIPV, KProof.impI H_n1_fm ((mkN1Ind (.var 0) phi pZero pSucc).getD .topI)⟩

-- Entry 9: false_run_succ : [tyN1] |- H_n1_fm -> false_run (succ v0) = cons FF (false_run v0)
private def e9_false_run_succ : KThmEntry :=
  let hN1 := KProof.hyp 0
  let k := KTm.var 0
  let sk := ktmSucc k
  let bFn (x : KTm) : KTm := (x.pair x).pair x
  let it (x b : KTm) := KTm.iter fN1 tyW2 x falseRunStep b
  let pBkEq := pTriplePairSuccNorm hN1 k
  let pBkLe := pSubEqR (bFn k).norm (mkEqSym tyN1 _ pBkEq) (pLeSuccK hN1 6 (bFn k).norm)
  let lem := ((KProof.lemma 8 [k, bFn sk, bFn k]).impE hN1).impE (pBkLe.andI (pSubRefl tyN1 (bFn k).norm))
  let eqRec := lem.andE1
  let normRec := lem.andE2
  let cand := iterStepCand fN1 tyW2 (.inr .one tyN1 k) falseRunStep (bFn sk)
  let pc := pFalseRunCandSucc k (bFn sk)
  let pCandNorm := pEqChain tyN1 cand.norm
    [ mkCong tyN1 (.var 0).norm _ pc
    , pConsTwoNorm ktmFF (it k (bFn sk)) ]
  let pSucc8 := pEqChain tyN1 (pSuccN 8 (cand.norm.add sk))
    [ mkCong tyN1 (pSuccN 8 ((.var 0).add (ktmShift sk))) _ pCandNorm
    , pAddSuccLAll (pSuccN 8) 5 (it k (bFn sk)).norm sk
    , pAddSuccRAll hN1 (pSuccN 13) 1 (it k (bFn sk)).norm k
    , mkCong tyN1 (pSuccN 6 (.var 0)) _ normRec
    , mkEqSym tyN1 _ pBkEq ]
  let pCandLeAdd := (KProof.lemma 0 [cand.norm, sk]).impE hN1
  let pCandLe8 := pLeTrans cand.norm (cand.norm.add sk) (pSuccN 8 (cand.norm.add sk))
    pCandLeAdd (pLeSuccK hN1 8 (cand.norm.add sk))
  let pCandLe := pSubEqR (pSuccN 8 (cand.norm.add sk)) pSucc8 pCandLe8
  let prf := pEqChain tyW2 (false_run sk)
    [ (.ax (.i1 fN1 tyW2 (.inr .one tyN1 k) falseRunStep (bFn sk))).impE pCandLe
    , pc
    , mkCong tyW2 (ktmCons tyTwo ktmFF (.var 0)) _ eqRec ]
  ⟨[tyN1], H_n1_fm.imp (.eq tyW2 (false_run sk) (ktmCons tyTwo ktmFF (false_run k))), some .muIPV, KProof.impI H_n1_fm prf⟩

-- Entry 10: keep_tt_nil : [] |- keep_tt nil = nil
private def e10_keep_tt_nil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let pCand := pKeepTTCandNil nilTm
  let pBnd := pSubEqL nilTm.norm (mkCong tyN1 (.var 0).norm _ pCand) (pSubRefl tyN1 nilTm.norm)
  let pI1 := (KProof.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) keepTTStep nilTm)).impE pBnd
  ⟨[], .eq tyW2 (keep_tt nilTm) nilTm, some .muIPV, pEqChain tyW2 (keep_tt nilTm) [pI1, pCand]⟩

-- Entry 11: keep_tt_bnd_indep : [tyW2, tyW2, tyW2] |- H_n1_fm -> ...
private def e11_keep_tt_bnd_indep : KThmEntry :=
  let v := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x keepTTStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    ((.sub tyN1 tyN1 x.norm c1.norm).and (.sub tyN1 tyN1 x.norm c2.norm)).imp
      ((.eq tyW2 (it x c1) (it x c2)).and (.sub tyN1 tyN1 (it x c1).norm x.norm))
  let phi := mkPhi (.var 0) (.var 2) (.var 3)
  let pNil :=
    let nilTm := ktmNil tyTwo
    let body :=
      let ant := KProof.hyp 0
      let c1 := pKeepTTCandNil b1
      let c2 := pKeepTTCandNil b2
      let le1 := pSubEqL b1.norm (mkCong tyN1 (.var 0).norm _ c1) ant.andE1
      let le2 := pSubEqL b2.norm (mkCong tyN1 (.var 0).norm _ c2) ant.andE2
      let u1 := pEqChain tyW2 (it nilTm b1) [(.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) keepTTStep b1)).impE le1, c1]
      let u2 := pEqChain tyW2 (it nilTm b2) [(.ax (.i1 (fList tyTwo) tyW2 (.inl .one (tyTwo.prod tyW2) .unit) keepTTStep b2)).impE le2, c2]
      let eq12 := pEqChain tyW2 (it nilTm b1) [u1, mkEqSym tyW2 (it nilTm b2) u2]
      let leN := pSubEqL nilTm.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ u1)) (pSubRefl tyN1 nilTm.norm)
      eq12.andI leN
    KProof.impI ((.sub tyN1 tyN1 nilTm.norm b1.norm).and (.sub tyN1 tyN1 nilTm.norm b2.norm)) body
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1 := KTm.var 3
    let c2 := KTm.var 4
    let pFF :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let cFF := ktmCons tyTwo ktmFF t
      let tLeCt := pTailNormLeCons ktmFF t
      let ihRes := ih.impE ((pLeTrans t.norm cFF.norm c1.norm tLeCt ant.andE1).andI
        (pLeTrans t.norm cFF.norm c2.norm tLeCt ant.andE2))
      let eqRec := ihRes.andE1
      let normRec1 := ihRes.andE2
      let normRec2 := pSubEqL t.norm (mkCong tyN1 (.var 0).norm _ eqRec) normRec1
      let candEq (ci : KTm) : KProof :=
        pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmFF.pair t)) keepTTStep ci)
          [ pKeepTTCandCons ktmFF t ci
          , .ax (.d3BetaL .one .unit (ktmShift (it t ci)) (ktmCons tyTwo ktmTT (ktmShift (it t ci)))) ]
      let pc1 := candEq c1
      let pc2 := candEq c2
      let candLe (ci : KTm) (nri : KProof) : KProof :=
        let pT := pLeTrans (it t ci).norm t.norm cFF.norm nri tLeCt
        pSubEqL cFF.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ (candEq ci))) pT
      let le1 := pLeTrans _ cFF.norm c1.norm (candLe c1 normRec1) ant.andE1
      let le2 := pLeTrans _ cFF.norm c2.norm (candLe c2 normRec2) ant.andE2
      let u1 := pEqChain tyW2 (it cFF c1) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmFF.pair t)) keepTTStep c1)).impE le1, pc1]
      let u2 := pEqChain tyW2 (it cFF c2) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmFF.pair t)) keepTTStep c2)).impE le2, pc2]
      let eq12 := pEqChain tyW2 (it cFF c1) [u1, eqRec, mkEqSym tyW2 (it cFF c2) u2]
      let leN := pLeTrans (it cFF c1).norm t.norm cFF.norm
        (pSubEqL t.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ u1)) normRec1)
        tLeCt
      eq12.andI leN
    let pTT :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let hN1 := KProof.hyp 2
      let cTT := ktmCons tyTwo ktmTT t
      let tLeCt := pTailNormLeCons ktmTT t
      let ihRes := ih.impE ((pLeTrans t.norm cTT.norm c1.norm tLeCt ant.andE1).andI
        (pLeTrans t.norm cTT.norm c2.norm tLeCt ant.andE2))
      let eqRec := ihRes.andE1
      let normRec1 := ihRes.andE2
      let normRec2 := pSubEqL t.norm (mkCong tyN1 (.var 0).norm _ eqRec) normRec1
      let candEq (ci : KTm) : KProof :=
        pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep ci)
          [ pKeepTTCandCons ktmTT t ci
          , .ax (.d3BetaR .one .unit (ktmShift (it t ci)) (ktmCons tyTwo ktmTT (ktmShift (it t ci)))) ]
      let pc1 := candEq c1
      let pc2 := candEq c2
      let candLe (ci : KTm) (nri : KProof) : KProof :=
        let pConsLe := pSuccLeK hN1 5 (it t ci).norm t.norm nri
        let pLHS := pEqChain tyN1 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep ci).norm
          [ mkCong tyN1 (.var 0).norm _ (candEq ci)
          , pConsTwoNorm ktmTT (it t ci) ]
        pSubEqL cTT.norm (mkEqSym tyN1 _ pLHS) (pSubEqR (pSuccN 5 t.norm) (mkEqSym tyN1 _ (pConsTwoNorm ktmTT t)) pConsLe)
      let le1 := pLeTrans _ cTT.norm c1.norm (candLe c1 normRec1) ant.andE1
      let le2 := pLeTrans _ cTT.norm c2.norm (candLe c2 normRec2) ant.andE2
      let u1 := pEqChain tyW2 (it cTT c1) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep c1)).impE le1, pc1]
      let u2 := pEqChain tyW2 (it cTT c2) [(.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep c2)).impE le2, pc2]
      let eq12 := pEqChain tyW2 (it cTT c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo ktmTT (.var 0)) _ eqRec
        , mkEqSym tyW2 (it cTT c2) u2 ]
      let leN := pSubEqL cTT.norm (mkEqSym tyN1 _ (pEqChain tyN1 (it cTT c1).norm
          [ mkCong tyN1 (.var 0).norm _ u1
          , pConsTwoNorm ktmTT (it t c1) ]))
        (pSubEqR (pSuccN 5 t.norm) (mkEqSym tyN1 _ (pConsTwoNorm ktmTT t)) (pSuccLeK hN1 5 (it t c1).norm t.norm normRec1))
      eq12.andI leN
    let fullMotive :=
      let cx := ktmCons tyTwo (.var 0) (ktmShift t)
      ((.sub tyN1 tyN1 cx.norm (ktmShift c1).norm).and (.sub tyN1 tyN1 cx.norm (ktmShift c2).norm)).imp
        ((.eq tyW2 (it cx (ktmShift c1)) (it cx (ktmShift c2))).and (.sub tyN1 tyN1 (it cx (ktmShift c1)).norm cx.norm))
    mkTwoCases h fullMotive
      (KProof.impI ((.sub tyN1 tyN1 (ktmCons tyTwo ktmFF t).norm c1.norm).and (.sub tyN1 tyN1 (ktmCons tyTwo ktmFF t).norm c2.norm)) pFF)
      (KProof.impI ((.sub tyN1 tyN1 (ktmCons tyTwo ktmTT t).norm c1.norm).and (.sub tyN1 tyN1 (ktmCons tyTwo ktmTT t).norm c2.norm)) pTT)
  ⟨[tyW2, tyW2, tyW2], H_n1_fm.imp (mkPhi v b1 b2), some .muIPV, KProof.impI H_n1_fm ((mkListInd tyTwo v phi pNil pCons).getD .topI)⟩

-- Entry 12: keep_tt_cons : [tyTwo, tyW2] |- H_n1_fm -> keep_tt (cons v0 v1) = .case v0 (shift (keep_tt v1)) (cons TT (shift (keep_tt v1)))
private def e12_keep_tt_cons : KThmEntry :=
  let hN1 := KProof.hyp 0
  let h := KTm.var 0
  let t := KTm.var 1
  let ct := ktmCons tyTwo h t
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x keepTTStep b
  let lem := ((KProof.lemma 11 [t, ct, t]).impE hN1).impE ((pTailNormLeCons h t).andI (pSubRefl tyN1 t.norm))
  let eqRec := lem.andE1
  let normRec := lem.andE2
  let pFF :=
    let cFF := ktmCons tyTwo ktmFF t
    let pc := pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmFF.pair t)) keepTTStep cFF)
      [ pKeepTTCandCons ktmFF t cFF
      , .ax (.d3BetaL .one .unit (ktmShift (it t cFF)) (ktmCons tyTwo ktmTT (ktmShift (it t cFF)))) ]
    let pLe := pSubEqL cFF.norm (mkEqSym tyN1 _ (mkCong tyN1 (.var 0).norm _ pc))
      (pLeTrans (it t cFF).norm t.norm cFF.norm normRec (pTailNormLeCons ktmFF t))
    let pLHS := pEqChain tyW2 (keep_tt cFF)
      [ (.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmFF.pair t)) keepTTStep cFF)).impE pLe
      , pc
      , eqRec ]
    let pRHS := KProof.ax (.d3BetaL .one .unit (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t))))
    pEqChain tyW2 (keep_tt cFF) [pLHS, mkEqSym tyW2 _ pRHS]
  let pTT :=
    let cTT := ktmCons tyTwo ktmTT t
    let pc := pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep cTT)
      [ pKeepTTCandCons ktmTT t cTT
      , .ax (.d3BetaR .one .unit (ktmShift (it t cTT)) (ktmCons tyTwo ktmTT (ktmShift (it t cTT)))) ]
    let pCandNorm := pEqChain tyN1 (iterStepCand (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep cTT).norm
      [ mkCong tyN1 (.var 0).norm _ pc
      , pConsTwoNorm ktmTT (it t cTT) ]
    let pLe := pSubEqL cTT.norm (mkEqSym tyN1 _ pCandNorm)
      (pSubEqR (pSuccN 5 t.norm) (mkEqSym tyN1 _ (pConsTwoNorm ktmTT t)) (pSuccLeK hN1 5 (it t cTT).norm t.norm normRec))
    let pLHS := pEqChain tyW2 (keep_tt cTT)
      [ (.ax (.i1 (fList tyTwo) tyW2 (.inr .one (tyTwo.prod tyW2) (ktmTT.pair t)) keepTTStep cTT)).impE pLe
      , pc
      , mkCong tyW2 (ktmCons tyTwo ktmTT (.var 0)) _ eqRec ]
    let pRHS := KProof.ax (.d3BetaR .one .unit (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t))))
    pEqChain tyW2 (keep_tt cTT) [pLHS, mkEqSym tyW2 _ pRHS]
  let motive :=
    let cx := ktmCons tyTwo (.var 0) (ktmShift t)
    let rhsT := ktmShift (keep_tt (ktmShift t))
    .eq tyW2 (keep_tt cx) (.case (.var 0) rhsT (ktmCons tyTwo ktmTT rhsT))
  ⟨[tyTwo, tyW2], H_n1_fm.imp (.eq tyW2 (keep_tt ct) (.case h (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t))))), some .muIPV,
    KProof.impI H_n1_fm (mkTwoCases h motive pFF pTT)⟩

-- Entry 13: d4_comp : [tyN1] |- H_n1_fm -> keep_tt (dup_bits (neg_bits (false_run v0))) = neg_bits (false_run (v0 + v0))
private def e13_d4_comp : KThmEntry :=
  let lhs (x : KTm) := keep_tt (dup_bits (neg_bits (false_run x)))
  let rhs (x : KTm) := neg_bits (false_run (x.add x))
  let phi := KFm.eq tyW2 (lhs (.var 0)) (rhs (.var 0))
  let pBase :=
    let hN1 := KProof.hyp 0
    let pLHS := pEqChain tyW2 (lhs ktmZeroN1)
      [ mkCong tyW2 (keep_tt (dup_bits (neg_bits (.var 0)))) _ ((KProof.lemma 7 []).impE hN1)
      , mkCong tyW2 (keep_tt (dup_bits (.var 0))) _ (KProof.lemma 1 [])
      , mkCong tyW2 (keep_tt (.var 0)) _ ((KProof.lemma 4 []).impE hN1)
      , KProof.lemma 10 [] ]
    let pRHS := pEqChain tyW2 (rhs ktmZeroN1)
      [ mkCong tyW2 (neg_bits (false_run (.var 0))) _ (.ax (.n1AddZero ktmZeroN1))
      , mkCong tyW2 (neg_bits (.var 0)) _ ((KProof.lemma 7 []).impE hN1)
      , KProof.lemma 1 [] ]
    pEqChain tyW2 (lhs ktmZeroN1) [pLHS, mkEqSym tyW2 (rhs ktmZeroN1) pRHS]
  let pStep :=
    let k := KTm.var 0
    let sk := ktmSucc k
    let ih := KProof.hyp 0
    let hN1 := KProof.hyp 1
    let frk := false_run k
    let nfrk := neg_bits frk
    let dnfrk := dup_bits nfrk
    let pLHS := pEqChain tyW2 (lhs sk)
      [ mkCong tyW2 (keep_tt (dup_bits (neg_bits (.var 0)))) _ ((KProof.lemma 9 [k]).impE hN1)
      , mkCong tyW2 (keep_tt (dup_bits (.var 0))) _ (KProof.lemma 3 [ktmFF, frk])
      , mkCong tyW2 (keep_tt (dup_bits (ktmCons tyTwo (.var 0) (ktmShift nfrk)))) _ (.ax (.d3BetaL .one .unit ktmTT ktmFF))
      , mkCong tyW2 (keep_tt (.var 0)) _ ((KProof.lemma 6 [ktmTT, nfrk]).impE hN1)
      , (KProof.lemma 12 [ktmTT, ktmCons tyTwo ktmTT dnfrk]).impE hN1
      , .ax (.d3BetaR .one .unit (ktmShift (keep_tt (ktmCons tyTwo ktmTT dnfrk))) (ktmCons tyTwo ktmTT (ktmShift (keep_tt (ktmCons tyTwo ktmTT dnfrk)))))
      , mkCong tyW2 (ktmCons tyTwo ktmTT (.var 0)) _ ((KProof.lemma 12 [ktmTT, dnfrk]).impE hN1)
      , mkCong tyW2 (ktmCons tyTwo ktmTT (.var 0)) _ (.ax (.d3BetaR .one .unit (ktmShift (keep_tt dnfrk)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt dnfrk)))))
      , mkCong tyW2 (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmTT (.var 0))) _ ih ]
    let pAdd2 := pEqChain tyN1 (sk.add sk)
      [ .ax (.n1AddSucc k sk)
      , mkCong tyN1 (ktmSucc (.var 0)) _ (pAddSuccR hN1 k k) ]
    let pRHS := pEqChain tyW2 (rhs sk)
      [ mkCong tyW2 (neg_bits (false_run (.var 0))) _ pAdd2
      , mkCong tyW2 (neg_bits (.var 0)) _ ((KProof.lemma 9 [ktmSucc (k.add k)]).impE hN1)
      , mkCong tyW2 (neg_bits (ktmCons tyTwo ktmFF (.var 0))) _ ((KProof.lemma 9 [k.add k]).impE hN1)
      , KProof.lemma 3 [ktmFF, ktmCons tyTwo ktmFF (false_run (k.add k))]
      , mkCong tyW2 (ktmCons tyTwo (.var 0) (ktmShift (neg_bits (ktmCons tyTwo ktmFF (false_run (k.add k)))))) _ (.ax (.d3BetaL .one .unit ktmTT ktmFF))
      , mkCong tyW2 (ktmCons tyTwo ktmTT (.var 0)) _ (KProof.lemma 3 [ktmFF, false_run (k.add k)])
      , mkCong tyW2 (ktmCons tyTwo ktmTT (ktmCons tyTwo (.var 0) (ktmShift (neg_bits (false_run (k.add k)))))) _ (.ax (.d3BetaL .one .unit ktmTT ktmFF)) ]
    pEqChain tyW2 (lhs sk) [pLHS, mkEqSym tyW2 (rhs sk) pRHS]
  ⟨[tyN1], H_n1_fm.imp (.eq tyW2 (lhs (.var 0)) (rhs (.var 0))), some .muIPV, KProof.impI H_n1_fm ((mkN1Ind (.var 0) phi pBase pStep).getD .topI)⟩

private def d4Module : List KThmEntry :=
  [ e0_le_add_r
  , e1_neg_bits_nil
  , e2_neg_bnd_indep
  , e3_neg_bits_cons
  , e4_dup_bits_nil
  , e5_dup_bnd_indep
  , e6_dup_bits_cons
  , e7_false_run_zero
  , e8_false_run_bnd_indep
  , e9_false_run_succ
  , e10_keep_tt_nil
  , e11_keep_tt_bnd_indep
  , e12_keep_tt_cons
  , e13_d4_comp ]

private def d4Valid : ModuleValid d4Module :=
  checkModule_sound d4Module rfl

-- ============================================================================
-- Discharge H_n1_fm at NDPrv level and export required theorems
-- ============================================================================

private def hN1All : NDPrv Footprint.muIPV [] [] H_n1_fm :=
  let p0 := NDPrv.forallI (by rfl) n1_add_zero_r
  let p1 := NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) n1_add_succ_r)
  let p2 := NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) n1_add_comm)
  let p3 := NDPrv.forallI (by rfl) n1_le_zero
  let p4 := NDPrv.forallI (by rfl) n1_le_succ
  let p5 := NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) n1_succ_le_mono)
  NDPrv.andI p0 (NDPrv.andI p1 (NDPrv.andI p2 (NDPrv.andI p3 (NDPrv.andI p4 p5))))

private def dischargeHN1 {G : Ctx} {phi : KFm} (hG : wfCtx G = true)
    (p : NDPrv Footprint.muIPV G [] (H_n1_fm.imp phi)) : NDPrv Footprint.muIPV G [] phi :=
  let hN1G : NDPrv Footprint.muIPV G [] H_n1_fm :=
    ndInstArgs [] (by rfl) (by rfl) hN1All hG (by rfl)
  NDPrv.impE p hN1G

def neg_bits_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d4Valid.2.1.2.2

def neg_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] []
    (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1)))) :=
  d4Valid.2.2.2.1.2.2

def dup_bits_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.1.2.2

def dup_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] []
    (.eq tyW2 (dup_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (dup_bits (.var 1))))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.1.2.2

def false_run_zero : NDPrv Footprint.muIPV [] [] (.eq tyW2 (false_run ktmZeroN1) (ktmNil tyTwo)) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.1.2.2

def false_run_succ : NDPrv Footprint.muIPV [tyN1] []
    (.eq tyW2 (false_run (ktmSucc (.var 0))) (ktmCons tyTwo ktmFF (false_run (.var 0)))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.2.2.1.2.2

def keep_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (keep_tt (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d4Valid.2.2.2.2.2.2.2.2.2.2.1.2.2

def keep_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] []
    (.eq tyW2 (keep_tt (ktmCons tyTwo (.var 0) (.var 1)))
      (.case (.var 0) (ktmShift (keep_tt (.var 1))) (ktmCons tyTwo ktmTT (ktmShift (keep_tt (.var 1)))))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

def d4_comp : NDPrv Footprint.muIPV [tyN1] []
    (.eq tyW2 (keep_tt (dup_bits (neg_bits (false_run (.var 0))))) (neg_bits (false_run (.add (.var 0) (.var 0))))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
