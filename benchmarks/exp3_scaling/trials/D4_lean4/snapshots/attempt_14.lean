import MuPVLean
open MuPVLean

-- ============================================================================
-- Object-level macros (Stages 1-4)
-- ============================================================================

private def negStep : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.case (KTm.fst (KTm.var 0)) ktmTT ktmFF) (KTm.snd (KTm.var 0)))

def neg_bits (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w negStep w

private def dupStep : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.fst (KTm.var 0)) (ktmCons tyTwo (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0))))

def dup_bits (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w dupStep (KTm.pair w w)

private def falseRunStep : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (ktmCons tyTwo ktmFF (KTm.var 0))

def false_run (n : KTm) : KTm :=
  KTm.iter fN1 tyW2 n falseRunStep (KTm.pair (KTm.pair n n) n)

private def keepTTStep : KTm :=
  KTm.case (KTm.var 0) (ktmNil tyTwo)
    (KTm.case (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.var 1))))

def keep_tt (w : KTm) : KTm :=
  KTm.iter (fList tyTwo) tyW2 w keepTTStep w

-- ============================================================================
-- Bundled N1 arithmetic hypotheses from Basic.lean
-- ============================================================================

private def fmAddZeroR : KFm :=
  KFm.forall_ tyN1 (KFm.eq tyN1 (KTm.add (KTm.var 0) ktmZeroN1) (KTm.var 0))

private def fmAddSuccR : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    (KFm.eq tyN1 (KTm.add (KTm.var 0) (ktmSucc (KTm.var 1))) (ktmSucc (KTm.add (KTm.var 0) (KTm.var 1)))))

private def fmAddComm : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    (KFm.eq tyN1 (KTm.add (KTm.var 0) (KTm.var 1)) (KTm.add (KTm.var 1) (KTm.var 0))))

private def fmLeZero : KFm :=
  KFm.forall_ tyN1 (KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0))

private def fmLeSucc : KFm :=
  KFm.forall_ tyN1 (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmSucc (KTm.var 0)))

private def fmSuccLe : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    (KFm.imp (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1)))))

private def H_n1_fm : KFm :=
  KFm.and fmAddZeroR (KFm.and fmAddSuccR (KFm.and fmAddComm (KFm.and fmLeZero (KFm.and fmLeSucc fmSuccLe))))

private def pAddZeroR (h : KProof) (a : KTm) : KProof :=
  KProof.forallE (KProof.andE1 h) a

private def pAddSuccR (h : KProof) (a b : KTm) : KProof :=
  KProof.forallE (KProof.forallE (KProof.andE1 (KProof.andE2 h)) b) a

private def pLeSucc (h : KProof) (a : KTm) : KProof :=
  KProof.forallE (KProof.andE1 (KProof.andE2 (KProof.andE2 (KProof.andE2 (KProof.andE2 h))))) a

private def pSuccLe (h : KProof) (a b : KTm) (p : KProof) : KProof :=
  KProof.impE (KProof.forallE (KProof.forallE (KProof.andE2 (KProof.andE2 (KProof.andE2 (KProof.andE2 (KProof.andE2 h))))) b) a) p

-- ============================================================================
-- General KProof combinators
-- ============================================================================

private def pSuccN : Nat → KTm → KTm
  | 0, t => t
  | k + 1, t => ktmSucc (pSuccN k t)

private def pEqChain (sig : Ty) (s : KTm) : List KProof → KProof
  | [] => KProof.eqI s
  | p :: ps => ps.foldl (mkEqTrans sig s) p

private def pSubRefl (ty : Ty) (t : KTm) : KProof :=
  (mkSubReflOfTy ty t).getD KProof.topI

private def pLeTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  KProof.impE (KProof.ax (KAxiom.s5Trans a b c)) (KProof.andI p1 p2)

private def pNormMono (a b : KTm) (p : KProof) : KProof :=
  KProof.impE (KProof.ax (KAxiom.s5NormMono a b)) p

private def pSubEqL (rhs : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift rhs)) pEq pSub

private def pSubEqR (lhs : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (ktmShift lhs) (KTm.var 0)) pEq pSub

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
      let src := KTm.add (ktmSucc (pSuccN m a)) b
      mkCong tyN1 (w (KTm.var 0)) src (KProof.ax (KAxiom.n1AddSucc (pSuccN m a) b)) :: go m (fun x => w (ktmSucc x))
  pEqChain tyN1 (wrap (KTm.add (pSuccN k a) b)) (go k wrap)

private def pAddSuccRAll (h : KProof) (wrap : KTm → KTm) (k : Nat) (a b : KTm) : KProof :=
  let rec go : Nat → (KTm → KTm) → List KProof
    | 0, _ => []
    | m + 1, w =>
      let src := KTm.add a (ktmSucc (pSuccN m b))
      mkCong tyN1 (w (KTm.var 0)) src (pAddSuccR h a (pSuccN m b)) :: go m (fun x => w (ktmSucc x))
  pEqChain tyN1 (wrap (KTm.add a (pSuccN k b))) (go k wrap)

-- ============================================================================
-- Norm helpers
-- ============================================================================

private def pNormFF : KProof :=
  pEqChain tyN1 (KTm.norm ktmFF)
    [ KProof.ax (KAxiom.n2Inl Ty.one KTm.unit)
    , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.norm KTm.unit) (KProof.ax KAxiom.n2Unit) ]

private def pNormTT : KProof :=
  pEqChain tyN1 (KTm.norm ktmTT)
    [ KProof.ax (KAxiom.n2Inr Ty.one KTm.unit)
    , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.norm KTm.unit) (KProof.ax KAxiom.n2Unit) ]

private def pTwoNorm (h : KTm) : KProof :=
  mkTwoCases h (KFm.eq tyN1 (KTm.norm (KTm.var 0)) (pSuccN 2 ktmZeroN1)) pNormFF pNormTT

private def pNormNil : KProof :=
  let inlU := KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit
  pEqChain tyN1 (KTm.norm (ktmNil tyTwo))
    [ KProof.ax (KAxiom.n2In (fList tyTwo) inlU)
    , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.norm inlU) (KProof.ax (KAxiom.n2Inl (Ty.prod tyTwo tyW2) KTm.unit))
    , mkCong tyN1 (pSuccN 2 (KTm.var 0)) (KTm.norm KTm.unit) (KProof.ax KAxiom.n2Unit) ]

private def pNormZero : KProof :=
  let inlU := KTm.inl Ty.one tyN1 KTm.unit
  pEqChain tyN1 (KTm.norm ktmZeroN1)
    [ KProof.ax (KAxiom.n2In fN1 inlU)
    , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.norm inlU) (KProof.ax (KAxiom.n2Inl tyN1 KTm.unit))
    , mkCong tyN1 (pSuccN 2 (KTm.var 0)) (KTm.norm KTm.unit) (KProof.ax KAxiom.n2Unit) ]

private def pNormSucc (k : KTm) : KProof :=
  let inrK := KTm.inr Ty.one tyN1 k
  pEqChain tyN1 (KTm.norm (ktmSucc k))
    [ KProof.ax (KAxiom.n2In fN1 inrK)
    , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.norm inrK) (KProof.ax (KAxiom.n2Inr Ty.one k)) ]

private def pNormCons (a b : KTm) : KProof :=
  let pr := KTm.pair a b
  let inrP := KTm.inr Ty.one (Ty.prod tyTwo tyW2) pr
  pEqChain tyN1 (KTm.norm (ktmCons tyTwo a b))
    [ KProof.ax (KAxiom.n2In (fList tyTwo) inrP)
    , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.norm inrP) (KProof.ax (KAxiom.n2Inr Ty.one pr))
    , mkCong tyN1 (pSuccN 2 (KTm.var 0)) (KTm.norm pr) (KProof.ax (KAxiom.n2Pair a b)) ]

private def pConsTwoNorm (h t : KTm) : KProof :=
  pEqChain tyN1 (KTm.norm (ktmCons tyTwo h t))
    [ pNormCons h t
    , mkCong tyN1 (pSuccN 3 (KTm.add (KTm.var 0) (ktmShift (KTm.norm t)))) (KTm.norm h) (pTwoNorm h)
    , pAddSuccLAll (pSuccN 3) 2 ktmZeroN1 (KTm.norm t)
    , mkCong tyN1 (pSuccN 5 (KTm.var 0)) (KTm.add ktmZeroN1 (KTm.norm t)) (KProof.ax (KAxiom.n1AddZero (KTm.norm t))) ]

private def pPairConsTwoNorm (hN1 : KProof) (h t : KTm) : KProof :=
  let c := ktmCons tyTwo h t
  let cn := KTm.norm c
  let tn := KTm.norm t
  pEqChain tyN1 (KTm.norm (KTm.pair c c))
    [ KProof.ax (KAxiom.n2Pair c c)
    , mkCong tyN1 (ktmSucc (KTm.add (KTm.var 0) (ktmShift cn))) cn (pConsTwoNorm h t)
    , mkCong tyN1 (ktmSucc (KTm.add (ktmShift (pSuccN 5 tn)) (KTm.var 0))) cn (pConsTwoNorm h t)
    , pAddSuccLAll ktmSucc 5 tn (pSuccN 5 tn)
    , pAddSuccRAll hN1 (pSuccN 6) 5 tn tn
    , mkCong tyN1 (pSuccN 10 (KTm.var 0)) (ktmSucc (KTm.add tn tn)) (mkEqSym tyN1 (KTm.norm (KTm.pair t t)) (KProof.ax (KAxiom.n2Pair t t))) ]

private def pTriplePairSuccNorm (hN1 : KProof) (k : KTm) : KProof :=
  let sk := ktmSucc k
  let skn := KTm.norm sk
  let kn := KTm.norm k
  let base := KTm.norm (KTm.pair (KTm.pair k k) k)
  pEqChain tyN1 (KTm.norm (KTm.pair (KTm.pair sk sk) sk))
    [ KProof.ax (KAxiom.n2Pair (KTm.pair sk sk) sk)
    , mkCong tyN1 (ktmSucc (KTm.add (KTm.var 0) (ktmShift skn))) (KTm.norm (KTm.pair sk sk)) (KProof.ax (KAxiom.n2Pair sk sk))
    , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (KTm.var 0) (ktmShift skn))) (ktmShift skn))) skn (pNormSucc k)
    , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (ktmShift (pSuccN 2 kn)) (KTm.var 0))) (ktmShift skn))) skn (pNormSucc k)
    , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (ktmShift (pSuccN 2 kn)) (ktmShift (pSuccN 2 kn)))) (KTm.var 0))) skn (pNormSucc k)
    , pAddSuccLAll (fun x => ktmSucc (KTm.add (ktmSucc x) (ktmShift (pSuccN 2 kn)))) 2 kn (pSuccN 2 kn)
    , pAddSuccRAll hN1 (fun x => ktmSucc (KTm.add (pSuccN 3 x) (ktmShift (pSuccN 2 kn)))) 2 kn kn
    , pAddSuccLAll ktmSucc 5 (KTm.add kn kn) (pSuccN 2 kn)
    , pAddSuccRAll hN1 (pSuccN 6) 2 (KTm.add kn kn) kn
    , mkCong tyN1 (pSuccN 7 (KTm.var 0)) (ktmSucc (KTm.add (KTm.add kn kn) kn))
        (mkEqSym tyN1 (KTm.add (ktmSucc (KTm.add kn kn)) kn) (KProof.ax (KAxiom.n1AddSucc (KTm.add kn kn) kn)))
    , mkCong tyN1 (pSuccN 6 (ktmSucc (KTm.add (KTm.var 0) (ktmShift kn)))) (ktmSucc (KTm.add kn kn))
        (mkEqSym tyN1 (KTm.norm (KTm.pair k k)) (KProof.ax (KAxiom.n2Pair k k)))
    , mkCong tyN1 (pSuccN 6 (KTm.var 0)) (ktmSucc (KTm.add (KTm.norm (KTm.pair k k)) kn))
        (mkEqSym tyN1 base (KProof.ax (KAxiom.n2Pair (KTm.pair k k) k))) ]

-- ============================================================================
-- List tail substructure norm lemma: t.norm <= (cons h t).norm
-- ============================================================================

private def pTailNormLeCons (h t : KTm) : KProof :=
  let prodTy := Ty.prod tyTwo tyW2
  let inrP := KTm.inr Ty.one prodTy (KTm.pair h t)
  let s2Ax := KProof.ax (KAxiom.s2 t h t)
  let tSubPair := KProof.impE (KProof.andE2 s2Ax) (KProof.orI2 (KFm.or KFm.bot (KFm.sub tyW2 tyTwo t h)) (pSubRefl tyW2 t))
  let s3rAx := KProof.ax (KAxiom.s3R Ty.one t (KTm.pair h t))
  let tSubInr := KProof.impE (KProof.andE2 s3rAx) (KProof.orI2 KFm.bot tSubPair)
  let s4Ax := KProof.ax (KAxiom.s4 (fList tyTwo) t inrP)
  let tSubCons := KProof.impE (KProof.andE2 s4Ax) (KProof.orI2 KFm.bot tSubInr)
  pNormMono t (ktmCons tyTwo h t) tSubCons

-- ============================================================================
-- Map & I1 step simplification helpers
-- ============================================================================

private def pMapTyTwoId (alphas : List Ty) (bs : List KTm) (h : KTm) : KProof :=
  let pFF := pEqChain tyTwo (KTm.map tyTwo alphas ktmFF bs)
    [ KProof.ax (KAxiom.d5SumL Ty.one Ty.one alphas bs KTm.unit)
    , mkCong tyTwo (KTm.inl Ty.one Ty.one (KTm.var 0)) (KTm.map Ty.one alphas KTm.unit bs) (KProof.ax (KAxiom.d5One alphas bs)) ]
  let pTT := pEqChain tyTwo (KTm.map tyTwo alphas ktmTT bs)
    [ KProof.ax (KAxiom.d5SumR Ty.one Ty.one alphas bs KTm.unit)
    , mkCong tyTwo (KTm.inr Ty.one Ty.one (KTm.var 0)) (KTm.map Ty.one alphas KTm.unit bs) (KProof.ax (KAxiom.d5One alphas bs)) ]
  mkTwoCases h (KFm.eq tyTwo (KTm.map tyTwo alphas (KTm.var 0) bs) (KTm.var 0)) pFF pTT

private def pListCandNilFromBranches (step nilBr consBr b : KTm) : KProof :=
  let fLst := fList tyTwo
  let prodTy := Ty.prod tyTwo tyW2
  let iterBr := KTm.iter fLst tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let inlU := KTm.inl Ty.one prodTy KTm.unit
  let pMapped := pEqChain (unfoldMu fLst) (KTm.map fLst [tyW2] inlU [iterBr])
    [ KProof.ax (KAxiom.d5SumL Ty.one (Ty.prod tyTwo (Ty.var 0)) [tyW2] [iterBr] KTm.unit)
    , mkCong (unfoldMu fLst) (KTm.inl Ty.one prodTy (KTm.var 0)) (KTm.map Ty.one [tyW2] KTm.unit [iterBr])
        (KProof.ax (KAxiom.d5One [tyW2] [iterBr])) ]
  pEqChain tyW2 (iterStepCand fLst tyW2 inlU step b)
    [ mkCong tyW2 step (KTm.map fLst [tyW2] inlU [iterBr]) pMapped
    , KProof.ax (KAxiom.d3BetaL prodTy KTm.unit nilBr consBr) ]

private def pListCandConsFromBranches (step nilBr consBr h t b : KTm) : KProof :=
  let fLst := fList tyTwo
  let prodTy := Ty.prod tyTwo tyW2
  let iterBr := KTm.iter fLst tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let recTm := KTm.iter fLst tyW2 t step b
  let inrP := KTm.inr Ty.one prodTy (KTm.pair h t)
  let mapH := KTm.map tyTwo [tyW2] h [iterBr]
  let mapT := KTm.map (Ty.var 0) [tyW2] t [iterBr]
  let pProd := pEqChain prodTy (KTm.map (Ty.prod tyTwo (Ty.var 0)) [tyW2] (KTm.pair h t) [iterBr])
    [ KProof.ax (KAxiom.d5Prod tyTwo (Ty.var 0) [tyW2] [iterBr] h t)
    , mkCong prodTy (KTm.pair (KTm.var 0) (ktmShift mapT)) mapH (pMapTyTwoId [tyW2] [iterBr] h)
    , mkCong prodTy (KTm.pair (ktmShift h) (KTm.var 0)) mapT (KProof.ax (KAxiom.d5Var [tyW2] [iterBr] 0 t)) ]
  let pMapped := pEqChain (unfoldMu fLst) (KTm.map fLst [tyW2] inrP [iterBr])
    [ KProof.ax (KAxiom.d5SumR Ty.one (Ty.prod tyTwo (Ty.var 0)) [tyW2] [iterBr] (KTm.pair h t))
    , mkCong (unfoldMu fLst) (KTm.inr Ty.one prodTy (KTm.var 0)) (KTm.map (Ty.prod tyTwo (Ty.var 0)) [tyW2] (KTm.pair h t) [iterBr]) pProd ]
  pEqChain tyW2 (iterStepCand fLst tyW2 inrP step b)
    [ mkCong tyW2 step (KTm.map fLst [tyW2] inrP [iterBr]) pMapped
    , KProof.ax (KAxiom.d3BetaR Ty.one (KTm.pair h recTm) nilBr consBr) ]

private def pN1CandZeroFromBranches (step zeroBr succBr b : KTm) : KProof :=
  let iterBr := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let inlU := KTm.inl Ty.one tyN1 KTm.unit
  let pMapped := pEqChain (unfoldMu fN1) (KTm.map fN1 [tyN1] inlU [iterBr])
    [ KProof.ax (KAxiom.d5SumL Ty.one (Ty.var 0) [tyN1] [iterBr] KTm.unit)
    , mkCong (unfoldMu fN1) (KTm.inl Ty.one tyW2 (KTm.var 0)) (KTm.map Ty.one [tyN1] KTm.unit [iterBr])
        (KProof.ax (KAxiom.d5One [tyN1] [iterBr])) ]
  pEqChain tyW2 (iterStepCand fN1 tyW2 inlU step b)
    [ mkCong tyW2 step (KTm.map fN1 [tyN1] inlU [iterBr]) pMapped
    , KProof.ax (KAxiom.d3BetaL tyW2 KTm.unit zeroBr succBr) ]

private def pN1CandSuccFromBranches (step zeroBr succBr k b : KTm) : KProof :=
  let iterBr := KTm.iter fN1 tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let recTm := KTm.iter fN1 tyW2 k step b
  let inrK := KTm.inr Ty.one tyN1 k
  let pMapped := pEqChain (unfoldMu fN1) (KTm.map fN1 [tyN1] inrK [iterBr])
    [ KProof.ax (KAxiom.d5SumR Ty.one (Ty.var 0) [tyN1] [iterBr] k)
    , mkCong (unfoldMu fN1) (KTm.inr Ty.one tyW2 (KTm.var 0)) (KTm.map (Ty.var 0) [tyN1] k [iterBr])
        (KProof.ax (KAxiom.d5Var [tyN1] [iterBr] 0 k)) ]
  pEqChain tyW2 (iterStepCand fN1 tyW2 inrK step b)
    [ mkCong tyW2 step (KTm.map fN1 [tyN1] inrK [iterBr]) pMapped
    , KProof.ax (KAxiom.d3BetaR Ty.one recTm zeroBr succBr) ]

-- ============================================================================
-- Stage-specific cand normalizers
-- ============================================================================

private def pNegCandNil (b : KTm) : KProof :=
  pListCandNilFromBranches negStep (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.case (KTm.fst (KTm.var 0)) ktmTT ktmFF) (KTm.snd (KTm.var 0))) b

private def pNegCandCons (h t b : KTm) : KProof :=
  let recTm := KTm.iter (fList tyTwo) tyW2 t negStep b
  let hr := KTm.pair h recTm
  let pBeta := pListCandConsFromBranches negStep (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.case (KTm.fst (KTm.var 0)) ktmTT ktmFF) (KTm.snd (KTm.var 0))) h t b
  pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair h t)) negStep b)
    [ pBeta
    , mkCong tyW2 (ktmCons tyTwo (KTm.case (KTm.var 0) ktmTT ktmFF) (ktmShift (KTm.snd hr))) (KTm.fst hr) (KProof.ax (KAxiom.d2Fst h recTm))
    , mkCong tyW2 (ktmCons tyTwo (KTm.case (ktmShift h) ktmTT ktmFF) (KTm.var 0)) (KTm.snd hr) (KProof.ax (KAxiom.d2Snd h recTm)) ]

private def pDupCandNil (b : KTm) : KProof :=
  pListCandNilFromBranches dupStep (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.fst (KTm.var 0)) (ktmCons tyTwo (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0)))) b

private def pDupCandCons (h t b : KTm) : KProof :=
  let recTm := KTm.iter (fList tyTwo) tyW2 t dupStep b
  let hr := KTm.pair h recTm
  let pBeta := pListCandConsFromBranches dupStep (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.fst (KTm.var 0)) (ktmCons tyTwo (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0)))) h t b
  pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair h t)) dupStep b)
    [ pBeta
    , mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (ktmCons tyTwo (KTm.var 0) (ktmShift (KTm.snd hr)))) (KTm.fst hr) (KProof.ax (KAxiom.d2Fst h recTm))
    , mkCong tyW2 (ktmCons tyTwo (ktmShift h) (ktmCons tyTwo (ktmShift h) (KTm.var 0))) (KTm.snd hr) (KProof.ax (KAxiom.d2Snd h recTm)) ]

private def pFalseRunCandZero (b : KTm) : KProof :=
  pN1CandZeroFromBranches falseRunStep (ktmNil tyTwo) (ktmCons tyTwo ktmFF (KTm.var 0)) b

private def pFalseRunCandSucc (k b : KTm) : KProof :=
  pN1CandSuccFromBranches falseRunStep (ktmNil tyTwo) (ktmCons tyTwo ktmFF (KTm.var 0)) k b

private def pKeepTTCandNil (b : KTm) : KProof :=
  pListCandNilFromBranches keepTTStep (ktmNil tyTwo)
    (KTm.case (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.var 1)))) b

private def pKeepTTCandCons (h t b : KTm) : KProof :=
  let recTm := KTm.iter (fList tyTwo) tyW2 t keepTTStep b
  let hr := KTm.pair h recTm
  let pBeta := pListCandConsFromBranches keepTTStep (ktmNil tyTwo)
    (KTm.case (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.var 1)))) h t b
  let h2 := ktmShift (ktmShift h)
  let r2 := ktmShift (ktmShift recTm)
  let r1 := ktmShift recTm
  let pCaseFst := pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair h t)) keepTTStep b)
    [ pBeta
    , mkCong tyW2 (KTm.case (KTm.var 0) (KTm.snd (KTm.pair h2 r2)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.pair h2 r2))))
        (KTm.fst hr) (KProof.ax (KAxiom.d2Fst h recTm)) ]
  let lhsFF := KTm.case ktmFF (KTm.snd (KTm.pair ktmFF r1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.pair ktmFF r1)))
  let rhsFF := KTm.case ktmFF r1 (ktmCons tyTwo ktmTT r1)
  let pFF := pEqChain tyW2 lhsFF
    [ KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit (KTm.snd (KTm.pair ktmFF r1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.pair ktmFF r1))))
    , KProof.ax (KAxiom.d2Snd ktmFF recTm)
    , mkEqSym tyW2 rhsFF (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit r1 (ktmCons tyTwo ktmTT r1))) ]
  let lhsTT := KTm.case ktmTT (KTm.snd (KTm.pair ktmTT r1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.pair ktmTT r1)))
  let rhsTT := KTm.case ktmTT r1 (ktmCons tyTwo ktmTT r1)
  let pTT := pEqChain tyW2 lhsTT
    [ KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (KTm.snd (KTm.pair ktmTT r1)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.pair ktmTT r1))))
    , mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (KTm.snd (KTm.pair ktmTT recTm)) (KProof.ax (KAxiom.d2Snd ktmTT recTm))
    , mkEqSym tyW2 rhsTT (KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit r1 (ktmCons tyTwo ktmTT r1))) ]
  let pTarget := mkTwoCases h
    (KFm.eq tyW2
      (KTm.case (KTm.var 0) (KTm.snd (KTm.pair (ktmShift (KTm.var 0)) r2)) (ktmCons tyTwo ktmTT (KTm.snd (KTm.pair (ktmShift (KTm.var 0)) r2))))
      (KTm.case (KTm.var 0) r2 (ktmCons tyTwo ktmTT r2)))
    pFF pTT
  pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 (KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair h t)) keepTTStep b)
    [ pCaseFst, pTarget ]

private def pCaseBitNorm (h : KTm) : KProof :=
  let pFF := pEqChain tyN1 (KTm.norm (KTm.case ktmFF ktmTT ktmFF))
    [ mkCong tyN1 (KTm.norm (KTm.var 0)) (KTm.case ktmFF ktmTT ktmFF) (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF))
    , pNormTT
    , mkEqSym tyN1 (KTm.norm ktmFF) pNormFF ]
  let pTT := pEqChain tyN1 (KTm.norm (KTm.case ktmTT ktmTT ktmFF))
    [ mkCong tyN1 (KTm.norm (KTm.var 0)) (KTm.case ktmTT ktmTT ktmFF) (KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit ktmTT ktmFF))
    , pNormFF
    , mkEqSym tyN1 (KTm.norm ktmTT) pNormTT ]
  mkTwoCases h (KFm.eq tyN1 (KTm.norm (KTm.case (KTm.var 0) ktmTT ktmFF)) (KTm.norm (KTm.var 0))) pFF pTT

-- ============================================================================
-- Module entries (with KProof.lemma chaining)
-- ============================================================================

-- Entry 0: n1_le_add_r : [tyN1, tyN1] |- H_n1_fm -> v0 <= v0 + v1
private def e0_le_add_r : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let phi := KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.add (KTm.var 1) (KTm.var 0))
  let pBase :=
    let h := KProof.hyp 0
    pSubEqR a (mkEqSym tyN1 (KTm.add a ktmZeroN1) (pAddZeroR h a)) (pSubRefl tyN1 a)
  let pStep :=
    let k := KTm.var 0
    let aS := KTm.var 1
    let ih := KProof.hyp 0
    let h := KProof.hyp 1
    let pLeS := pLeTrans aS (KTm.add aS k) (ktmSucc (KTm.add aS k)) ih (pLeSucc h (KTm.add aS k))
    pSubEqR aS (mkEqSym tyN1 (KTm.add aS (ktmSucc k)) (pAddSuccR h aS k)) pLeS
  let prf := KProof.impI H_n1_fm ((mkN1Ind b phi pBase pStep).getD KProof.topI)
  ⟨[tyN1, tyN1], KFm.imp H_n1_fm (KFm.sub tyN1 tyN1 a (KTm.add a b)), some Footprint.muIPV, prf⟩

-- Entry 1: neg_bits_nil : [] |- neg_bits (nil) = nil
private def e1_neg_bits_nil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let cand := iterStepCand (fList tyTwo) tyW2 (KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit) negStep nilTm
  let pCand := pNegCandNil nilTm
  let pCandN := mkEqSym tyN1 (KTm.norm cand) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCand)
  let pBnd := pSubEqL (KTm.norm nilTm) pCandN (pSubRefl tyN1 (KTm.norm nilTm))
  let pI1 := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 (KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit) negStep nilTm)) pBnd
  let prf := pEqChain tyW2 (neg_bits nilTm) [pI1, pCand]
  ⟨[], KFm.eq tyW2 (neg_bits nilTm) nilTm, some Footprint.muIPV, prf⟩

-- Entry 2: neg_bits_bnd_indep : [tyW2, tyW2, tyW2] |- ...
private def e2_neg_bnd_indep : KThmEntry :=
  let v := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x negStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    KFm.imp (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm x) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm x) (KTm.norm c2)))
      (KFm.and (KFm.eq tyW2 (it x c1) (it x c2)) (KFm.eq tyN1 (KTm.norm (it x c1)) (KTm.norm x)))
  let phi := mkPhi (KTm.var 0) (KTm.var 2) (KTm.var 3)
  let pNil :=
    let nilTm := ktmNil tyTwo
    let inlU := KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit
    let body :=
      let g := KProof.hyp 0
      let cand1 := iterStepCand (fList tyTwo) tyW2 inlU negStep b1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inlU negStep b2
      let c1 := pNegCandNil b1
      let c2 := pNegCandNil b2
      let le1 := pSubEqL (KTm.norm b1) (mkEqSym tyN1 (KTm.norm cand1) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 c1)) (KProof.andE1 g)
      let le2 := pSubEqL (KTm.norm b2) (mkEqSym tyN1 (KTm.norm cand2) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand2 c2)) (KProof.andE2 g)
      let u1 := pEqChain tyW2 (it nilTm b1) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU negStep b1)) le1, c1]
      let u2 := pEqChain tyW2 (it nilTm b2) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU negStep b2)) le2, c2]
      let eq12 := pEqChain tyW2 (it nilTm b1) [u1, mkEqSym tyW2 (it nilTm b2) u2]
      let eqN := mkCong tyN1 (KTm.norm (KTm.var 0)) (it nilTm b1) u1
      KProof.andI eq12 eqN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm nilTm) (KTm.norm b1)) (KFm.sub tyN1 tyN1 (KTm.norm nilTm) (KTm.norm b2))) body
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1 := KTm.var 3
    let c2 := KTm.var 4
    let ct := ktmCons tyTwo h t
    let inrP := KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair h t)
    let body :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let tLeCt := pTailNormLeCons h t
      let ihRes := KProof.impE ih (KProof.andI (pLeTrans (KTm.norm t) (KTm.norm ct) (KTm.norm c1) tLeCt (KProof.andE1 ant))
        (pLeTrans (KTm.norm t) (KTm.norm ct) (KTm.norm c2) tLeCt (KProof.andE2 ant)))
      let eqRec := KProof.andE1 ihRes
      let normRec1 := KProof.andE2 ihRes
      let cand1 := iterStepCand (fList tyTwo) tyW2 inrP negStep c1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inrP negStep c2
      let pc1 := pNegCandCons h t c1
      let pc2 := pNegCandCons h t c2
      let fh := KTm.case h ktmTT ktmFF
      let pCandNorm1 := pEqChain tyN1 (KTm.norm cand1)
        [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 pc1
        , pNormCons fh (it t c1)
        , mkCong tyN1 (pSuccN 3 (KTm.add (KTm.var 0) (ktmShift (KTm.norm (it t c1))))) (KTm.norm fh) (pCaseBitNorm h)
        , mkCong tyN1 (pSuccN 3 (KTm.add (ktmShift (KTm.norm h)) (KTm.var 0))) (KTm.norm (it t c1)) normRec1
        , mkEqSym tyN1 (KTm.norm ct) (pNormCons h t) ]
      let normRec2 := pEqChain tyN1 (KTm.norm (it t c2))
        [ mkCong tyN1 (KTm.norm (KTm.var 0)) (it t c2) (mkEqSym tyW2 (it t c1) eqRec)
        , normRec1 ]
      let pCandNorm2 := pEqChain tyN1 (KTm.norm cand2)
        [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand2 pc2
        , pNormCons fh (it t c2)
        , mkCong tyN1 (pSuccN 3 (KTm.add (KTm.var 0) (ktmShift (KTm.norm (it t c2))))) (KTm.norm fh) (pCaseBitNorm h)
        , mkCong tyN1 (pSuccN 3 (KTm.add (ktmShift (KTm.norm h)) (KTm.var 0))) (KTm.norm (it t c2)) normRec2
        , mkEqSym tyN1 (KTm.norm ct) (pNormCons h t) ]
      let le1 := pSubEqL (KTm.norm c1) (mkEqSym tyN1 (KTm.norm cand1) pCandNorm1) (KProof.andE1 ant)
      let le2 := pSubEqL (KTm.norm c2) (mkEqSym tyN1 (KTm.norm cand2) pCandNorm2) (KProof.andE2 ant)
      let u1Step := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrP negStep c1)) le1
      let u2Step := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrP negStep c2)) le2
      let u1 := pEqChain tyW2 (it ct c1) [u1Step, pc1]
      let u2 := pEqChain tyW2 (it ct c2) [u2Step, pc2]
      let eq12 := pEqChain tyW2 (it ct c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo (ktmShift fh) (KTm.var 0)) (it t c1) eqRec
        , mkEqSym tyW2 (it ct c2) u2 ]
      let eqN := pEqChain tyN1 (KTm.norm (it ct c1))
        [ mkCong tyN1 (KTm.norm (KTm.var 0)) (it ct c1) u1Step
        , pCandNorm1 ]
      KProof.andI eq12 eqN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm ct) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm ct) (KTm.norm c2))) body
  ⟨[tyW2, tyW2, tyW2], mkPhi v b1 b2, some Footprint.muIPV, (mkListInd tyTwo v phi pNil pCons).getD KProof.topI⟩

-- Entry 3: neg_bits_cons : [tyTwo, tyW2] |- neg_bits (cons v0 v1) = cons (.case v0 TT FF) (neg_bits v1)
private def e3_neg_bits_cons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let ct := ktmCons tyTwo h t
  let inrP := KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair h t)
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x negStep b
  let lem := KProof.impE (KProof.lemma 2 [t, ct, t]) (KProof.andI (pTailNormLeCons h t) (pSubRefl tyN1 (KTm.norm t)))
  let eqRec := KProof.andE1 lem
  let normRec := KProof.andE2 lem
  let cand := iterStepCand (fList tyTwo) tyW2 inrP negStep ct
  let pc := pNegCandCons h t ct
  let fh := KTm.case h ktmTT ktmFF
  let pCandNorm := pEqChain tyN1 (KTm.norm cand)
    [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc
    , pNormCons fh (it t ct)
    , mkCong tyN1 (pSuccN 3 (KTm.add (KTm.var 0) (ktmShift (KTm.norm (it t ct))))) (KTm.norm fh) (pCaseBitNorm h)
    , mkCong tyN1 (pSuccN 3 (KTm.add (ktmShift (KTm.norm h)) (KTm.var 0))) (KTm.norm (it t ct)) normRec
    , mkEqSym tyN1 (KTm.norm ct) (pNormCons h t) ]
  let le := pSubEqL (KTm.norm ct) (mkEqSym tyN1 (KTm.norm cand) pCandNorm) (pSubRefl tyN1 (KTm.norm ct))
  let prf := pEqChain tyW2 (neg_bits ct)
    [ KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrP negStep ct)) le
    , pc
    , mkCong tyW2 (ktmCons tyTwo (ktmShift fh) (KTm.var 0)) (it t ct) eqRec ]
  ⟨[tyTwo, tyW2], KFm.eq tyW2 (neg_bits ct) (ktmCons tyTwo fh (neg_bits t)), some Footprint.muIPV, prf⟩

-- Entry 4: dup_bits_nil : [] |- H_n1_fm -> dup_bits nil = nil
private def e4_dup_bits_nil : KThmEntry :=
  let hN1 := KProof.hyp 0
  let nilTm := ktmNil tyTwo
  let nilN := KTm.norm nilTm
  let pp := KTm.pair nilTm nilTm
  let inlU := KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit
  let pPair := pEqChain tyN1 (KTm.norm pp)
    [ KProof.ax (KAxiom.n2Pair nilTm nilTm)
    , mkCong tyN1 (ktmSucc (KTm.add (KTm.var 0) (ktmShift nilN))) nilN pNormNil
    , pAddSuccLAll ktmSucc 3 ktmZeroN1 nilN
    , mkCong tyN1 (pSuccN 4 (KTm.var 0)) (KTm.add ktmZeroN1 nilN) (KProof.ax (KAxiom.n1AddZero nilN)) ]
  let cand := iterStepCand (fList tyTwo) tyW2 inlU dupStep pp
  let pc := pDupCandNil pp
  let pCandLe := pSubEqL (KTm.norm pp) (mkEqSym tyN1 (KTm.norm cand) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc))
    (pSubEqR nilN (mkEqSym tyN1 (KTm.norm pp) pPair) (pLeSuccK hN1 4 nilN))
  let pI1 := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU dupStep pp)) pCandLe
  let prf := KProof.impI H_n1_fm (pEqChain tyW2 (dup_bits nilTm) [pI1, pc])
  ⟨[], KFm.imp H_n1_fm (KFm.eq tyW2 (dup_bits nilTm) nilTm), some Footprint.muIPV, prf⟩

-- Entry 5: dup_bits_bnd_indep : [tyW2, tyW2.prod tyW2, tyW2.prod tyW2] |- H_n1_fm -> ...
private def e5_dup_bnd_indep : KThmEntry :=
  let bTy := Ty.prod tyW2 tyW2
  let v := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x dupStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    KFm.imp (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm (KTm.pair x x)) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm (KTm.pair x x)) (KTm.norm c2)))
      (KFm.and (KFm.eq tyW2 (it x c1) (it x c2)) (KFm.eq tyN1 (pSuccN 4 (KTm.norm (it x c1))) (KTm.norm (KTm.pair x x))))
  let phi := mkPhi (KTm.var 0) (KTm.var 2) (KTm.var 3)
  let pNil :=
    let nilTm := ktmNil tyTwo
    let nilN := KTm.norm nilTm
    let pp := KTm.pair nilTm nilTm
    let inlU := KTm.inl Ty.one bTy KTm.unit
    let body :=
      let ant := KProof.hyp 0
      let hN1' := KProof.hyp 1
      let pPair := pEqChain tyN1 (KTm.norm pp)
        [ KProof.ax (KAxiom.n2Pair nilTm nilTm)
        , mkCong tyN1 (ktmSucc (KTm.add (KTm.var 0) (ktmShift nilN))) nilN pNormNil
        , pAddSuccLAll ktmSucc 3 ktmZeroN1 nilN
        , mkCong tyN1 (pSuccN 4 (KTm.var 0)) (KTm.add ktmZeroN1 nilN) (KProof.ax (KAxiom.n1AddZero nilN)) ]
      let cand1 := iterStepCand (fList tyTwo) tyW2 inlU dupStep b1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inlU dupStep b2
      let c1 := pDupCandNil b1
      let c2 := pDupCandNil b2
      let pBase1 := pSubEqL (KTm.norm pp) (mkEqSym tyN1 (KTm.norm cand1) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 c1))
        (pSubEqR nilN (mkEqSym tyN1 (KTm.norm pp) pPair) (pLeSuccK hN1' 4 nilN))
      let pBase2 := pSubEqL (KTm.norm pp) (mkEqSym tyN1 (KTm.norm cand2) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand2 c2))
        (pSubEqR nilN (mkEqSym tyN1 (KTm.norm pp) pPair) (pLeSuccK hN1' 4 nilN))
      let le1 := pLeTrans (KTm.norm cand1) (KTm.norm pp) (KTm.norm b1) pBase1 (KProof.andE1 ant)
      let le2 := pLeTrans (KTm.norm cand2) (KTm.norm pp) (KTm.norm b2) pBase2 (KProof.andE2 ant)
      let u1 := pEqChain tyW2 (it nilTm b1) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU dupStep b1)) le1, c1]
      let u2 := pEqChain tyW2 (it nilTm b2) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU dupStep b2)) le2, c2]
      let eq12 := pEqChain tyW2 (it nilTm b1) [u1, mkEqSym tyW2 (it nilTm b2) u2]
      let eqN := pEqChain tyN1 (pSuccN 4 (KTm.norm (it nilTm b1)))
        [ mkCong tyN1 (pSuccN 4 (KTm.norm (KTm.var 0))) (it nilTm b1) u1
        , mkEqSym tyN1 (KTm.norm pp) pPair ]
      KProof.andI eq12 eqN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm pp) (KTm.norm b1)) (KFm.sub tyN1 tyN1 (KTm.norm pp) (KTm.norm b2))) body
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1 := KTm.var 3
    let c2 := KTm.var 4
    let ct := ktmCons tyTwo h t
    let ctp := KTm.pair ct ct
    let tp := KTm.pair t t
    let inrP := KTm.inr Ty.one bTy (KTm.pair h t)
    let body :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let hN1 := KProof.hyp 2
      let pPairEq := pPairConsTwoNorm hN1 h t
      let pPairLe := pSubEqR (KTm.norm tp) (mkEqSym tyN1 (KTm.norm ctp) pPairEq) (pLeSuccK hN1 10 (KTm.norm tp))
      let ihRes := KProof.impE ih (KProof.andI (pLeTrans (KTm.norm tp) (KTm.norm ctp) (KTm.norm c1) pPairLe (KProof.andE1 ant))
        (pLeTrans (KTm.norm tp) (KTm.norm ctp) (KTm.norm c2) pPairLe (KProof.andE2 ant)))
      let eqRec := KProof.andE1 ihRes
      let normRec1 := KProof.andE2 ihRes
      let normRec2 := pEqChain tyN1 (pSuccN 4 (KTm.norm (it t c2)))
        [ mkCong tyN1 (pSuccN 4 (KTm.norm (KTm.var 0))) (it t c2) (mkEqSym tyW2 (it t c1) eqRec)
        , normRec1 ]
      let mkCandProof (ci : KTm) (normRecI : KProof) : KProof × KProof :=
        let recI := it t ci
        let candI := iterStepCand (fList tyTwo) tyW2 inrP dupStep ci
        let pcI := pDupCandCons h t ci
        let pCandNormI := pEqChain tyN1 (KTm.norm candI)
          [ mkCong tyN1 (KTm.norm (KTm.var 0)) candI pcI
          , pConsTwoNorm h (ktmCons tyTwo h recI)
          , mkCong tyN1 (pSuccN 5 (KTm.var 0)) (KTm.norm (ktmCons tyTwo h recI)) (pConsTwoNorm h recI) ]
        let pSucc4Cand := pEqChain tyN1 (pSuccN 4 (KTm.norm candI))
          [ mkCong tyN1 (pSuccN 4 (KTm.var 0)) (KTm.norm candI) pCandNormI
          , mkCong tyN1 (pSuccN 10 (KTm.var 0)) (pSuccN 4 (KTm.norm recI)) normRecI
          , mkEqSym tyN1 (KTm.norm ctp) pPairEq ]
        let pCandLe := pSubEqR (KTm.norm candI) pSucc4Cand (pLeSuccK hN1 4 (KTm.norm candI))
        (pcI, pCandLe)
      let (pc1, pCandLe1) := mkCandProof c1 normRec1
      let (pc2, pCandLe2) := mkCandProof c2 normRec2
      let cand1 := iterStepCand (fList tyTwo) tyW2 inrP dupStep c1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inrP dupStep c2
      let le1 := pLeTrans (KTm.norm cand1) (KTm.norm ctp) (KTm.norm c1) pCandLe1 (KProof.andE1 ant)
      let le2 := pLeTrans (KTm.norm cand2) (KTm.norm ctp) (KTm.norm c2) pCandLe2 (KProof.andE2 ant)
      let u1Step := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrP dupStep c1)) le1
      let u2Step := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrP dupStep c2)) le2
      let u1 := pEqChain tyW2 (it ct c1) [u1Step, pc1]
      let u2 := pEqChain tyW2 (it ct c2) [u2Step, pc2]
      let eq12 := pEqChain tyW2 (it ct c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo (ktmShift h) (ktmCons tyTwo (ktmShift h) (KTm.var 0))) (it t c1) eqRec
        , mkEqSym tyW2 (it ct c2) u2 ]
      let pCand1Inner := pEqChain tyN1 (KTm.norm cand1)
        [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 pc1
        , pConsTwoNorm h (ktmCons tyTwo h (it t c1))
        , mkCong tyN1 (pSuccN 5 (KTm.var 0)) (KTm.norm (ktmCons tyTwo h (it t c1))) (pConsTwoNorm h (it t c1)) ]
      let pCand1Eq := pEqChain tyN1 (pSuccN 4 (KTm.norm cand1))
        [ mkCong tyN1 (pSuccN 4 (KTm.var 0)) (KTm.norm cand1) pCand1Inner
        , mkCong tyN1 (pSuccN 10 (KTm.var 0)) (pSuccN 4 (KTm.norm (it t c1))) normRec1
        , mkEqSym tyN1 (KTm.norm ctp) pPairEq ]
      let eqN := pEqChain tyN1 (pSuccN 4 (KTm.norm (it ct c1)))
        [ mkCong tyN1 (pSuccN 4 (KTm.norm (KTm.var 0))) (it ct c1) u1Step
        , pCand1Eq ]
      KProof.andI eq12 eqN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm ctp) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm ctp) (KTm.norm c2))) body
  ⟨[tyW2, bTy, bTy], KFm.imp H_n1_fm (mkPhi v b1 b2), some Footprint.muIPV, KProof.impI H_n1_fm ((mkListInd tyTwo v phi pNil pCons).getD KProof.topI)⟩

-- Entry 6: dup_bits_cons : [tyTwo, tyW2] |- H_n1_fm -> dup_bits (cons v0 v1) = cons v0 (cons v0 (dup_bits v1))
private def e6_dup_bits_cons : KThmEntry :=
  let hN1 := KProof.hyp 0
  let h := KTm.var 0
  let t := KTm.var 1
  let ct := ktmCons tyTwo h t
  let ctp := KTm.pair ct ct
  let tp := KTm.pair t t
  let bTy := Ty.prod tyW2 tyW2
  let inrP := KTm.inr Ty.one bTy (KTm.pair h t)
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x dupStep b
  let pPairEq := pPairConsTwoNorm hN1 h t
  let pPairLe := pSubEqR (KTm.norm tp) (mkEqSym tyN1 (KTm.norm ctp) pPairEq) (pLeSuccK hN1 10 (KTm.norm tp))
  let lem := KProof.impE (KProof.impE (KProof.lemma 5 [t, ctp, tp]) hN1) (KProof.andI pPairLe (pSubRefl tyN1 (KTm.norm tp)))
  let eqRec := KProof.andE1 lem
  let normRec := KProof.andE2 lem
  let cand := iterStepCand (fList tyTwo) tyW2 inrP dupStep ctp
  let pc := pDupCandCons h t ctp
  let pCandNorm := pEqChain tyN1 (KTm.norm cand)
    [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc
    , pConsTwoNorm h (ktmCons tyTwo h (it t ctp))
    , mkCong tyN1 (pSuccN 5 (KTm.var 0)) (KTm.norm (ktmCons tyTwo h (it t ctp))) (pConsTwoNorm h (it t ctp)) ]
  let pSucc4Cand := pEqChain tyN1 (pSuccN 4 (KTm.norm cand))
    [ mkCong tyN1 (pSuccN 4 (KTm.var 0)) (KTm.norm cand) pCandNorm
    , mkCong tyN1 (pSuccN 10 (KTm.var 0)) (pSuccN 4 (KTm.norm (it t ctp))) normRec
    , mkEqSym tyN1 (KTm.norm ctp) pPairEq ]
  let pLe := pSubEqR (KTm.norm cand) pSucc4Cand (pLeSuccK hN1 4 (KTm.norm cand))
  let prf := pEqChain tyW2 (dup_bits ct)
    [ KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrP dupStep ctp)) pLe
    , pc
    , mkCong tyW2 (ktmCons tyTwo (ktmShift h) (ktmCons tyTwo (ktmShift h) (KTm.var 0))) (it t ctp) eqRec ]
  ⟨[tyTwo, tyW2], KFm.imp H_n1_fm (KFm.eq tyW2 (dup_bits ct) (ktmCons tyTwo h (ktmCons tyTwo h (dup_bits t)))), some Footprint.muIPV, KProof.impI H_n1_fm prf⟩

-- Entry 7: false_run_zero : [] |- H_n1_fm -> false_run zero = nil
private def e7_false_run_zero : KThmEntry :=
  let hN1 := KProof.hyp 0
  let nilTm := ktmNil tyTwo
  let nilN := KTm.norm nilTm
  let zN := KTm.norm ktmZeroN1
  let b0 := KTm.pair (KTm.pair ktmZeroN1 ktmZeroN1) ktmZeroN1
  let inlU := KTm.inl Ty.one tyN1 KTm.unit
  let pB0 := pEqChain tyN1 (KTm.norm b0)
    [ KProof.ax (KAxiom.n2Pair (KTm.pair ktmZeroN1 ktmZeroN1) ktmZeroN1)
    , mkCong tyN1 (ktmSucc (KTm.add (KTm.var 0) (ktmShift zN))) (KTm.norm (KTm.pair ktmZeroN1 ktmZeroN1))
        (KProof.ax (KAxiom.n2Pair ktmZeroN1 ktmZeroN1))
    , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (KTm.var 0) (ktmShift zN))) (ktmShift zN))) zN pNormZero
    , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (pSuccN 3 ktmZeroN1) (KTm.var 0))) (ktmShift zN))) zN pNormZero
    , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (pSuccN 3 ktmZeroN1) (pSuccN 3 ktmZeroN1))) (KTm.var 0))) zN pNormZero
    , pAddSuccLAll (fun x => ktmSucc (KTm.add (ktmSucc x) (pSuccN 3 ktmZeroN1))) 3 ktmZeroN1 (pSuccN 3 ktmZeroN1)
    , mkCong tyN1 (ktmSucc (KTm.add (pSuccN 4 (KTm.var 0)) (pSuccN 3 ktmZeroN1))) (KTm.add ktmZeroN1 (pSuccN 3 ktmZeroN1))
        (KProof.ax (KAxiom.n1AddZero (pSuccN 3 ktmZeroN1)))
    , pAddSuccLAll ktmSucc 7 ktmZeroN1 (pSuccN 3 ktmZeroN1)
    , mkCong tyN1 (pSuccN 8 (KTm.var 0)) (KTm.add ktmZeroN1 (pSuccN 3 ktmZeroN1)) (KProof.ax (KAxiom.n1AddZero (pSuccN 3 ktmZeroN1)))
    , mkCong tyN1 (pSuccN 8 (KTm.var 0)) (pSuccN 3 ktmZeroN1) (mkEqSym tyN1 nilN pNormNil) ]
  let cand := iterStepCand fN1 tyW2 inlU falseRunStep b0
  let pc := pFalseRunCandZero b0
  let pLe := pSubEqL (KTm.norm b0) (mkEqSym tyN1 (KTm.norm cand) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc))
    (pSubEqR nilN (mkEqSym tyN1 (KTm.norm b0) pB0) (pLeSuccK hN1 8 nilN))
  let pI1 := KProof.impE (KProof.ax (KAxiom.i1 fN1 tyW2 inlU falseRunStep b0)) pLe
  ⟨[], KFm.imp H_n1_fm (KFm.eq tyW2 (false_run ktmZeroN1) nilTm), some Footprint.muIPV, KProof.impI H_n1_fm (pEqChain tyW2 (false_run ktmZeroN1) [pI1, pc])⟩

-- Entry 8: false_run_bnd_indep : [tyN1, bTy, bTy] |- H_n1_fm -> ...
private def e8_false_run_bnd_indep : KThmEntry :=
  let bTy := Ty.prod (Ty.prod tyN1 tyN1) tyN1
  let bFn (x : KTm) : KTm := KTm.pair (KTm.pair x x) x
  let it (x b : KTm) := KTm.iter fN1 tyW2 x falseRunStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    KFm.imp (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm (bFn x)) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm (bFn x)) (KTm.norm c2)))
      (KFm.and (KFm.eq tyW2 (it x c1) (it x c2)) (KFm.eq tyN1 (pSuccN 8 (KTm.add (KTm.norm (it x c1)) x)) (KTm.norm (bFn x))))
  let phi := mkPhi (KTm.var 0) (KTm.var 2) (KTm.var 3)
  let pZero :=
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    let nilTm := ktmNil tyTwo
    let nilN := KTm.norm nilTm
    let zN := KTm.norm ktmZeroN1
    let b0 := bFn ktmZeroN1
    let inlU := KTm.inl Ty.one tyN1 KTm.unit
    let body :=
      let ant := KProof.hyp 0
      let hN1 := KProof.hyp 1
      let pB0 := pEqChain tyN1 (KTm.norm b0)
        [ KProof.ax (KAxiom.n2Pair (KTm.pair ktmZeroN1 ktmZeroN1) ktmZeroN1)
        , mkCong tyN1 (ktmSucc (KTm.add (KTm.var 0) (ktmShift zN))) (KTm.norm (KTm.pair ktmZeroN1 ktmZeroN1))
            (KProof.ax (KAxiom.n2Pair ktmZeroN1 ktmZeroN1))
        , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (KTm.var 0) (ktmShift zN))) (ktmShift zN))) zN pNormZero
        , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (pSuccN 3 ktmZeroN1) (KTm.var 0))) (ktmShift zN))) zN pNormZero
        , mkCong tyN1 (ktmSucc (KTm.add (ktmSucc (KTm.add (pSuccN 3 ktmZeroN1) (pSuccN 3 ktmZeroN1))) (KTm.var 0))) zN pNormZero
        , pAddSuccLAll (fun x => ktmSucc (KTm.add (ktmSucc x) (pSuccN 3 ktmZeroN1))) 3 ktmZeroN1 (pSuccN 3 ktmZeroN1)
        , mkCong tyN1 (ktmSucc (KTm.add (pSuccN 4 (KTm.var 0)) (pSuccN 3 ktmZeroN1))) (KTm.add ktmZeroN1 (pSuccN 3 ktmZeroN1))
            (KProof.ax (KAxiom.n1AddZero (pSuccN 3 ktmZeroN1)))
        , pAddSuccLAll ktmSucc 7 ktmZeroN1 (pSuccN 3 ktmZeroN1)
        , mkCong tyN1 (pSuccN 8 (KTm.var 0)) (KTm.add ktmZeroN1 (pSuccN 3 ktmZeroN1)) (KProof.ax (KAxiom.n1AddZero (pSuccN 3 ktmZeroN1)))
        , mkCong tyN1 (pSuccN 8 (KTm.var 0)) (pSuccN 3 ktmZeroN1) (mkEqSym tyN1 nilN pNormNil) ]
      let cand1 := iterStepCand fN1 tyW2 inlU falseRunStep b1
      let cand2 := iterStepCand fN1 tyW2 inlU falseRunStep b2
      let c1 := pFalseRunCandZero b1
      let c2 := pFalseRunCandZero b2
      let pNilEqB0 := pEqChain tyN1 (pSuccN 8 (KTm.add nilN ktmZeroN1))
        [ mkCong tyN1 (pSuccN 8 (KTm.var 0)) (KTm.add nilN ktmZeroN1) (pAddZeroR hN1 nilN)
        , mkEqSym tyN1 (KTm.norm b0) pB0 ]
      let pBaseLe1 := pSubEqL (KTm.norm b0) (mkEqSym tyN1 (KTm.norm cand1) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 c1))
        (pSubEqR nilN (mkEqSym tyN1 (KTm.norm b0) pB0) (pLeSuccK hN1 8 nilN))
      let pBaseLe2 := pSubEqL (KTm.norm b0) (mkEqSym tyN1 (KTm.norm cand2) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand2 c2))
        (pSubEqR nilN (mkEqSym tyN1 (KTm.norm b0) pB0) (pLeSuccK hN1 8 nilN))
      let le1 := pLeTrans (KTm.norm cand1) (KTm.norm b0) (KTm.norm b1) pBaseLe1 (KProof.andE1 ant)
      let le2 := pLeTrans (KTm.norm cand2) (KTm.norm b0) (KTm.norm b2) pBaseLe2 (KProof.andE2 ant)
      let u1 := pEqChain tyW2 (it ktmZeroN1 b1) [KProof.impE (KProof.ax (KAxiom.i1 fN1 tyW2 inlU falseRunStep b1)) le1, c1]
      let u2 := pEqChain tyW2 (it ktmZeroN1 b2) [KProof.impE (KProof.ax (KAxiom.i1 fN1 tyW2 inlU falseRunStep b2)) le2, c2]
      let eq12 := pEqChain tyW2 (it ktmZeroN1 b1) [u1, mkEqSym tyW2 (it ktmZeroN1 b2) u2]
      let eqN := pEqChain tyN1 (pSuccN 8 (KTm.add (KTm.norm (it ktmZeroN1 b1)) ktmZeroN1))
        [ mkCong tyN1 (pSuccN 8 (KTm.add (KTm.norm (KTm.var 0)) ktmZeroN1)) (it ktmZeroN1 b1) u1
        , pNilEqB0 ]
      KProof.andI eq12 eqN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm b0) (KTm.norm b1)) (KFm.sub tyN1 tyN1 (KTm.norm b0) (KTm.norm b2))) body
  let pSucc :=
    let k := KTm.var 0
    let c1 := KTm.var 2
    let c2 := KTm.var 3
    let sk := ktmSucc k
    let inrK := KTm.inr Ty.one tyN1 k
    let body :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let hN1 := KProof.hyp 2
      let pBkEq := pTriplePairSuccNorm hN1 k
      let pBkLe := pSubEqR (KTm.norm (bFn k)) (mkEqSym tyN1 (KTm.norm (bFn sk)) pBkEq) (pLeSuccK hN1 6 (KTm.norm (bFn k)))
      let ihRes := KProof.impE ih (KProof.andI (pLeTrans (KTm.norm (bFn k)) (KTm.norm (bFn sk)) (KTm.norm c1) pBkLe (KProof.andE1 ant))
        (pLeTrans (KTm.norm (bFn k)) (KTm.norm (bFn sk)) (KTm.norm c2) pBkLe (KProof.andE2 ant)))
      let eqRec := KProof.andE1 ihRes
      let normRec1 := KProof.andE2 ihRes
      let normRec2 := pEqChain tyN1 (pSuccN 8 (KTm.add (KTm.norm (it k c2)) k))
        [ mkCong tyN1 (pSuccN 8 (KTm.add (KTm.norm (KTm.var 0)) (ktmShift k))) (it k c2) (mkEqSym tyW2 (it k c1) eqRec)
        , normRec1 ]
      let mkCandProof (ci : KTm) (normRecI : KProof) : KProof × KProof :=
        let recI := it k ci
        let candI := iterStepCand fN1 tyW2 inrK falseRunStep ci
        let pcI := pFalseRunCandSucc k ci
        let pCandNormI := pEqChain tyN1 (KTm.norm candI)
          [ mkCong tyN1 (KTm.norm (KTm.var 0)) candI pcI
          , pConsTwoNorm ktmFF recI ]
        let pSucc8 := pEqChain tyN1 (pSuccN 8 (KTm.add (KTm.norm candI) sk))
          [ mkCong tyN1 (pSuccN 8 (KTm.add (KTm.var 0) (ktmShift sk))) (KTm.norm candI) pCandNormI
          , pAddSuccLAll (pSuccN 8) 5 (KTm.norm recI) sk
          , pAddSuccRAll hN1 (pSuccN 13) 1 (KTm.norm recI) k
          , mkCong tyN1 (pSuccN 6 (KTm.var 0)) (pSuccN 8 (KTm.add (KTm.norm recI) k)) normRecI
          , mkEqSym tyN1 (KTm.norm (bFn sk)) pBkEq ]
        let pCandLeAdd := KProof.impE (KProof.lemma 0 [KTm.norm candI, sk]) hN1
        let pCandLe8 := pLeTrans (KTm.norm candI) (KTm.add (KTm.norm candI) sk) (pSuccN 8 (KTm.add (KTm.norm candI) sk))
          pCandLeAdd (pLeSuccK hN1 8 (KTm.add (KTm.norm candI) sk))
        let pCandLe := pSubEqR (KTm.norm candI) pSucc8 pCandLe8
        (pcI, pCandLe)
      let (pc1, pCandLe1) := mkCandProof c1 normRec1
      let (pc2, pCandLe2) := mkCandProof c2 normRec2
      let cand1 := iterStepCand fN1 tyW2 inrK falseRunStep c1
      let cand2 := iterStepCand fN1 tyW2 inrK falseRunStep c2
      let le1 := pLeTrans (KTm.norm cand1) (KTm.norm (bFn sk)) (KTm.norm c1) pCandLe1 (KProof.andE1 ant)
      let le2 := pLeTrans (KTm.norm cand2) (KTm.norm (bFn sk)) (KTm.norm c2) pCandLe2 (KProof.andE2 ant)
      let u1Step := KProof.impE (KProof.ax (KAxiom.i1 fN1 tyW2 inrK falseRunStep c1)) le1
      let u2Step := KProof.impE (KProof.ax (KAxiom.i1 fN1 tyW2 inrK falseRunStep c2)) le2
      let u1 := pEqChain tyW2 (it sk c1) [u1Step, pc1]
      let u2 := pEqChain tyW2 (it sk c2) [u2Step, pc2]
      let eq12 := pEqChain tyW2 (it sk c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo ktmFF (KTm.var 0)) (it k c1) eqRec
        , mkEqSym tyW2 (it sk c2) u2 ]
      let pCand1Inner := pEqChain tyN1 (KTm.norm cand1)
        [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 pc1
        , pConsTwoNorm ktmFF (it k c1) ]
      let pCand1Norm := pEqChain tyN1 (pSuccN 8 (KTm.add (KTm.norm cand1) sk))
        [ mkCong tyN1 (pSuccN 8 (KTm.add (KTm.var 0) (ktmShift sk))) (KTm.norm cand1) pCand1Inner
        , pAddSuccLAll (pSuccN 8) 5 (KTm.norm (it k c1)) sk
        , pAddSuccRAll hN1 (pSuccN 13) 1 (KTm.norm (it k c1)) k
        , mkCong tyN1 (pSuccN 6 (KTm.var 0)) (pSuccN 8 (KTm.add (KTm.norm (it k c1)) k)) normRec1
        , mkEqSym tyN1 (KTm.norm (bFn sk)) pBkEq ]
      let eqN := pEqChain tyN1 (pSuccN 8 (KTm.add (KTm.norm (it sk c1)) sk))
        [ mkCong tyN1 (pSuccN 8 (KTm.add (KTm.norm (KTm.var 0)) (ktmShift sk))) (it sk c1) u1Step
        , pCand1Norm ]
      KProof.andI eq12 eqN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm (bFn sk)) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm (bFn sk)) (KTm.norm c2))) body
  ⟨[tyN1, bTy, bTy], KFm.imp H_n1_fm (mkPhi (KTm.var 0) (KTm.var 1) (KTm.var 2)), some Footprint.muIPV,
    KProof.impI H_n1_fm ((mkN1Ind (KTm.var 0) phi pZero pSucc).getD KProof.topI)⟩

-- Entry 9: false_run_succ : [tyN1] |- H_n1_fm -> false_run (succ v0) = cons FF (false_run v0)
private def e9_false_run_succ : KThmEntry :=
  let hN1 := KProof.hyp 0
  let k := KTm.var 0
  let sk := ktmSucc k
  let inrK := KTm.inr Ty.one tyN1 k
  let bFn (x : KTm) : KTm := KTm.pair (KTm.pair x x) x
  let it (x b : KTm) := KTm.iter fN1 tyW2 x falseRunStep b
  let pBkEq := pTriplePairSuccNorm hN1 k
  let pBkLe := pSubEqR (KTm.norm (bFn k)) (mkEqSym tyN1 (KTm.norm (bFn sk)) pBkEq) (pLeSuccK hN1 6 (KTm.norm (bFn k)))
  let lem := KProof.impE (KProof.impE (KProof.lemma 8 [k, bFn sk, bFn k]) hN1) (KProof.andI pBkLe (pSubRefl tyN1 (KTm.norm (bFn k))))
  let eqRec := KProof.andE1 lem
  let normRec := KProof.andE2 lem
  let cand := iterStepCand fN1 tyW2 inrK falseRunStep (bFn sk)
  let pc := pFalseRunCandSucc k (bFn sk)
  let pCandNorm := pEqChain tyN1 (KTm.norm cand)
    [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc
    , pConsTwoNorm ktmFF (it k (bFn sk)) ]
  let pSucc8 := pEqChain tyN1 (pSuccN 8 (KTm.add (KTm.norm cand) sk))
    [ mkCong tyN1 (pSuccN 8 (KTm.add (KTm.var 0) (ktmShift sk))) (KTm.norm cand) pCandNorm
    , pAddSuccLAll (pSuccN 8) 5 (KTm.norm (it k (bFn sk))) sk
    , pAddSuccRAll hN1 (pSuccN 13) 1 (KTm.norm (it k (bFn sk))) k
    , mkCong tyN1 (pSuccN 6 (KTm.var 0)) (pSuccN 8 (KTm.add (KTm.norm (it k (bFn sk))) k)) normRec
    , mkEqSym tyN1 (KTm.norm (bFn sk)) pBkEq ]
  let pCandLeAdd := KProof.impE (KProof.lemma 0 [KTm.norm cand, sk]) hN1
  let pCandLe8 := pLeTrans (KTm.norm cand) (KTm.add (KTm.norm cand) sk) (pSuccN 8 (KTm.add (KTm.norm cand) sk))
    pCandLeAdd (pLeSuccK hN1 8 (KTm.add (KTm.norm cand) sk))
  let pCandLe := pSubEqR (KTm.norm cand) pSucc8 pCandLe8
  let prf := pEqChain tyW2 (false_run sk)
    [ KProof.impE (KProof.ax (KAxiom.i1 fN1 tyW2 inrK falseRunStep (bFn sk))) pCandLe
    , pc
    , mkCong tyW2 (ktmCons tyTwo ktmFF (KTm.var 0)) (it k (bFn sk)) eqRec ]
  ⟨[tyN1], KFm.imp H_n1_fm (KFm.eq tyW2 (false_run sk) (ktmCons tyTwo ktmFF (false_run k))), some Footprint.muIPV, KProof.impI H_n1_fm prf⟩

-- Entry 10: keep_tt_nil : [] |- keep_tt nil = nil
private def e10_keep_tt_nil : KThmEntry :=
  let nilTm := ktmNil tyTwo
  let inlU := KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit
  let cand := iterStepCand (fList tyTwo) tyW2 inlU keepTTStep nilTm
  let pCand := pKeepTTCandNil nilTm
  let pCandN := mkEqSym tyN1 (KTm.norm cand) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCand)
  let pBnd := pSubEqL (KTm.norm nilTm) pCandN (pSubRefl tyN1 (KTm.norm nilTm))
  let pI1 := KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU keepTTStep nilTm)) pBnd
  ⟨[], KFm.eq tyW2 (keep_tt nilTm) nilTm, some Footprint.muIPV, pEqChain tyW2 (keep_tt nilTm) [pI1, pCand]⟩

-- Entry 11: keep_tt_bnd_indep : [tyW2, tyW2, tyW2] |- H_n1_fm -> ...
private def e11_keep_tt_bnd_indep : KThmEntry :=
  let v := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x keepTTStep b
  let mkPhi (x c1 c2 : KTm) : KFm :=
    KFm.imp (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm x) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm x) (KTm.norm c2)))
      (KFm.and (KFm.eq tyW2 (it x c1) (it x c2)) (KFm.sub tyN1 tyN1 (KTm.norm (it x c1)) (KTm.norm x)))
  let phi := mkPhi (KTm.var 0) (KTm.var 2) (KTm.var 3)
  let pNil :=
    let nilTm := ktmNil tyTwo
    let inlU := KTm.inl Ty.one (Ty.prod tyTwo tyW2) KTm.unit
    let body :=
      let ant := KProof.hyp 0
      let cand1 := iterStepCand (fList tyTwo) tyW2 inlU keepTTStep b1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inlU keepTTStep b2
      let c1 := pKeepTTCandNil b1
      let c2 := pKeepTTCandNil b2
      let le1 := pSubEqL (KTm.norm b1) (mkEqSym tyN1 (KTm.norm cand1) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand1 c1)) (KProof.andE1 ant)
      let le2 := pSubEqL (KTm.norm b2) (mkEqSym tyN1 (KTm.norm cand2) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand2 c2)) (KProof.andE2 ant)
      let u1 := pEqChain tyW2 (it nilTm b1) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU keepTTStep b1)) le1, c1]
      let u2 := pEqChain tyW2 (it nilTm b2) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inlU keepTTStep b2)) le2, c2]
      let eq12 := pEqChain tyW2 (it nilTm b1) [u1, mkEqSym tyW2 (it nilTm b2) u2]
      let leN := pSubEqL (KTm.norm nilTm) (mkEqSym tyN1 (KTm.norm (it nilTm b1)) (mkCong tyN1 (KTm.norm (KTm.var 0)) (it nilTm b1) u1))
        (pSubRefl tyN1 (KTm.norm nilTm))
      KProof.andI eq12 leN
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm nilTm) (KTm.norm b1)) (KFm.sub tyN1 tyN1 (KTm.norm nilTm) (KTm.norm b2))) body
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1 := KTm.var 3
    let c2 := KTm.var 4
    let pFF :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let cFF := ktmCons tyTwo ktmFF t
      let inrFF := KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair ktmFF t)
      let tLeCt := pTailNormLeCons ktmFF t
      let ihRes := KProof.impE ih (KProof.andI (pLeTrans (KTm.norm t) (KTm.norm cFF) (KTm.norm c1) tLeCt (KProof.andE1 ant))
        (pLeTrans (KTm.norm t) (KTm.norm cFF) (KTm.norm c2) tLeCt (KProof.andE2 ant)))
      let eqRec := KProof.andE1 ihRes
      let normRec1 := KProof.andE2 ihRes
      let normRec2 := pSubEqL (KTm.norm t) (mkCong tyN1 (KTm.norm (KTm.var 0)) (it t c1) eqRec) normRec1
      let candEq (ci : KTm) : KProof :=
        pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 inrFF keepTTStep ci)
          [ pKeepTTCandCons ktmFF t ci
          , KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit (ktmShift (it t ci)) (ktmCons tyTwo ktmTT (ktmShift (it t ci)))) ]
      let pc1 := candEq c1
      let pc2 := candEq c2
      let cand1 := iterStepCand (fList tyTwo) tyW2 inrFF keepTTStep c1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inrFF keepTTStep c2
      let candLe (ci : KTm) (nri : KProof) : KProof :=
        let candI := iterStepCand (fList tyTwo) tyW2 inrFF keepTTStep ci
        let pT := pLeTrans (KTm.norm (it t ci)) (KTm.norm t) (KTm.norm cFF) nri tLeCt
        pSubEqL (KTm.norm cFF) (mkEqSym tyN1 (KTm.norm candI) (mkCong tyN1 (KTm.norm (KTm.var 0)) candI (candEq ci))) pT
      let le1 := pLeTrans (KTm.norm cand1) (KTm.norm cFF) (KTm.norm c1) (candLe c1 normRec1) (KProof.andE1 ant)
      let le2 := pLeTrans (KTm.norm cand2) (KTm.norm cFF) (KTm.norm c2) (candLe c2 normRec2) (KProof.andE2 ant)
      let u1 := pEqChain tyW2 (it cFF c1) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrFF keepTTStep c1)) le1, pc1]
      let u2 := pEqChain tyW2 (it cFF c2) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrFF keepTTStep c2)) le2, pc2]
      let eq12 := pEqChain tyW2 (it cFF c1) [u1, eqRec, mkEqSym tyW2 (it cFF c2) u2]
      let leN := pLeTrans (KTm.norm (it cFF c1)) (KTm.norm t) (KTm.norm cFF)
        (pSubEqL (KTm.norm t) (mkEqSym tyN1 (KTm.norm (it cFF c1)) (mkCong tyN1 (KTm.norm (KTm.var 0)) (it cFF c1) u1)) normRec1)
        tLeCt
      KProof.andI eq12 leN
    let pTT :=
      let ant := KProof.hyp 0
      let ih := KProof.hyp 1
      let hN1 := KProof.hyp 2
      let cTT := ktmCons tyTwo ktmTT t
      let inrTT := KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair ktmTT t)
      let tLeCt := pTailNormLeCons ktmTT t
      let ihRes := KProof.impE ih (KProof.andI (pLeTrans (KTm.norm t) (KTm.norm cTT) (KTm.norm c1) tLeCt (KProof.andE1 ant))
        (pLeTrans (KTm.norm t) (KTm.norm cTT) (KTm.norm c2) tLeCt (KProof.andE2 ant)))
      let eqRec := KProof.andE1 ihRes
      let normRec1 := KProof.andE2 ihRes
      let normRec2 := pSubEqL (KTm.norm t) (mkCong tyN1 (KTm.norm (KTm.var 0)) (it t c1) eqRec) normRec1
      let candEq (ci : KTm) : KProof :=
        pEqChain tyW2 (iterStepCand (fList tyTwo) tyW2 inrTT keepTTStep ci)
          [ pKeepTTCandCons ktmTT t ci
          , KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmShift (it t ci)) (ktmCons tyTwo ktmTT (ktmShift (it t ci)))) ]
      let pc1 := candEq c1
      let pc2 := candEq c2
      let cand1 := iterStepCand (fList tyTwo) tyW2 inrTT keepTTStep c1
      let cand2 := iterStepCand (fList tyTwo) tyW2 inrTT keepTTStep c2
      let candLe (ci : KTm) (nri : KProof) : KProof :=
        let candI := iterStepCand (fList tyTwo) tyW2 inrTT keepTTStep ci
        let pConsLe := pSuccLeK hN1 5 (KTm.norm (it t ci)) (KTm.norm t) nri
        let pLHS := pEqChain tyN1 (KTm.norm candI)
          [ mkCong tyN1 (KTm.norm (KTm.var 0)) candI (candEq ci)
          , pConsTwoNorm ktmTT (it t ci) ]
        pSubEqL (KTm.norm cTT) (mkEqSym tyN1 (KTm.norm candI) pLHS)
          (pSubEqR (pSuccN 5 (KTm.norm (it t ci))) (mkEqSym tyN1 (KTm.norm cTT) (pConsTwoNorm ktmTT t)) pConsLe)
      let le1 := pLeTrans (KTm.norm cand1) (KTm.norm cTT) (KTm.norm c1) (candLe c1 normRec1) (KProof.andE1 ant)
      let le2 := pLeTrans (KTm.norm cand2) (KTm.norm cTT) (KTm.norm c2) (candLe c2 normRec2) (KProof.andE2 ant)
      let u1 := pEqChain tyW2 (it cTT c1) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrTT keepTTStep c1)) le1, pc1]
      let u2 := pEqChain tyW2 (it cTT c2) [KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrTT keepTTStep c2)) le2, pc2]
      let eq12 := pEqChain tyW2 (it cTT c1)
        [ u1
        , mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (it t c1) eqRec
        , mkEqSym tyW2 (it cTT c2) u2 ]
      let leN := pSubEqL (KTm.norm cTT) (mkEqSym tyN1 (KTm.norm (it cTT c1)) (pEqChain tyN1 (KTm.norm (it cTT c1))
          [ mkCong tyN1 (KTm.norm (KTm.var 0)) (it cTT c1) u1
          , pConsTwoNorm ktmTT (it t c1) ]))
        (pSubEqR (pSuccN 5 (KTm.norm (it t c1))) (mkEqSym tyN1 (KTm.norm cTT) (pConsTwoNorm ktmTT t))
          (pSuccLeK hN1 5 (KTm.norm (it t c1)) (KTm.norm t) normRec1))
      KProof.andI eq12 leN
    let fullMotive :=
      let cx := ktmCons tyTwo (KTm.var 0) (ktmShift t)
      KFm.imp (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm cx) (KTm.norm (ktmShift c1))) (KFm.sub tyN1 tyN1 (KTm.norm cx) (KTm.norm (ktmShift c2))))
        (KFm.and (KFm.eq tyW2 (it cx (ktmShift c1)) (it cx (ktmShift c2))) (KFm.sub tyN1 tyN1 (KTm.norm (it cx (ktmShift c1))) (KTm.norm cx)))
    mkTwoCases h fullMotive
      (KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm (ktmCons tyTwo ktmFF t)) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm (ktmCons tyTwo ktmFF t)) (KTm.norm c2))) pFF)
      (KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (KTm.norm (ktmCons tyTwo ktmTT t)) (KTm.norm c1)) (KFm.sub tyN1 tyN1 (KTm.norm (ktmCons tyTwo ktmTT t)) (KTm.norm c2))) pTT)
  ⟨[tyW2, tyW2, tyW2], KFm.imp H_n1_fm (mkPhi v b1 b2), some Footprint.muIPV, KProof.impI H_n1_fm ((mkListInd tyTwo v phi pNil pCons).getD KProof.topI)⟩

-- Entry 12: keep_tt_cons : [tyTwo, tyW2] |- H_n1_fm -> keep_tt (cons v0 v1) = .case v0 (shift (keep_tt v1)) (cons TT (shift (keep_tt v1)))
private def e12_keep_tt_cons : KThmEntry :=
  let hN1 := KProof.hyp 0
  let h := KTm.var 0
  let t := KTm.var 1
  let ct := ktmCons tyTwo h t
  let it (x b : KTm) := KTm.iter (fList tyTwo) tyW2 x keepTTStep b
  let pFF :=
    let cFF := ktmCons tyTwo ktmFF t
    let lemFF := KProof.impE (KProof.impE (KProof.lemma 11 [t, cFF, t]) hN1) (KProof.andI (pTailNormLeCons ktmFF t) (pSubRefl tyN1 (KTm.norm t)))
    let eqRec := KProof.andE1 lemFF
    let normRec := KProof.andE2 lemFF
    let inrFF := KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair ktmFF t)
    let cand := iterStepCand (fList tyTwo) tyW2 inrFF keepTTStep cFF
    let pc := pEqChain tyW2 cand
      [ pKeepTTCandCons ktmFF t cFF
      , KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit (ktmShift (it t cFF)) (ktmCons tyTwo ktmTT (ktmShift (it t cFF)))) ]
    let pLe := pSubEqL (KTm.norm cFF) (mkEqSym tyN1 (KTm.norm cand) (mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc))
      (pLeTrans (KTm.norm (it t cFF)) (KTm.norm t) (KTm.norm cFF) normRec (pTailNormLeCons ktmFF t))
    let pLHS := pEqChain tyW2 (keep_tt cFF)
      [ KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrFF keepTTStep cFF)) pLe
      , pc
      , eqRec ]
    let rhsFF := KTm.case ktmFF (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t)))
    let pRHS := KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t))))
    pEqChain tyW2 (keep_tt cFF) [pLHS, mkEqSym tyW2 rhsFF pRHS]
  let pTT :=
    let cTT := ktmCons tyTwo ktmTT t
    let lemTT := KProof.impE (KProof.impE (KProof.lemma 11 [t, cTT, t]) hN1) (KProof.andI (pTailNormLeCons ktmTT t) (pSubRefl tyN1 (KTm.norm t)))
    let eqRec := KProof.andE1 lemTT
    let normRec := KProof.andE2 lemTT
    let inrTT := KTm.inr Ty.one (Ty.prod tyTwo tyW2) (KTm.pair ktmTT t)
    let cand := iterStepCand (fList tyTwo) tyW2 inrTT keepTTStep cTT
    let pc := pEqChain tyW2 cand
      [ pKeepTTCandCons ktmTT t cTT
      , KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmShift (it t cTT)) (ktmCons tyTwo ktmTT (ktmShift (it t cTT)))) ]
    let pCandNorm := pEqChain tyN1 (KTm.norm cand)
      [ mkCong tyN1 (KTm.norm (KTm.var 0)) cand pc
      , pConsTwoNorm ktmTT (it t cTT) ]
    let pLe := pSubEqL (KTm.norm cTT) (mkEqSym tyN1 (KTm.norm cand) pCandNorm)
      (pSubEqR (pSuccN 5 (KTm.norm (it t cTT))) (mkEqSym tyN1 (KTm.norm cTT) (pConsTwoNorm ktmTT t))
        (pSuccLeK hN1 5 (KTm.norm (it t cTT)) (KTm.norm t) normRec))
    let pLHS := pEqChain tyW2 (keep_tt cTT)
      [ KProof.impE (KProof.ax (KAxiom.i1 (fList tyTwo) tyW2 inrTT keepTTStep cTT)) pLe
      , pc
      , mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (it t cTT) eqRec ]
    let rhsTT := KTm.case ktmTT (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t)))
    let pRHS := KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t))))
    pEqChain tyW2 (keep_tt cTT) [pLHS, mkEqSym tyW2 rhsTT pRHS]
  let motive :=
    let cx := ktmCons tyTwo (KTm.var 0) (ktmShift t)
    let rhsT := ktmShift (keep_tt (ktmShift t))
    KFm.eq tyW2 (keep_tt cx) (KTm.case (KTm.var 0) rhsT (ktmCons tyTwo ktmTT rhsT))
  ⟨[tyTwo, tyW2], KFm.imp H_n1_fm (KFm.eq tyW2 (keep_tt ct) (KTm.case h (ktmShift (keep_tt t)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt t))))), some Footprint.muIPV,
    KProof.impI H_n1_fm (mkTwoCases h motive pFF pTT)⟩

-- Entry 13: d4_comp : [tyN1] |- H_n1_fm -> keep_tt (dup_bits (neg_bits (false_run v0))) = neg_bits (false_run (v0 + v0))
private def e13_d4_comp : KThmEntry :=
  let lhs (x : KTm) := keep_tt (dup_bits (neg_bits (false_run x)))
  let rhs (x : KTm) := neg_bits (false_run (KTm.add x x))
  let phi := KFm.eq tyW2 (lhs (KTm.var 0)) (rhs (KTm.var 0))
  let pBase :=
    let hN1 := KProof.hyp 0
    let pLHS := pEqChain tyW2 (lhs ktmZeroN1)
      [ mkCong tyW2 (keep_tt (dup_bits (neg_bits (KTm.var 0)))) (false_run ktmZeroN1) (KProof.impE (KProof.lemma 7 []) hN1)
      , mkCong tyW2 (keep_tt (dup_bits (KTm.var 0))) (neg_bits (ktmNil tyTwo)) (KProof.lemma 1 [])
      , mkCong tyW2 (keep_tt (KTm.var 0)) (dup_bits (ktmNil tyTwo)) (KProof.impE (KProof.lemma 4 []) hN1)
      , KProof.lemma 10 [] ]
    let pRHS := pEqChain tyW2 (rhs ktmZeroN1)
      [ mkCong tyW2 (neg_bits (false_run (KTm.var 0))) (KTm.add ktmZeroN1 ktmZeroN1) (KProof.ax (KAxiom.n1AddZero ktmZeroN1))
      , mkCong tyW2 (neg_bits (KTm.var 0)) (false_run ktmZeroN1) (KProof.impE (KProof.lemma 7 []) hN1)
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
    let fhFF := KTm.case ktmFF ktmTT ktmFF
    let ktmTTdn := ktmCons tyTwo ktmTT dnfrk
    let pLHS := pEqChain tyW2 (lhs sk)
      [ mkCong tyW2 (keep_tt (dup_bits (neg_bits (KTm.var 0)))) (false_run sk) (KProof.impE (KProof.lemma 9 [k]) hN1)
      , mkCong tyW2 (keep_tt (dup_bits (KTm.var 0))) (neg_bits (ktmCons tyTwo ktmFF frk)) (KProof.lemma 3 [ktmFF, frk])
      , mkCong tyW2 (keep_tt (dup_bits (ktmCons tyTwo (KTm.var 0) (ktmShift nfrk)))) fhFF (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF))
      , mkCong tyW2 (keep_tt (KTm.var 0)) (dup_bits (ktmCons tyTwo ktmTT nfrk)) (KProof.impE (KProof.lemma 6 [ktmTT, nfrk]) hN1)
      , KProof.impE (KProof.lemma 12 [ktmTT, ktmTTdn]) hN1
      , KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmShift (keep_tt ktmTTdn)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt ktmTTdn))))
      , mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (keep_tt ktmTTdn) (KProof.impE (KProof.lemma 12 [ktmTT, dnfrk]) hN1)
      , mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (KTm.case ktmTT (ktmShift (keep_tt dnfrk)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt dnfrk))))
          (KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit (ktmShift (keep_tt dnfrk)) (ktmCons tyTwo ktmTT (ktmShift (keep_tt dnfrk)))))
      , mkCong tyW2 (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmTT (KTm.var 0))) (keep_tt dnfrk) ih ]
    let pAdd2 := pEqChain tyN1 (KTm.add sk sk)
      [ KProof.ax (KAxiom.n1AddSucc k sk)
      , mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.add k sk) (pAddSuccR hN1 k k) ]
    let kk := KTm.add k k
    let frkk := false_run kk
    let cfrkk := ktmCons tyTwo ktmFF frkk
    let pRHS := pEqChain tyW2 (rhs sk)
      [ mkCong tyW2 (neg_bits (false_run (KTm.var 0))) (KTm.add sk sk) pAdd2
      , mkCong tyW2 (neg_bits (KTm.var 0)) (false_run (ktmSucc (ktmSucc kk))) (KProof.impE (KProof.lemma 9 [ktmSucc kk]) hN1)
      , mkCong tyW2 (neg_bits (ktmCons tyTwo ktmFF (KTm.var 0))) (false_run (ktmSucc kk)) (KProof.impE (KProof.lemma 9 [kk]) hN1)
      , KProof.lemma 3 [ktmFF, cfrkk]
      , mkCong tyW2 (ktmCons tyTwo (KTm.var 0) (ktmShift (neg_bits cfrkk))) fhFF (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF))
      , mkCong tyW2 (ktmCons tyTwo ktmTT (KTm.var 0)) (neg_bits cfrkk) (KProof.lemma 3 [ktmFF, frkk])
      , mkCong tyW2 (ktmCons tyTwo ktmTT (ktmCons tyTwo (KTm.var 0) (ktmShift (neg_bits frkk)))) fhFF (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF)) ]
    pEqChain tyW2 (lhs sk) [pLHS, mkEqSym tyW2 (rhs sk) pRHS]
  ⟨[tyN1], KFm.imp H_n1_fm (KFm.eq tyW2 (lhs (KTm.var 0)) (rhs (KTm.var 0))), some Footprint.muIPV,
    KProof.impI H_n1_fm ((mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI)⟩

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

private def mkEnv (e : KThmEntry) : EnvEntry :=
  { ctx := e.ctx, goal := e.goal, fp := Footprint.muIPV }

private def env0 : List EnvEntry := []
private def env1 : List EnvEntry := env0 ++ [mkEnv e0_le_add_r]
private def env2 : List EnvEntry := env1 ++ [mkEnv e1_neg_bits_nil]
private def env3 : List EnvEntry := env2 ++ [mkEnv e2_neg_bnd_indep]
private def env4 : List EnvEntry := env3 ++ [mkEnv e3_neg_bits_cons]
private def env5 : List EnvEntry := env4 ++ [mkEnv e4_dup_bits_nil]
private def env6 : List EnvEntry := env5 ++ [mkEnv e5_dup_bnd_indep]
private def env7 : List EnvEntry := env6 ++ [mkEnv e6_dup_bits_cons]
private def env8 : List EnvEntry := env7 ++ [mkEnv e7_false_run_zero]
private def env9 : List EnvEntry := env8 ++ [mkEnv e8_false_run_bnd_indep]
private def env10 : List EnvEntry := env9 ++ [mkEnv e9_false_run_succ]
private def env11 : List EnvEntry := env10 ++ [mkEnv e10_keep_tt_nil]
private def env12 : List EnvEntry := env11 ++ [mkEnv e11_keep_tt_bnd_indep]
private def env13 : List EnvEntry := env12 ++ [mkEnv e12_keep_tt_cons]

private theorem chk0 : (checkEntry env0 e0_le_add_r).isSome = true := rfl
private theorem chk1 : (checkEntry env1 e1_neg_bits_nil).isSome = true := rfl
private theorem chk2 : (checkEntry env2 e2_neg_bnd_indep).isSome = true := rfl
private theorem chk3 : (checkEntry env3 e3_neg_bits_cons).isSome = true := rfl
private theorem chk4 : (checkEntry env4 e4_dup_bits_nil).isSome = true := rfl
private theorem chk5 : (checkEntry env5 e5_dup_bnd_indep).isSome = true := rfl
private theorem chk6 : (checkEntry env6 e6_dup_bits_cons).isSome = true := rfl
private theorem chk7 : (checkEntry env7 e7_false_run_zero).isSome = true := rfl
private theorem chk8 : (checkEntry env8 e8_false_run_bnd_indep).isSome = true := rfl
private theorem chk9 : (checkEntry env9 e9_false_run_succ).isSome = true := rfl
private theorem chk10 : (checkEntry env10 e10_keep_tt_nil).isSome = true := rfl
private theorem chk11 : (checkEntry env11 e11_keep_tt_bnd_indep).isSome = true := rfl
private theorem chk12 : (checkEntry env12 e12_keep_tt_cons).isSome = true := rfl
private theorem chk13 : (checkEntry env13 e13_d4_comp).isSome = true := rfl

private theorem d4Valid : ModuleValid d4Module :=
  checkModule_sound d4Module rfl

-- ============================================================================
-- Discharge H_n1_fm at NDPrv level and export required theorems
-- ============================================================================

private theorem hN1All : NDPrv Footprint.muIPV [] [] H_n1_fm :=
  let p0 : NDPrv Footprint.muIPV [] [] fmAddZeroR := NDPrv.forallI (by rfl) n1_add_zero_r
  let p1 : NDPrv Footprint.muIPV [] [] fmAddSuccR := NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) n1_add_succ_r)
  let p2 : NDPrv Footprint.muIPV [] [] fmAddComm := NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) n1_add_comm)
  let p3 : NDPrv Footprint.muIPV [] [] fmLeZero := NDPrv.forallI (by rfl) n1_le_zero
  let p4 : NDPrv Footprint.muIPV [] [] fmLeSucc := NDPrv.forallI (by rfl) n1_le_succ
  let p5 : NDPrv Footprint.muIPV [] [] fmSuccLe := NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) n1_succ_le_mono)
  NDPrv.andI p0 (NDPrv.andI p1 (NDPrv.andI p2 (NDPrv.andI p3 (NDPrv.andI p4 p5))))

private theorem dischargeHN1 {G : Ctx} {phi : KFm} (hG : wfCtx G = true)
    (p : NDPrv Footprint.muIPV G [] (KFm.imp H_n1_fm phi)) : NDPrv Footprint.muIPV G [] phi :=
  let hN1G : NDPrv Footprint.muIPV G [] H_n1_fm :=
    ndInstArgs [] (by rfl) (by rfl) hN1All hG (by rfl)
  NDPrv.impE p hN1G rfl

theorem neg_bits_nil : NDPrv Footprint.muIPV [] [] (KFm.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d4Valid.2.1.2.2

theorem neg_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] []
    (KFm.eq tyW2 (neg_bits (ktmCons tyTwo (KTm.var 0) (KTm.var 1))) (ktmCons tyTwo (KTm.case (KTm.var 0) ktmTT ktmFF) (neg_bits (KTm.var 1)))) :=
  d4Valid.2.2.2.1.2.2

theorem dup_bits_nil : NDPrv Footprint.muIPV [] [] (KFm.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.1.2.2

theorem dup_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] []
    (KFm.eq tyW2 (dup_bits (ktmCons tyTwo (KTm.var 0) (KTm.var 1))) (ktmCons tyTwo (KTm.var 0) (ktmCons tyTwo (KTm.var 0) (dup_bits (KTm.var 1))))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.1.2.2

theorem false_run_zero : NDPrv Footprint.muIPV [] [] (KFm.eq tyW2 (false_run ktmZeroN1) (ktmNil tyTwo)) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.1.2.2

theorem false_run_succ : NDPrv Footprint.muIPV [tyN1] []
    (KFm.eq tyW2 (false_run (ktmSucc (KTm.var 0))) (ktmCons tyTwo ktmFF (false_run (KTm.var 0)))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.2.2.1.2.2

theorem keep_tt_nil : NDPrv Footprint.muIPV [] [] (KFm.eq tyW2 (keep_tt (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d4Valid.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem keep_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] []
    (KFm.eq tyW2 (keep_tt (ktmCons tyTwo (KTm.var 0) (KTm.var 1)))
      (KTm.case (KTm.var 0) (ktmShift (keep_tt (KTm.var 1))) (ktmCons tyTwo ktmTT (ktmShift (keep_tt (KTm.var 1)))))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem d4_comp : NDPrv Footprint.muIPV [tyN1] []
    (KFm.eq tyW2 (keep_tt (dup_bits (neg_bits (false_run (KTm.var 0))))) (neg_bits (false_run (KTm.add (KTm.var 0) (KTm.var 0))))) :=
  dischargeHN1 rfl d4Valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
