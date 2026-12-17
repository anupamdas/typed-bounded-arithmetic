import MuPVLean
open MuPVLean

private def rhStep : KTm :=
  KTm.case (KTm.var 0) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0)))

private def right_height_bounded (t b : KTm) : KTm :=
  KTm.iter fPureTree tyN1 t rhStep b

def right_height (t : KTm) : KTm :=
  right_height_bounded t t.norm

-- Entry 0: [tyN1] |- v0 <= succ v0
private def n1LeSuccProof : KProof :=
  let v0 := KTm.var 0
  let pRefl := (mkSubReflOfTy tyN1 v0).getD (KProof.hyp 0)
  let pInr := (KProof.ax (KAxiom.s3R Ty.one v0 v0)).andE2.impE (KProof.orI2 KFm.bot pRefl)
  (KProof.ax (KAxiom.s4 fN1 v0 (KTm.inr Ty.one tyN1 v0))).andE2.impE
    (KProof.orI2 (KFm.eq tyN1 v0 (ktmSucc v0)) pInr)

private def n1LeSuccEntry : KThmEntry :=
  { ctx := [tyN1]
  , goal := KFm.sub tyN1 tyN1 (KTm.var 0) (ktmSucc (KTm.var 0))
  , budget := some Footprint.muIPV
  , proof := n1LeSuccProof }

-- Entry 1: [tyN1] |- 0 <= v0
private def n1LeZeroProof : KProof :=
  let v0 := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0)
  let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD (KProof.hyp 0)
  let pStep := (KProof.ax (KAxiom.s5Trans ktmZeroN1 v0 (ktmSucc v0))).impE
    (KProof.andI (KProof.hyp 0) (KProof.lemma 0 [v0]))
  (mkN1Ind v0 phi pBase pStep).getD (KProof.hyp 0)

private def n1LeZeroEntry : KThmEntry :=
  { ctx := [tyN1]
  , goal := KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0)
  , budget := some Footprint.muIPV
  , proof := n1LeZeroProof }

-- Entry 2: [tyN1, tyN1] |- v0 <= v1 -> (v0 = v1 \/ succ v0 <= v1)
private def n1LeDichotomyProof : KProof :=
  let phi := KFm.imp (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 0))
    (KFm.or (KFm.eq tyN1 (KTm.var 1) (KTm.var 0)) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (KTm.var 0)))
  let pBaseGoal := KFm.or (KFm.eq tyN1 (KTm.var 0) ktmZeroN1) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) ktmZeroN1)
  let pBase :=
    KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) ktmZeroN1)
      (KProof.orE ((KProof.ax (KAxiom.s4 fN1 (KTm.var 0) (KTm.inl Ty.one tyN1 KTm.unit))).andE1.impE (KProof.hyp 0))
        (KProof.orI1 (KProof.hyp 0) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) ktmZeroN1))
        (KProof.orE ((KProof.ax (KAxiom.s3L tyN1 (KTm.var 0) KTm.unit)).andE1.impE (KProof.hyp 0))
          (KProof.botE pBaseGoal (KProof.hyp 0))
          (KProof.botE pBaseGoal ((KProof.ax (KAxiom.s1 (KTm.var 0))).andE1.impE (KProof.hyp 0)))))
  let pStepGoal := KFm.or (KFm.eq tyN1 (KTm.var 1) (ktmSucc (KTm.var 0))) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0)))
  let pReflSucc := (mkSubReflOfTy tyN1 (ktmSucc (KTm.var 0))).getD (KProof.hyp 0)
  let pStepLeft :=
    KProof.orI2 (KFm.eq tyN1 (KTm.var 1) (ktmSucc (KTm.var 0)))
      (KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1)))
        (mkEqSym tyN1 (KTm.var 1) (KProof.hyp 0)) pReflSucc)
  let pStepRight :=
    KProof.orI2 (KFm.eq tyN1 (KTm.var 1) (ktmSucc (KTm.var 0)))
      ((KProof.ax (KAxiom.s5Trans (ktmSucc (KTm.var 1)) (KTm.var 0) (ktmSucc (KTm.var 0)))).impE
        (KProof.andI (KProof.hyp 0) (KProof.lemma 0 [KTm.var 0])))
  let pStep :=
    KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 1) (ktmSucc (KTm.var 0)))
      (KProof.orE ((KProof.ax (KAxiom.s4 fN1 (KTm.var 1) (KTm.inr Ty.one tyN1 (KTm.var 0)))).andE1.impE (KProof.hyp 0))
        (KProof.orI1 (KProof.hyp 0) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0))))
        (KProof.orE ((KProof.ax (KAxiom.s3R Ty.one (KTm.var 1) (KTm.var 0))).andE1.impE (KProof.hyp 0))
          (KProof.botE pStepGoal (KProof.hyp 0))
          (KProof.orE ((KProof.hyp 3).impE (KProof.hyp 0)) pStepLeft pStepRight)))
  (mkN1Ind (KTm.var 1) phi pBase pStep).getD (KProof.hyp 0)

private def n1LeDichotomyEntry : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := KFm.imp (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1))
      (KFm.or (KFm.eq tyN1 (KTm.var 0) (KTm.var 1)) (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (KTm.var 1)))
  , budget := some Footprint.muIPV
  , proof := n1LeDichotomyProof }

-- Entry 3: [tyN1, tyN1] |- v0 <= v1 -> succ v0 <= succ v1
private def n1SuccLeMonoProof : KProof :=
  let pRefl := (mkSubReflOfTy tyN1 (ktmSucc (KTm.var 0))).getD (KProof.hyp 0)
  KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1))
    (KProof.orE ((KProof.lemma 2 [KTm.var 0, KTm.var 1]).impE (KProof.hyp 0))
      (KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0))) (KProof.hyp 0) pRefl)
      ((KProof.ax (KAxiom.s5Trans (ktmSucc (KTm.var 0)) (KTm.var 1) (ktmSucc (KTm.var 1)))).impE
        (KProof.andI (KProof.hyp 0) (KProof.lemma 0 [KTm.var 1]))))

private def n1SuccLeMonoEntry : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := KFm.imp (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1))
      (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1)))
  , budget := some Footprint.muIPV
  , proof := n1SuccLeMonoProof }

-- Entry 4: [tyN1, tyN1] |- v1 <= v0 + v1
private def n1LeAddRProof : KProof :=
  let phi := KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.add (KTm.var 0) (KTm.var 2))
  let pRefl := (mkSubReflOfTy tyN1 (KTm.var 1)).getD (KProof.hyp 0)
  let pBase :=
    KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.var 0))
      (mkEqSym tyN1 (KTm.add ktmZeroN1 (KTm.var 1)) (KProof.ax (KAxiom.n1AddZero (KTm.var 1)))) pRefl
  let pStepTrans :=
    (KProof.ax (KAxiom.s5Trans (KTm.var 2) (KTm.add (KTm.var 0) (KTm.var 2)) (ktmSucc (KTm.add (KTm.var 0) (KTm.var 2))))).impE
      (KProof.andI (KProof.hyp 0) (KProof.lemma 0 [KTm.add (KTm.var 0) (KTm.var 2)]))
  let pStep :=
    KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 3) (KTm.var 0))
      (mkEqSym tyN1 (KTm.add (ktmSucc (KTm.var 0)) (KTm.var 2)) (KProof.ax (KAxiom.n1AddSucc (KTm.var 0) (KTm.var 2)))) pStepTrans
  (mkN1Ind (KTm.var 0) phi pBase pStep).getD (KProof.hyp 0)

private def n1LeAddREntry : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.add (KTm.var 0) (KTm.var 1))
  , budget := some Footprint.muIPV
  , proof := n1LeAddRProof }

-- Entry 5: [tyN1] |- right_height_bounded ktmLeaf v0 = 0
private def rhBoundedLeafProof : KProof :=
  let vLeaf := KTm.inl Ty.one (tyPureTree.prod tyPureTree) KTm.unit
  let b := KTm.var 0
  let iterB := KTm.iter fPureTree tyN1 (KTm.var 0) rhStep (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vLeaf [iterB]
  let cand := iterStepCand fPureTree tyN1 vLeaf rhStep b
  let pMap1 := KProof.ax (KAxiom.d5SumL Ty.one (Ty.prod (Ty.var 0) (Ty.var 0)) [tyPureTree] [iterB] KTm.unit)
  let pMap2 := KProof.ax (KAxiom.d5One [tyPureTree] [iterB])
  let pMap2Cong := mkCong (Ty.sum Ty.one (tyN1.prod tyN1))
    (KTm.inl Ty.one (tyN1.prod tyN1) (KTm.var 0))
    (KTm.map Ty.one [tyPureTree] KTm.unit [iterB]) pMap2
  let pMappedEq := mkEqTrans (Ty.sum Ty.one (tyN1.prod tyN1)) mapped pMap1 pMap2Cong
  let pCand1 := mkCong tyN1 (ktmSubst0 (KTm.var 0) rhStep) mapped pMappedEq
  let pCand2 := KProof.ax (KAxiom.d3BetaL (tyN1.prod tyN1) KTm.unit ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0))))
  let pCandEqZero := mkEqTrans tyN1 cand pCand1 pCand2
  let pZeroLeB := KProof.lemma 1 [b]
  let pCandLeB := KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift b)) (mkEqSym tyN1 cand pCandEqZero) pZeroLeB
  let pNormLe := (KProof.ax (KAxiom.s5NormMono cand b)).impE pCandLeB
  let pI1 := (KProof.ax (KAxiom.i1 fPureTree tyN1 vLeaf rhStep b)).impE pNormLe
  mkEqTrans tyN1 (right_height_bounded ktmLeaf b) pI1 pCandEqZero

private def rhBoundedLeafEntry : KThmEntry :=
  { ctx := [tyN1]
  , goal := KFm.eq tyN1 (right_height_bounded ktmLeaf (KTm.var 0)) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := rhBoundedLeafProof }

-- Entry 6: [tyPureTree, tyPureTree] |- succ (norm v1) <= norm (node v0 v1)
private def rNormSuccLeNodeProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  let s := KTm.add l.norm r.norm
  let pLeSum := KProof.lemma 4 [l.norm, r.norm]
  let pSuccMono := (KProof.lemma 3 [r.norm, s]).impE pLeSum
  let pS1 := KProof.lemma 0 [ktmSucc s]
  let pS2 := KProof.lemma 0 [ktmSucc (ktmSucc s)]
  let pLeS2 := (KProof.ax (KAxiom.s5Trans (ktmSucc r.norm) (ktmSucc s) (ktmSucc (ktmSucc s)))).impE
    (KProof.andI pSuccMono pS1)
  let pLeS3 := (KProof.ax (KAxiom.s5Trans (ktmSucc r.norm) (ktmSucc (ktmSucc s)) (ktmSucc (ktmSucc (ktmSucc s))))).impE
    (KProof.andI pLeS2 pS2)
  let inrPair := KTm.inr Ty.one (tyPureTree.prod tyPureTree) (KTm.pair l r)
  let pN1 := KProof.ax (KAxiom.n2In fPureTree inrPair)
  let pN2 := KProof.ax (KAxiom.n2Inr Ty.one (KTm.pair l r))
  let pN2c := mkCong tyN1 (ktmSucc (KTm.var 0)) inrPair.norm pN2
  let pN3 := KProof.ax (KAxiom.n2Pair l r)
  let pN3c := mkCong tyN1 (ktmSucc (ktmSucc (KTm.var 0))) (KTm.pair l r).norm pN3
  let pNodeNormEq := mkEqTrans tyN1 (ktmNode l r).norm pN1 (mkEqTrans tyN1 (ktmSucc inrPair.norm) pN2c pN3c)
  KProof.eqE (KFm.sub tyN1 tyN1 (ktmSucc (ktmShift r.norm)) (KTm.var 0))
    (mkEqSym tyN1 (ktmNode l r).norm pNodeNormEq) pLeS3

private def rNormSuccLeNodeEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree]
  , goal := KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1).norm) (ktmNode (KTm.var 0) (KTm.var 1)).norm
  , budget := some Footprint.muIPV
  , proof := rNormSuccLeNodeProof }

-- Entry 7: [tyPureTree, tyPureTree] |- norm v1 <= norm (node v0 v1)
private def rNormLeNodeProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  (KProof.ax (KAxiom.s5Trans r.norm (ktmSucc r.norm) (ktmNode l r).norm)).impE
    (KProof.andI (KProof.lemma 0 [r.norm]) (KProof.lemma 6 [l, r]))

private def rNormLeNodeEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree]
  , goal := KFm.sub tyN1 tyN1 (KTm.var 1).norm (ktmNode (KTm.var 0) (KTm.var 1)).norm
  , budget := some Footprint.muIPV
  , proof := rNormLeNodeProof }

-- Entry 8: [tyPureTree, tyPureTree, tyN1] |- (rh_b r B <= r.norm /\ (node l r).norm <= B) -> rh_b (node l r) B = succ (rh_b r B)
private def rhUnfoldBoundedProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b := KTm.var 2
  let vNode := KTm.inr Ty.one (tyPureTree.prod tyPureTree) (KTm.pair l r)
  let iterB := KTm.iter fPureTree tyN1 (KTm.var 0) rhStep (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vNode [iterB]
  let cand := iterStepCand fPureTree tyN1 vNode rhStep b
  let mapL := KTm.map (Ty.var 0) [tyPureTree] l [iterB]
  let mapR := KTm.map (Ty.var 0) [tyPureTree] r [iterB]
  let mapPair := KTm.map (Ty.prod (Ty.var 0) (Ty.var 0)) [tyPureTree] (KTm.pair l r) [iterB]
  let pMap1 := KProof.ax (KAxiom.d5SumR Ty.one (Ty.prod (Ty.var 0) (Ty.var 0)) [tyPureTree] [iterB] (KTm.pair l r))
  let pMap2 := KProof.ax (KAxiom.d5Prod (Ty.var 0) (Ty.var 0) [tyPureTree] [iterB] l r)
  let pMapL := KProof.ax (KAxiom.d5Var [tyPureTree] [iterB] 0 l)
  let pMapR := KProof.ax (KAxiom.d5Var [tyPureTree] [iterB] 0 r)
  let pPair1 := mkCong (tyN1.prod tyN1) (KTm.pair (KTm.var 0) (ktmShift mapR)) mapL pMapL
  let pPair2 := mkCong (tyN1.prod tyN1) (KTm.pair (ktmShift (right_height_bounded l b)) (KTm.var 0)) mapR pMapR
  let pPair := mkEqTrans (tyN1.prod tyN1) (KTm.pair mapL mapR) pPair1 pPair2
  let pMap23 := mkEqTrans (tyN1.prod tyN1) mapPair pMap2 pPair
  let pInrCong := mkCong (Ty.sum Ty.one (tyN1.prod tyN1))
    (KTm.inr Ty.one (tyN1.prod tyN1) (KTm.var 0)) mapPair pMap23
  let pMappedEq := mkEqTrans (Ty.sum Ty.one (tyN1.prod tyN1)) mapped pMap1 pInrCong
  let pCand1 := mkCong tyN1 (ktmSubst0 (KTm.var 0) rhStep) mapped pMappedEq
  let pairLR := KTm.pair (right_height_bounded l b) (right_height_bounded r b)
  let caseTerm := KTm.case (KTm.inr Ty.one (tyN1.prod tyN1) pairLR) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0)))
  let pCand2 := KProof.ax (KAxiom.d3BetaR Ty.one pairLR ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0))))
  let pCand3 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.snd pairLR)
    (KProof.ax (KAxiom.d2Snd (right_height_bounded l b) (right_height_bounded r b)))
  let pCandEq := mkEqTrans tyN1 cand pCand1 (mkEqTrans tyN1 caseTerm pCand2 pCand3)
  let ante := KFm.and (KFm.sub tyN1 tyN1 (right_height_bounded r b) r.norm) (KFm.sub tyN1 tyN1 (ktmNode l r).norm b)
  let pSuccLe := (KProof.lemma 3 [right_height_bounded r b, r.norm]).impE (KProof.andE1 (KProof.hyp 0))
  let pSuccLeNode := (KProof.ax (KAxiom.s5Trans (ktmSucc (right_height_bounded r b)) (ktmSucc r.norm) (ktmNode l r).norm)).impE
    (KProof.andI pSuccLe (KProof.lemma 6 [l, r]))
  let pSuccLeB := (KProof.ax (KAxiom.s5Trans (ktmSucc (right_height_bounded r b)) (ktmNode l r).norm b)).impE
    (KProof.andI pSuccLeNode (KProof.andE2 (KProof.hyp 0)))
  let pCandLeB := KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift b)) (mkEqSym tyN1 cand pCandEq) pSuccLeB
  let pNormLe := (KProof.ax (KAxiom.s5NormMono cand b)).impE pCandLeB
  let pI1 := (KProof.ax (KAxiom.i1 fPureTree tyN1 vNode rhStep b)).impE pNormLe
  KProof.impI ante (mkEqTrans tyN1 (right_height_bounded (ktmNode l r) b) pI1 pCandEq)

private def rhUnfoldBoundedEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree, tyN1]
  , goal := KFm.imp
      (KFm.and (KFm.sub tyN1 tyN1 (right_height_bounded (KTm.var 1) (KTm.var 2)) (KTm.var 1).norm)
               (KFm.sub tyN1 tyN1 (ktmNode (KTm.var 0) (KTm.var 1)).norm (KTm.var 2)))
      (KFm.eq tyN1 (right_height_bounded (ktmNode (KTm.var 0) (KTm.var 1)) (KTm.var 2))
                   (ktmSucc (right_height_bounded (KTm.var 1) (KTm.var 2))))
  , budget := some Footprint.muIPV
  , proof := rhUnfoldBoundedProof }

-- Entry 9: [tyPureTree, tyN1] |- v0.norm <= v1 -> rh_b v0 v1 <= v0.norm
private def rhBoundedLeNormProof : KProof :=
  let phi := KFm.imp (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2))
    (KFm.sub tyN1 tyN1 (right_height_bounded (KTm.var 0) (KTm.var 2)) (KTm.var 0).norm)
  let pLeaf :=
    KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 1))
      (KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift ktmLeaf.norm))
        (mkEqSym tyN1 (right_height_bounded ktmLeaf (KTm.var 1)) (KProof.lemma 5 [KTm.var 1]))
        (KProof.lemma 1 [ktmLeaf.norm]))
  let r := KTm.var 0
  let l := KTm.var 1
  let b := KTm.var 3
  let pRLeB := (KProof.ax (KAxiom.s5Trans r.norm (ktmNode l r).norm b)).impE
    (KProof.andI (KProof.lemma 7 [l, r]) (KProof.hyp 0))
  let pRhRLe := (KProof.hyp 1).impE pRLeB
  let pUnf := (KProof.lemma 8 [l, r, b]).impE (KProof.andI pRhRLe (KProof.hyp 0))
  let pSuccMono := (KProof.lemma 3 [right_height_bounded r b, r.norm]).impE pRhRLe
  let pSuccLeNode := (KProof.ax (KAxiom.s5Trans (ktmSucc (right_height_bounded r b)) (ktmSucc r.norm) (ktmNode l r).norm)).impE
    (KProof.andI pSuccMono (KProof.lemma 6 [l, r]))
  let pNodeBody :=
    KProof.impI (KFm.sub tyN1 tyN1 (ktmNode l r).norm b)
      (KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift (ktmNode l r).norm))
        (mkEqSym tyN1 (right_height_bounded (ktmNode l r) b) pUnf)
        pSuccLeNode)
  (mkPureTreeInd (KTm.var 0) phi pLeaf pNodeBody).getD (KProof.hyp 0)

private def rhBoundedLeNormEntry : KThmEntry :=
  { ctx := [tyPureTree, tyN1]
  , goal := KFm.imp (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1))
      (KFm.sub tyN1 tyN1 (right_height_bounded (KTm.var 0) (KTm.var 1)) (KTm.var 0).norm)
  , budget := some Footprint.muIPV
  , proof := rhBoundedLeNormProof }

-- Entry 10: [tyPureTree, tyN1, tyN1] |- (v0.norm <= v1 /\ v1 <= v2) -> rh_b v0 v1 = rh_b v0 v2
private def rhBoundedBoundIndepProof : KProof :=
  let phi := KFm.imp
    (KFm.and (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2)) (KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.var 3)))
    (KFm.eq tyN1 (right_height_bounded (KTm.var 0) (KTm.var 2)) (right_height_bounded (KTm.var 0) (KTm.var 3)))
  let pLeaf :=
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 1)) (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2)))
      (mkEqTrans tyN1 (right_height_bounded ktmLeaf (KTm.var 1))
        (KProof.lemma 5 [KTm.var 1])
        (mkEqSym tyN1 (right_height_bounded ktmLeaf (KTm.var 2)) (KProof.lemma 5 [KTm.var 2])))
  let r := KTm.var 0
  let l := KTm.var 1
  let b1 := KTm.var 3
  let b2 := KTm.var 4
  let pNodeB1 := KProof.andE1 (KProof.hyp 0)
  let pB1B2 := KProof.andE2 (KProof.hyp 0)
  let pNodeB2 := (KProof.ax (KAxiom.s5Trans (ktmNode l r).norm b1 b2)).impE (KProof.andI pNodeB1 pB1B2)
  let pRB1 := (KProof.ax (KAxiom.s5Trans r.norm (ktmNode l r).norm b1)).impE (KProof.andI (KProof.lemma 7 [l, r]) pNodeB1)
  let pRB2 := (KProof.ax (KAxiom.s5Trans r.norm b1 b2)).impE (KProof.andI pRB1 pB1B2)
  let pIH := (KProof.hyp 1).impE (KProof.andI pRB1 pB1B2)
  let pLe1 := (KProof.lemma 9 [r, b1]).impE pRB1
  let pLe2 := (KProof.lemma 9 [r, b2]).impE pRB2
  let pUnf1 := (KProof.lemma 8 [l, r, b1]).impE (KProof.andI pLe1 pNodeB1)
  let pUnf2 := mkEqSym tyN1 (right_height_bounded (ktmNode l r) b2)
    ((KProof.lemma 8 [l, r, b2]).impE (KProof.andI pLe2 pNodeB2))
  let pSuccEq := mkCong tyN1 (ktmSucc (KTm.var 0)) (right_height_bounded r b1) pIH
  let pNodeBody :=
    KProof.impI (KFm.and (KFm.sub tyN1 tyN1 (ktmNode l r).norm b1) (KFm.sub tyN1 tyN1 b1 b2))
      (mkEqTrans tyN1 (right_height_bounded (ktmNode l r) b1) pUnf1
        (mkEqTrans tyN1 (ktmSucc (right_height_bounded r b1)) pSuccEq pUnf2))
  (mkPureTreeInd (KTm.var 0) phi pLeaf pNodeBody).getD (KProof.hyp 0)

private def rhBoundedBoundIndepEntry : KThmEntry :=
  { ctx := [tyPureTree, tyN1, tyN1]
  , goal := KFm.imp
      (KFm.and (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1)) (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2)))
      (KFm.eq tyN1 (right_height_bounded (KTm.var 0) (KTm.var 1)) (right_height_bounded (KTm.var 0) (KTm.var 2)))
  , budget := some Footprint.muIPV
  , proof := rhBoundedBoundIndepProof }

-- Entry 11: [] |- right_height ktmLeaf = 0
private def rightHeightLeafEntry : KThmEntry :=
  { ctx := []
  , goal := KFm.eq tyN1 (right_height ktmLeaf) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := KProof.lemma 5 [ktmLeaf.norm] }

-- Entry 12: [tyPureTree, tyPureTree] |- right_height (ktmNode v0 v1) = succ (right_height v1)
private def rightHeightNodeProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b := (ktmNode l r).norm
  let pRLeB := KProof.lemma 7 [l, r]
  let pRhRLe := (KProof.lemma 9 [r, b]).impE pRLeB
  let pBRefl := (mkSubReflOfTy tyN1 b).getD (KProof.hyp 0)
  let pUnf := (KProof.lemma 8 [l, r, b]).impE (KProof.andI pRhRLe pBRefl)
  let pRRefl := (mkSubReflOfTy tyN1 r.norm).getD (KProof.hyp 0)
  let pIndep := (KProof.lemma 10 [r, r.norm, b]).impE (KProof.andI pRRefl pRLeB)
  let pSuccCong := mkCong tyN1 (ktmSucc (KTm.var 0)) (right_height_bounded r b)
    (mkEqSym tyN1 (right_height r) pIndep)
  mkEqTrans tyN1 (right_height (ktmNode l r)) pUnf pSuccCong

private def rightHeightNodeEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree]
  , goal := KFm.eq tyN1 (right_height (ktmNode (KTm.var 0) (KTm.var 1))) (ktmSucc (right_height (KTm.var 1)))
  , budget := some Footprint.muIPV
  , proof := rightHeightNodeProof }

private def rhModule : List KThmEntry :=
  [ n1LeSuccEntry
  , n1LeZeroEntry
  , n1LeDichotomyEntry
  , n1SuccLeMonoEntry
  , n1LeAddREntry
  , rhBoundedLeafEntry
  , rNormSuccLeNodeEntry
  , rNormLeNodeEntry
  , rhUnfoldBoundedEntry
  , rhBoundedLeNormEntry
  , rhBoundedBoundIndepEntry
  , rightHeightLeafEntry
  , rightHeightNodeEntry
  ]

private def rhModuleValid : ModuleValid rhModule :=
  checkModule_sound rhModule (by rfl)

theorem right_height_leaf :
    NDPrv Footprint.muIPV [] [] (KFm.eq tyN1 (right_height ktmLeaf) ktmZeroN1) :=
  rhModuleValid.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem right_height_node :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (KFm.eq tyN1 (right_height (ktmNode (KTm.var 0) (KTm.var 1))) (ktmSucc (right_height (KTm.var 1)))) :=
  rhModuleValid.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

private def kptMatrix : KFm :=
  KFm.imp (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 2)))
          (KFm.eq tyN1 (right_height (KTm.var 1)) (ktmSucc (KTm.var 2)))

private def kptBody : KFm := KFm.forall_ tyPureTree kptMatrix
private def kptGoal : KFm := KFm.exists_ tyPureTree kptBody
private def exWitnessFm : KFm := KFm.exists_ tyPureTree (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 1)))

private def kptProof : KProof :=
  KProof.orE (KProof.lem exWitnessFm)
    (KProof.existsE kptGoal (KProof.hyp 0)
      (KProof.existsI tyPureTree
        (KFm.forall_ tyPureTree
          (KFm.imp (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 3)))
                   (KFm.eq tyN1 (right_height (KTm.var 1)) (ktmSucc (KTm.var 3)))))
        (KTm.var 0)
        (KProof.forallI tyPureTree
          (KProof.impI (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 2)))
            (KProof.hyp 1)))))
    (KProof.existsI tyPureTree kptBody ktmLeaf
      (KProof.forallI tyPureTree
        (KProof.impI (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 1)))
          (KProof.botE (KFm.eq tyN1 (right_height ktmLeaf) (ktmSucc (KTm.var 1)))
            (KProof.impE (KProof.hyp 1)
              (KProof.existsI tyPureTree (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 2))) (KTm.var 0) (KProof.hyp 0)))))))

private def kptEntry : KThmEntry :=
  { ctx := [tyN1, tyPureTree], goal := kptGoal, budget := some Footprint.muPV, proof := kptProof }

theorem right_height_hit_kpt :
    NDPrv Footprint.muPV [tyN1, tyPureTree] []
      (KFm.exists_ tyPureTree (KFm.forall_ tyPureTree (KFm.imp (KFm.eq tyN1 (right_height (KTm.var 0)) (ktmSucc (KTm.var 2))) (KFm.eq tyN1 (right_height (KTm.var 1)) (ktmSucc (KTm.var 2)))))) :=
  checkSingle_sound kptEntry Footprint.muPV rfl (by rfl)
