import MuPVLean
open MuPVLean

private def rhStep : KTm :=
  .case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0)))

private def right_height_bounded (t b : KTm) : KTm :=
  .iter fPureTree tyN1 t rhStep b

def right_height (t : KTm) : KTm :=
  right_height_bounded t t.norm

-- Entry 0: [tyN1] |- v0 <= succ v0
private def n1LeSuccProof : KProof :=
  let v0 := KTm.var 0
  let pRefl := (mkSubReflOfTy tyN1 v0).getD (.hyp 0)
  let pInr := (KProof.ax (.s3R .one v0 v0)).andE2.impE (.orI2 .bot pRefl)
  (KProof.ax (.s4 fN1 v0 (.inr .one tyN1 v0))).andE2.impE (.orI2 (.eq tyN1 v0 (ktmSucc v0)) pInr)

private def n1LeSuccEntry : KThmEntry :=
  { ctx := [tyN1], goal := .sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0)), budget := some Footprint.muIPV, proof := n1LeSuccProof }

-- Entry 1: [tyN1] |- 0 <= v0
private def n1LeZeroProof : KProof :=
  let v0 := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD (.hyp 0)
  let pStep := (KProof.ax (.s5Trans ktmZeroN1 v0 (ktmSucc v0))).impE
    (.andI (.hyp 0) (.lemma 0 [v0]))
  (mkN1Ind v0 phi pBase pStep).getD (.hyp 0)

private def n1LeZeroEntry : KThmEntry :=
  { ctx := [tyN1], goal := .sub tyN1 tyN1 ktmZeroN1 (.var 0), budget := some Footprint.muIPV, proof := n1LeZeroProof }

-- Entry 2: [tyN1, tyN1] |- v0 <= v1 -> (v0 = v1 \/ succ v0 <= v1)
private def n1LeDichotomyProof : KProof :=
  let phi := (.sub tyN1 tyN1 (.var 1) (.var 0)).imp
    ((.eq tyN1 (.var 1) (.var 0)).or (.sub tyN1 tyN1 (ktmSucc (.var 1)) (.var 0)))
  let pBaseGoal := (.eq tyN1 (.var 0) ktmZeroN1).or (.sub tyN1 tyN1 (ktmSucc (.var 0)) ktmZeroN1)
  let pBase :=
    KProof.impI (.sub tyN1 tyN1 (.var 0) ktmZeroN1)
      (KProof.orE ((KProof.ax (.s4 fN1 (.var 0) (.inl .one tyN1 .unit))).andE1.impE (.hyp 0))
        (.orI1 (.hyp 0) (.sub tyN1 tyN1 (ktmSucc (.var 0)) ktmZeroN1))
        (KProof.orE ((KProof.ax (.s3L tyN1 (.var 0) .unit)).andE1.impE (.hyp 0))
          (.botE pBaseGoal (.hyp 0))
          (.botE pBaseGoal ((KProof.ax (.s1 (.var 0))).andE1.impE (.hyp 0)))))
  let pStepGoal := (.eq tyN1 (.var 1) (ktmSucc (.var 0))).or (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  let pReflSucc := (mkSubReflOfTy tyN1 (ktmSucc (.var 0))).getD (.hyp 0)
  let pStepLeft :=
    KProof.orI2 (.eq tyN1 (.var 1) (ktmSucc (.var 0)))
      (KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
        (mkEqSym tyN1 (.var 1) (.hyp 0)) pReflSucc)
  let pStepRight :=
    KProof.orI2 (.eq tyN1 (.var 1) (ktmSucc (.var 0)))
      ((KProof.ax (.s5Trans (ktmSucc (.var 1)) (.var 0) (ktmSucc (.var 0)))).impE
        (.andI (.hyp 0) (.lemma 0 [.var 0])))
  let pStep :=
    KProof.impI (.sub tyN1 tyN1 (.var 1) (ktmSucc (.var 0)))
      (KProof.orE ((KProof.ax (.s4 fN1 (.var 1) (.inr .one tyN1 (.var 0)))).andE1.impE (.hyp 0))
        (.orI1 (.hyp 0) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0))))
        (KProof.orE ((KProof.ax (.s3R .one (.var 1) (.var 0))).andE1.impE (.hyp 0))
          (.botE pStepGoal (.hyp 0))
          (KProof.orE ((.hyp 3).impE (.hyp 0)) pStepLeft pStepRight)))
  (mkN1Ind (.var 1) phi pBase pStep).getD (.hyp 0)

private def n1LeDichotomyEntry : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := (.sub tyN1 tyN1 (.var 0) (.var 1)).imp ((.eq tyN1 (.var 0) (.var 1)).or (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 1)))
  , budget := some Footprint.muIPV
  , proof := n1LeDichotomyProof }

-- Entry 3: [tyN1, tyN1] |- v0 <= v1 -> succ v0 <= succ v1
private def n1SuccLeMonoProof : KProof :=
  let pRefl := (mkSubReflOfTy tyN1 (ktmSucc (.var 0))).getD (.hyp 0)
  KProof.impI (.sub tyN1 tyN1 (.var 0) (.var 1))
    (KProof.orE ((.lemma 2 [.var 0, .var 1]).impE (.hyp 0))
      (KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0))) (.hyp 0) pRefl)
      ((KProof.ax (.s5Trans (ktmSucc (.var 0)) (.var 1) (ktmSucc (.var 1)))).impE
        (.andI (.hyp 0) (.lemma 0 [.var 1]))))

private def n1SuccLeMonoEntry : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := (.sub tyN1 tyN1 (.var 0) (.var 1)).imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
  , budget := some Footprint.muIPV
  , proof := n1SuccLeMonoProof }

-- Entry 4: [tyN1, tyN1] |- v1 <= v0 + v1
private def n1LeAddRProof : KProof :=
  let phi := KFm.sub tyN1 tyN1 (.var 2) (.add (.var 0) (.var 2))
  let pRefl := (mkSubReflOfTy tyN1 (.var 1)).getD (.hyp 0)
  let pBase :=
    KProof.eqE (.sub tyN1 tyN1 (.var 2) (.var 0))
      (mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (.ax (.n1AddZero (.var 1)))) pRefl
  let pStepTrans :=
    (KProof.ax (.s5Trans (.var 2) (.add (.var 0) (.var 2)) (ktmSucc (.add (.var 0) (.var 2))))).impE
      (.andI (.hyp 0) (.lemma 0 [.add (.var 0) (.var 2)]))
  let pStep :=
    KProof.eqE (.sub tyN1 tyN1 (.var 3) (.var 0))
      (mkEqSym tyN1 (.add (ktmSucc (.var 0)) (.var 2)) (.ax (.n1AddSucc (.var 0) (.var 2)))) pStepTrans
  (mkN1Ind (.var 0) phi pBase pStep).getD (.hyp 0)

private def n1LeAddREntry : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 (.var 1) (.add (.var 0) (.var 1))
  , budget := some Footprint.muIPV
  , proof := n1LeAddRProof }

-- Entry 5: [tyN1] |- right_height_bounded ktmLeaf v0 = 0
private def rhBoundedLeafProof : KProof :=
  let vLeaf := KTm.inl .one (tyPureTree.prod tyPureTree) .unit
  let b := KTm.var 0
  let iterB := KTm.iter fPureTree tyN1 (.var 0) rhStep (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vLeaf [iterB]
  let cand := iterStepCand fPureTree tyN1 vLeaf rhStep b
  let pMap1 := KProof.ax (.d5SumL .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterB] .unit)
  let pMap2 := KProof.ax (.d5One [tyPureTree] [iterB])
  let pMap2Cong := mkCong (.sum .one (tyN1.prod tyN1)) (.inl .one (tyN1.prod tyN1) (.var 0)) (KTm.map .one [tyPureTree] .unit [iterB]) pMap2
  let pMappedEq := mkEqTrans (.sum .one (tyN1.prod tyN1)) mapped pMap1 pMap2Cong
  let pCand1 := mkCong tyN1 (ktmSubst0 (.var 0) rhStep) mapped pMappedEq
  let pCand2 := KProof.ax (.d3BetaL (tyN1.prod tyN1) .unit ktmZeroN1 (ktmSucc (.snd (.var 0))))
  let pCandEqZero := mkEqTrans tyN1 cand pCand1 pCand2
  let pZeroLeB := KProof.lemma 1 [b]
  let pCandLeB := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift b)) (mkEqSym tyN1 cand pCandEqZero) pZeroLeB
  let pNormLe := (KProof.ax (.s5NormMono cand b)).impE pCandLeB
  let pI1 := (KProof.ax (.i1 fPureTree tyN1 vLeaf rhStep b)).impE pNormLe
  mkEqTrans tyN1 (right_height_bounded ktmLeaf b) pI1 pCandEqZero

private def rhBoundedLeafEntry : KThmEntry :=
  { ctx := [tyN1]
  , goal := .eq tyN1 (right_height_bounded ktmLeaf (.var 0)) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := rhBoundedLeafProof }

-- Entry 6: [tyPureTree, tyPureTree] |- succ (norm v1) <= norm (node v0 v1)
private def rNormSuccLeNodeProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  let s := KTm.add l.norm r.norm
  let pLeSum := KProof.lemma 4 [l.norm, r.norm]
  let pSuccMono := (.lemma 3 [r.norm, s]).impE pLeSum
  let pS1 := KProof.lemma 0 [ktmSucc s]
  let pS2 := KProof.lemma 0 [ktmSucc (ktmSucc s)]
  let pLeS2 := (KProof.ax (.s5Trans (ktmSucc r.norm) (ktmSucc s) (ktmSucc (ktmSucc s)))).impE (.andI pSuccMono pS1)
  let pLeS3 := (KProof.ax (.s5Trans (ktmSucc r.norm) (ktmSucc (ktmSucc s)) (ktmSucc (ktmSucc (ktmSucc s))))).impE (.andI pLeS2 pS2)
  let pN1 := KProof.ax (.n2In fPureTree (.inr .one (tyPureTree.prod tyPureTree) (.pair l r)))
  let pN2 := KProof.ax (.n2Inr .one (.pair l r))
  let pN2c := mkCong tyN1 (ktmSucc (.var 0)) (.inr .one (tyPureTree.prod tyPureTree) (.pair l r)).norm pN2
  let pN3 := KProof.ax (.n2Pair l r)
  let pN3c := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.pair l r).norm pN3
  let pNodeNormEq := mkEqTrans tyN1 (ktmNode l r).norm pN1 (mkEqTrans tyN1 _ pN2c pN3c)
  KProof.eqE (.sub tyN1 tyN1 (ktmSucc r.norm) (.var 0)) (mkEqSym tyN1 (ktmNode l r).norm pNodeNormEq) pLeS3

private def rNormSuccLeNodeEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree]
  , goal := .sub tyN1 tyN1 (ktmSucc (.var 1).norm) (ktmNode (.var 0) (.var 1)).norm
  , budget := some Footprint.muIPV
  , proof := rNormSuccLeNodeProof }

-- Entry 7: [tyPureTree, tyPureTree] |- norm v1 <= norm (node v0 v1)
private def rNormLeNodeProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  (KProof.ax (.s5Trans r.norm (ktmSucc r.norm) (ktmNode l r).norm)).impE
    (.andI (.lemma 0 [r.norm]) (.lemma 6 [l, r]))

private def rNormLeNodeEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree]
  , goal := .sub tyN1 tyN1 (.var 1).norm (ktmNode (.var 0) (.var 1)).norm
  , budget := some Footprint.muIPV
  , proof := rNormLeNodeProof }

-- Entry 8: [tyPureTree, tyPureTree, tyN1] |- (rh_b r B <= r.norm /\ (node l r).norm <= B) -> rh_b (node l r) B = succ (rh_b r B)
private def rhUnfoldBoundedProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b := KTm.var 2
  let vNode := KTm.inr .one (tyPureTree.prod tyPureTree) (.pair l r)
  let iterB := KTm.iter fPureTree tyN1 (.var 0) rhStep (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vNode [iterB]
  let cand := iterStepCand fPureTree tyN1 vNode rhStep b
  let pMap1 := KProof.ax (.d5SumR .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterB] (.pair l r))
  let pMap2 := KProof.ax (.d5Prod (.var 0) (.var 0) [tyPureTree] [iterB] l r)
  let pMapL := KProof.ax (.d5Var [tyPureTree] [iterB] 0 l)
  let pMapR := KProof.ax (.d5Var [tyPureTree] [iterB] 0 r)
  let pPair1 := mkCong (tyN1.prod tyN1) (.pair (.var 0) (ktmShift (KTm.map (.var 0) [tyPureTree] r [iterB]))) (KTm.map (.var 0) [tyPureTree] l [iterB]) pMapL
  let pPair2 := mkCong (tyN1.prod tyN1) (.pair (ktmShift (right_height_bounded l b)) (.var 0)) (KTm.map (.var 0) [tyPureTree] r [iterB]) pMapR
  let pPair := mkEqTrans (tyN1.prod tyN1) _ pPair1 pPair2
  let pMap23 := mkEqTrans (tyN1.prod tyN1) _ pMap2 pPair
  let pInrCong := mkCong (.sum .one (tyN1.prod tyN1)) (.inr .one (tyN1.prod tyN1) (.var 0)) _ pMap23
  let pMappedEq := mkEqTrans (.sum .one (tyN1.prod tyN1)) mapped pMap1 pInrCong
  let pCand1 := mkCong tyN1 (ktmSubst0 (.var 0) rhStep) mapped pMappedEq
  let pCand2 := KProof.ax (.d3BetaR .one (.pair (right_height_bounded l b) (right_height_bounded r b)) ktmZeroN1 (ktmSucc (.snd (.var 0))))
  let pCand3 := mkCong tyN1 (ktmSucc (.var 0)) (.snd (.pair (right_height_bounded l b) (right_height_bounded r b))) (.ax (.d2Snd (right_height_bounded l b) (right_height_bounded r b)))
  let pCandEq := mkEqTrans tyN1 cand pCand1 (mkEqTrans tyN1 _ pCand2 pCand3)
  let ante := (.sub tyN1 tyN1 (right_height_bounded r b) r.norm).and (.sub tyN1 tyN1 (ktmNode l r).norm b)
  let pSuccLe := (.lemma 3 [right_height_bounded r b, r.norm]).impE (.andE1 (.hyp 0))
  let pSuccLeNode := (KProof.ax (.s5Trans (ktmSucc (right_height_bounded r b)) (ktmSucc r.norm) (ktmNode l r).norm)).impE
    (.andI pSuccLe (.lemma 6 [l, r]))
  let pSuccLeB := (KProof.ax (.s5Trans (ktmSucc (right_height_bounded r b)) (ktmNode l r).norm b)).impE
    (.andI pSuccLeNode (.andE2 (.hyp 0)))
  let pCandLeB := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift b)) (mkEqSym tyN1 cand pCandEq) pSuccLeB
  let pNormLe := (KProof.ax (.s5NormMono cand b)).impE pCandLeB
  let pI1 := (KProof.ax (.i1 fPureTree tyN1 vNode rhStep b)).impE pNormLe
  KProof.impI ante (mkEqTrans tyN1 (right_height_bounded (ktmNode l r) b) pI1 pCandEq)

private def rhUnfoldBoundedEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree, tyN1]
  , goal := ((.sub tyN1 tyN1 (right_height_bounded (.var 1) (.var 2)) (.var 1).norm).and (.sub tyN1 tyN1 (ktmNode (.var 0) (.var 1)).norm (.var 2))).imp
      (.eq tyN1 (right_height_bounded (ktmNode (.var 0) (.var 1)) (.var 2)) (ktmSucc (right_height_bounded (.var 1) (.var 2))))
  , budget := some Footprint.muIPV
  , proof := rhUnfoldBoundedProof }

-- Entry 9: [tyPureTree, tyN1] |- v0.norm <= v1 -> rh_b v0 v1 <= v0.norm
private def rhBoundedLeNormProof : KProof :=
  let phi := (.sub tyN1 tyN1 (.var 0).norm (.var 2)).imp (.sub tyN1 tyN1 (right_height_bounded (.var 0) (.var 2)) (.var 0).norm)
  let pLeaf :=
    KProof.impI (.sub tyN1 tyN1 ktmLeaf.norm (.var 1))
      (KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift ktmLeaf.norm))
        (mkEqSym tyN1 (right_height_bounded ktmLeaf (.var 1)) (.lemma 5 [.var 1]))
        (.lemma 1 [ktmLeaf.norm]))
  let r := KTm.var 0
  let l := KTm.var 1
  let b := KTm.var 3
  let pRLeB := (KProof.ax (.s5Trans r.norm (ktmNode l r).norm b)).impE (.andI (.lemma 7 [l, r]) (.hyp 0))
  let pRhRLe := (.hyp 1).impE pRLeB
  let pUnf := (.lemma 8 [l, r, b]).impE (.andI pRhRLe (.hyp 0))
  let pSuccMono := (.lemma 3 [right_height_bounded r b, r.norm]).impE pRhRLe
  let pSuccLeNode := (KProof.ax (.s5Trans (ktmSucc (right_height_bounded r b)) (ktmSucc r.norm) (ktmNode l r).norm)).impE
    (.andI pSuccMono (.lemma 6 [l, r]))
  let pNodeBody :=
    KProof.impI (.sub tyN1 tyN1 (ktmNode l r).norm b)
      (KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmNode l r).norm))
        (mkEqSym tyN1 (right_height_bounded (ktmNode l r) b) pUnf)
        pSuccLeNode)
  (mkPureTreeInd (.var 0) phi pLeaf pNodeBody).getD (.hyp 0)

private def rhBoundedLeNormEntry : KThmEntry :=
  { ctx := [tyPureTree, tyN1]
  , goal := (.sub tyN1 tyN1 (.var 0).norm (.var 1)).imp (.sub tyN1 tyN1 (right_height_bounded (.var 0) (.var 1)) (.var 0).norm)
  , budget := some Footprint.muIPV
  , proof := rhBoundedLeNormProof }

-- Entry 10: [tyPureTree, tyN1, tyN1] |- (v0.norm <= v1 /\ v1 <= v2) -> rh_b v0 v1 = rh_b v0 v2
private def rhBoundedBoundIndepProof : KProof :=
  let phi := ((.sub tyN1 tyN1 (.var 0).norm (.var 2)).and (.sub tyN1 tyN1 (.var 2) (.var 3))).imp
    (.eq tyN1 (right_height_bounded (.var 0) (.var 2)) (right_height_bounded (.var 0) (.var 3)))
  let pLeaf :=
    KProof.impI ((.sub tyN1 tyN1 ktmLeaf.norm (.var 1)).and (.sub tyN1 tyN1 (.var 1) (.var 2)))
      (mkEqTrans tyN1 (right_height_bounded ktmLeaf (.var 1))
        (.lemma 5 [.var 1])
        (mkEqSym tyN1 (right_height_bounded ktmLeaf (.var 2)) (.lemma 5 [.var 2])))
  let r := KTm.var 0
  let l := KTm.var 1
  let b1 := KTm.var 3
  let b2 := KTm.var 4
  let pNodeB1 := KProof.andE1 (.hyp 0)
  let pB1B2 := KProof.andE2 (.hyp 0)
  let pNodeB2 := (KProof.ax (.s5Trans (ktmNode l r).norm b1 b2)).impE (.andI pNodeB1 pB1B2)
  let pRB1 := (KProof.ax (.s5Trans r.norm (ktmNode l r).norm b1)).impE (.andI (.lemma 7 [l, r]) pNodeB1)
  let pRB2 := (KProof.ax (.s5Trans r.norm b1 b2)).impE (.andI pRB1 pB1B2)
  let pIH := (.hyp 1).impE (.andI pRB1 pB1B2)
  let pLe1 := (.lemma 9 [r, b1]).impE pRB1
  let pLe2 := (.lemma 9 [r, b2]).impE pRB2
  let pUnf1 := (.lemma 8 [l, r, b1]).impE (.andI pLe1 pNodeB1)
  let pUnf2 := mkEqSym tyN1 (right_height_bounded (ktmNode l r) b2) ((.lemma 8 [l, r, b2]).impE (.andI pLe2 pNodeB2))
  let pSuccEq := mkCong tyN1 (ktmSucc (.var 0)) (right_height_bounded r b1) pIH
  let pNodeBody :=
    KProof.impI ((.sub tyN1 tyN1 (ktmNode l r).norm b1).and (.sub tyN1 tyN1 b1 b2))
      (mkEqTrans tyN1 (right_height_bounded (ktmNode l r) b1) pUnf1 (mkEqTrans tyN1 _ pSuccEq pUnf2))
  (mkPureTreeInd (.var 0) phi pLeaf pNodeBody).getD (.hyp 0)

private def rhBoundedBoundIndepEntry : KThmEntry :=
  { ctx := [tyPureTree, tyN1, tyN1]
  , goal := ((.sub tyN1 tyN1 (.var 0).norm (.var 1)).and (.sub tyN1 tyN1 (.var 1) (.var 2))).imp
      (.eq tyN1 (right_height_bounded (.var 0) (.var 1)) (right_height_bounded (.var 0) (.var 2)))
  , budget := some Footprint.muIPV
  , proof := rhBoundedBoundIndepProof }

-- Entry 11: [] |- right_height ktmLeaf = 0
private def rightHeightLeafEntry : KThmEntry :=
  { ctx := []
  , goal := .eq tyN1 (right_height ktmLeaf) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := .lemma 5 [ktmLeaf.norm] }

-- Entry 12: [tyPureTree, tyPureTree] |- right_height (ktmNode v0 v1) = succ (right_height v1)
private def rightHeightNodeProof : KProof :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b := (ktmNode l r).norm
  let pRLeB := KProof.lemma 7 [l, r]
  let pRhRLe := (.lemma 9 [r, b]).impE pRLeB
  let pBRefl := (mkSubReflOfTy tyN1 b).getD (.hyp 0)
  let pUnf := (.lemma 8 [l, r, b]).impE (.andI pRhRLe pBRefl)
  let pRRefl := (mkSubReflOfTy tyN1 r.norm).getD (.hyp 0)
  let pIndep := (.lemma 10 [r, r.norm, b]).impE (.andI pRRefl pRLeB)
  let pSuccCong := mkCong tyN1 (ktmSucc (.var 0)) (right_height_bounded r b) (mkEqSym tyN1 (right_height r) pIndep)
  mkEqTrans tyN1 (right_height (ktmNode l r)) pUnf pSuccCong

private def rightHeightNodeEntry : KThmEntry :=
  { ctx := [tyPureTree, tyPureTree]
  , goal := .eq tyN1 (right_height (ktmNode (.var 0) (.var 1))) (ktmSucc (right_height (.var 1)))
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
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (right_height ktmLeaf) ktmZeroN1) :=
  rhModuleValid.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem right_height_node :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyN1 (right_height (ktmNode (.var 0) (.var 1))) (ktmSucc (right_height (.var 1)))) :=
  rhModuleValid.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

private def kptMatrix : KFm :=
  .imp (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2)))
       (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 2)))

private def kptBody : KFm := .forall_ tyPureTree kptMatrix
private def kptGoal : KFm := .exists_ tyPureTree kptBody
private def exWitnessFm : KFm := .exists_ tyPureTree (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 1)))

private def kptProof : KProof :=
  .orE (.lem exWitnessFm)
    (.existsE kptGoal (.hyp 0)
      (.existsI tyPureTree
        (.forall_ tyPureTree
          (.imp (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 3)))
                (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 3)))))
        (.var 0)
        (.forallI tyPureTree
          (.impI (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2)))
            (.hyp 1)))))
    (.existsI tyPureTree kptBody ktmLeaf
      (.forallI tyPureTree
        (.impI (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 1)))
          (.botE (.eq tyN1 (right_height ktmLeaf) (ktmSucc (.var 1)))
            (.impE (.hyp 1)
              (.existsI tyPureTree (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2))) (.var 0) (.hyp 0)))))))

private def kptEntry : KThmEntry :=
  { ctx := [tyN1, tyPureTree], goal := kptGoal, budget := some Footprint.muPV, proof := kptProof }

theorem right_height_hit_kpt :
    NDPrv Footprint.muPV [tyN1, tyPureTree] []
      (.exists_ tyPureTree (.forall_ tyPureTree (.imp (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2))) (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 2)))))) :=
  checkSingle_sound kptEntry Footprint.muPV rfl (by rfl)
