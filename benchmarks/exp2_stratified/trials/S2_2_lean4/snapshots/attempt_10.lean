import MuPVLean
open MuPVLean

def prune_right (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    t

def left_depth (t : KTm) : KTm :=
  .iter fPureTree tyN1 t
    (.case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0))))
    t

private def prStep : KTm := .case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)
private def ldStep : KTm := .case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0)))
private def vLeaf : KTm := KTm.inl Ty.one (tyPureTree.prod tyPureTree) KTm.unit
private def vNode (l r : KTm) : KTm := KTm.inr Ty.one (tyPureTree.prod tyPureTree) (l.pair r)

private def mkSubRefl (sig tm : KTm) : KProof :=
  match sig with
  | _ => .topI

private def subRefl (sig : Ty) (tm : KTm) : KProof :=
  (mkSubReflOfTy sig tm).getD .topI

private def mkSubTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  .impE (.ax (.s5Trans a b c)) (.andI p1 p2)

private def mkSubEqL (sig tau s t rhs : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (KFm.sub sig tau (.var 0) (ktmShift rhs)) pEq pSub

private def mkSubEqR (sig tau lhs s t : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (KFm.sub sig tau (ktmShift lhs) (.var 0)) pEq pSub

private def mkN1LeSucc (x : KTm) : KProof :=
  let inrX := KTm.inr Ty.one tyN1 x
  let pLeInr : KProof := (.ax (.s3R Ty.one x x)).andE2.impE (.orI2 KFm.bot (subRefl tyN1 x))
  (.ax (.s4 fN1 x inrX)).andE2.impE (.orI2 (KFm.eq tyN1 x (ktmSucc x)) pLeInr)

private def e_n1_zero_le : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
    let pBase := subRefl tyN1 ktmZeroN1
    let pSucc := mkSubTrans ktmZeroN1 (.var 0) (ktmSucc (.var 0)) (.hyp 0) (mkN1LeSucc (.var 0))
    (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
}

private def e_n1_le_succ : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0)),
  budget := some Footprint.muIPV,
  proof := mkN1LeSucc (.var 0)
}

private def e_n1_le_zero_succ : KThmEntry := {
  ctx := [tyN1],
  goal := (KFm.sub tyN1 tyN1 (.var 0) ktmZeroN1).imp (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1)),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (.var 0) ktmZeroN1).imp (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1))
    let pBase := .impI (KFm.sub tyN1 tyN1 ktmZeroN1 ktmZeroN1) (subRefl tyN1 (ktmSucc ktmZeroN1))
    let pSucc :=
      let goal := KFm.sub tyN1 tyN1 (ktmSucc (ktmSucc (.var 0))) (ktmSucc ktmZeroN1)
      let vZero := KTm.inl Ty.one tyN1 KTm.unit
      let pOr1 := (.ax (.s4 fN1 (ktmSucc (.var 0)) vZero)).andE1.impE (.hyp 0)
      let pBr1 :=
        let pOutEq := mkCong (Ty.one.sum tyN1) (.out (.var 0)) (ktmSucc (.var 0)) (.hyp 0)
        let pL := mkEqSym (Ty.one.sum tyN1) (ktmSucc (.var 0)).out (.ax (.d4Beta fN1 (KTm.inr Ty.one tyN1 (.var 0))))
        let pR := .ax (.d4Beta fN1 vZero)
        let pInrEqInl := mkEqTrans (Ty.one.sum tyN1) (KTm.inr Ty.one tyN1 (.var 0)) pL
          (mkEqTrans (Ty.one.sum tyN1) (ktmSucc (.var 0)).out pOutEq pR)
        let pInlEqInr := mkEqSym (Ty.one.sum tyN1) (KTm.inr Ty.one tyN1 (.var 0)) pInrEqInl
        .botE goal (.impE (.ax (.d3Disj KTm.unit (.var 0))) pInlEqInr)
      let pBr2 :=
        let pOr2 := (.ax (.s3L tyN1 (ktmSucc (.var 0)) KTm.unit)).andE1.impE (.hyp 0)
        let p2a := .botE goal (.hyp 0)
        let p2b := .botE goal ((.ax (.s1 (ktmSucc (.var 0)))).andE1.impE (.hyp 0))
        .orE pOr2 p2a p2b
      .impI (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) ktmZeroN1) (.orE pOr1 pBr1 pBr2)
    (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
}

private def e_n1_succ_le_mono : KThmEntry := {
  ctx := [tyN1, tyN1],
  goal := (KFm.sub tyN1 tyN1 (.var 0) (.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (.var 1) (.var 0)).imp (KFm.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
    let pBase := .lemma 2 [.var 0]
    let pSucc :=
      let goal := KFm.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (ktmSucc (.var 0)))
      let pOr1 := (.ax (.s4 fN1 (.var 1) (KTm.inr Ty.one tyN1 (.var 0)))).andE1.impE (.hyp 0)
      let pBr1 :=
        let pSuccEq := mkCong tyN1 (ktmSucc (.var 0)) (.var 1) (.hyp 0)
        mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc (.var 0))) (ktmSucc (.var 1)) (ktmSucc (ktmSucc (.var 0)))
          (mkEqSym tyN1 (ktmSucc (.var 1)) pSuccEq) (subRefl tyN1 (ktmSucc (ktmSucc (.var 0))))
      let pBr2 :=
        let pOr2 := (.ax (.s3R Ty.one (.var 1) (.var 0))).andE1.impE (.hyp 0)
        let p2a := .botE goal (.hyp 0)
        let p2b :=
          let pIH := (.hyp 3).impE (.hyp 0)
          mkSubTrans (ktmSucc (.var 1)) (ktmSucc (.var 0)) (ktmSucc (ktmSucc (.var 0)))
            pIH (.lemma 1 [ktmSucc (.var 0)])
        .orE pOr2 p2a p2b
      .impI (KFm.sub tyN1 tyN1 (.var 1) (ktmSucc (.var 0))) (.orE pOr1 pBr1 pBr2)
    (mkN1Ind (.var 1) phi pBase pSucc).getD .topI
}

private def e_n1_add_zero_r : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.eq tyN1 ((.var 0).add ktmZeroN1) (.var 0),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyN1 ((.var 0).add ktmZeroN1) (.var 0)
    let pBase := .ax (.n1AddZero ktmZeroN1)
    let pSucc :=
      let p1 := .ax (.n1AddSucc (.var 0) ktmZeroN1)
      let p2 := mkCong tyN1 (ktmSucc (.var 0)) ((.var 0).add ktmZeroN1) (.hyp 0)
      mkEqTrans tyN1 ((ktmSucc (.var 0)).add ktmZeroN1) p1 p2
    (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
}

private def e_n1_add_succ_r : KThmEntry := {
  ctx := [tyN1, tyN1],
  goal := KFm.eq tyN1 ((.var 0).add (ktmSucc (.var 1))) (ktmSucc ((.var 0).add (.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyN1 ((.var 0).add (ktmSucc (.var 2))) (ktmSucc ((.var 0).add (.var 2)))
    let pBase :=
      let p1 := .ax (.n1AddZero (ktmSucc (.var 1)))
      let p2 := mkCong tyN1 (ktmSucc (.var 0)) (ktmZeroN1.add (.var 1)) (mkEqSym tyN1 (ktmZeroN1.add (.var 1)) (.ax (.n1AddZero (.var 1))))
      mkEqTrans tyN1 (ktmZeroN1.add (ktmSucc (.var 1))) p1 p2
    let pSucc :=
      let p1 := .ax (.n1AddSucc (.var 0) (ktmSucc (.var 2)))
      let p2 := mkCong tyN1 (ktmSucc (.var 0)) ((.var 0).add (ktmSucc (.var 2))) (.hyp 0)
      let p3 := mkCong tyN1 (ktmSucc (.var 0)) ((ktmSucc (.var 0)).add (.var 2)) (mkEqSym tyN1 ((ktmSucc (.var 0)).add (.var 2)) (.ax (.n1AddSucc (.var 0) (.var 2))))
      mkEqTrans tyN1 ((ktmSucc (.var 0)).add (ktmSucc (.var 2))) p1 (mkEqTrans tyN1 (ktmSucc ((.var 0).add (ktmSucc (.var 2)))) p2 p3)
    (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
}

private def e_n1_add_le_mono_l : KThmEntry := {
  ctx := [tyN1, tyN1, tyN1],
  goal := (KFm.sub tyN1 tyN1 (.var 0) (.var 1)).imp (KFm.sub tyN1 tyN1 ((.var 0).add (.var 2)) ((.var 1).add (.var 2))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (.var 1) (.var 2)).imp (KFm.sub tyN1 tyN1 ((.var 1).add (.var 0)) ((.var 2).add (.var 0)))
    let pBase :=
      let pL := mkEqSym tyN1 ((.var 0).add ktmZeroN1) (.lemma 4 [.var 0])
      let pR := .lemma 4 [.var 1]
      .impI (KFm.sub tyN1 tyN1 (.var 0) (.var 1))
        (mkSubEqR tyN1 tyN1 ((.var 0).add ktmZeroN1) (.var 1) ((.var 1).add ktmZeroN1) (mkEqSym tyN1 ((.var 1).add ktmZeroN1) pR)
          (mkSubEqL tyN1 tyN1 (.var 0) ((.var 0).add ktmZeroN1) (.var 1) pL (.hyp 0)))
    let pSucc :=
      let pIH := (.hyp 1).impE (.hyp 0)
      let pStep := .impE (.lemma 3 [(.var 1).add (.var 0), (.var 2).add (.var 0)]) pIH
      let pL := mkEqSym tyN1 ((.var 1).add (ktmSucc (.var 0))) (.lemma 5 [.var 1, .var 0])
      let pR := mkEqSym tyN1 ((.var 2).add (ktmSucc (.var 0))) (.lemma 5 [.var 2, .var 0])
      .impI (KFm.sub tyN1 tyN1 (.var 1) (.var 2))
        (mkSubEqR tyN1 tyN1 ((.var 1).add (ktmSucc (.var 0))) (ktmSucc ((.var 2).add (.var 0))) ((.var 2).add (ktmSucc (.var 0))) pR
          (mkSubEqL tyN1 tyN1 (ktmSucc ((.var 1).add (.var 0))) ((.var 1).add (ktmSucc (.var 0))) (ktmSucc ((.var 2).add (.var 0))) pL pStep))
    (mkN1Ind (.var 2) phi pBase pSucc).getD .topI
}

private def e_n1_add_le_mono_r : KThmEntry := {
  ctx := [tyN1, tyN1, tyN1],
  goal := (KFm.sub tyN1 tyN1 (.var 0) (.var 1)).imp (KFm.sub tyN1 tyN1 ((.var 2).add (.var 0)) ((.var 2).add (.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (.var 1) (.var 2)).imp (KFm.sub tyN1 tyN1 ((.var 0).add (.var 1)) ((.var 0).add (.var 2)))
    let pBase :=
      let pL := mkEqSym tyN1 (ktmZeroN1.add (.var 0)) (.ax (.n1AddZero (.var 0)))
      let pR := mkEqSym tyN1 (ktmZeroN1.add (.var 1)) (.ax (.n1AddZero (.var 1)))
      .impI (KFm.sub tyN1 tyN1 (.var 0) (.var 1))
        (mkSubEqR tyN1 tyN1 (ktmZeroN1.add (.var 0)) (.var 1) (ktmZeroN1.add (.var 1)) pR
          (mkSubEqL tyN1 tyN1 (.var 0) (ktmZeroN1.add (.var 0)) (.var 1) pL (.hyp 0)))
    let pSucc :=
      let pIH := (.hyp 1).impE (.hyp 0)
      let pStep := .impE (.lemma 3 [(.var 0).add (.var 1), (.var 0).add (.var 2)]) pIH
      let pL := mkEqSym tyN1 ((ktmSucc (.var 0)).add (.var 1)) (.ax (.n1AddSucc (.var 0) (.var 1)))
      let pR := mkEqSym tyN1 ((ktmSucc (.var 0)).add (.var 2)) (.ax (.n1AddSucc (.var 0) (.var 2)))
      .impI (KFm.sub tyN1 tyN1 (.var 1) (.var 2))
        (mkSubEqR tyN1 tyN1 ((ktmSucc (.var 0)).add (.var 1)) (ktmSucc ((.var 0).add (.var 2))) ((ktmSucc (.var 0)).add (.var 2)) pR
          (mkSubEqL tyN1 tyN1 (ktmSucc ((.var 0).add (.var 1))) ((ktmSucc (.var 0)).add (.var 1)) (ktmSucc ((.var 0).add (.var 2))) pL pStep))
    (mkN1Ind (.var 2) phi pBase pSucc).getD .topI
}

private def e_n1_add_le_mono : KThmEntry := {
  ctx := [tyN1, tyN1, tyN1, tyN1],
  goal := ((KFm.sub tyN1 tyN1 (.var 0) (.var 1)).and (KFm.sub tyN1 tyN1 (.var 2) (.var 3))).imp (KFm.sub tyN1 tyN1 ((.var 0).add (.var 2)) ((.var 1).add (.var 3))),
  budget := some Footprint.muIPV,
  proof :=
    .impI ((KFm.sub tyN1 tyN1 (.var 0) (.var 1)).and (KFm.sub tyN1 tyN1 (.var 2) (.var 3)))
      (mkSubTrans ((.var 0).add (.var 2)) ((.var 1).add (.var 2)) ((.var 1).add (.var 3))
        (.impE (.lemma 6 [.var 0, .var 1, .var 2]) (.andE1 (.hyp 0)))
        (.impE (.lemma 7 [.var 2, .var 3, .var 1]) (.andE2 (.hyp 0))))
}

private def mkSubLeftInNode (l r : KTm) : KProof :=
  let pr := l.pair r
  let inrPr := vNode l r
  let p1 := (.ax (.s2 l l r)).andE2.impE ((.orI2 (KFm.bot) (subRefl tyPureTree l)).orI1 (KFm.sub tyPureTree tyPureTree l r))
  let p2 := (.ax (.s3R Ty.one pr pr)).andE2.impE (.orI2 KFm.bot (subRefl (tyPureTree.prod tyPureTree) pr))
  let p3 := (.ax (.s4 fPureTree inrPr inrPr)).andE2.impE (.orI2 (KFm.eq tyPureTree inrPr (ktmNode l r)) (subRefl (unfoldMu fPureTree) inrPr))
  mkSubTrans l pr (ktmNode l r) p1 (mkSubTrans pr inrPr (ktmNode l r) p2 p3)

private def e_leaf_le_tree : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.sub tyPureTree tyPureTree ktmLeaf (.var 0),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.sub tyPureTree tyPureTree ktmLeaf (.var 0)
    let pBase := subRefl tyPureTree ktmLeaf
    let pSucc := mkSubTrans ktmLeaf (.var 1) (ktmNode (.var 1) (.var 0)) (.hyp 1) (mkSubLeftInNode (.var 1) (.var 0))
    (mkPureTreeInd (.var 0) phi pBase pSucc).getD .topI
}

private def e_leaf_norm_le : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm,
  budget := some Footprint.muIPV,
  proof := .impE (.ax (.s5NormMono ktmLeaf (.var 0))) (.lemma 9 [.var 0])
}

private def e_node_left_norm_le : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.sub tyN1 tyN1 (.var 0).norm (ktmNode (.var 0) (.var 1)).norm,
  budget := some Footprint.muIPV,
  proof := .impE (.ax (.s5NormMono (.var 0) (ktmNode (.var 0) (.var 1)))) (mkSubLeftInNode (.var 0) (.var 1))
}

private def e_norm_node : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.eq tyN1 (ktmNode (.var 0) (.var 1)).norm (ktmSucc (ktmSucc (ktmSucc ((.var 0).norm.add (.var 1).norm)))),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let pr := l.pair r
    let pIn := .ax (.n2In fPureTree (vNode l r))
    let pInr := mkCong tyN1 (ktmSucc (.var 0)) (vNode l r).norm (.ax (.n2Inr Ty.one pr))
    let pPair := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) pr.norm (.ax (.n2Pair l r))
    mkEqTrans tyN1 (ktmNode l r).norm pIn (mkEqTrans tyN1 (ktmSucc (vNode l r).norm) pInr pPair)
}

private def e_norm_succ : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.eq tyN1 (ktmSucc (.var 0)).norm (ktmSucc (ktmSucc (.var 0).norm)),
  budget := some Footprint.muIPV,
  proof :=
    let pIn := .ax (.n2In fN1 (KTm.inr Ty.one tyN1 (.var 0)))
    let pInr := mkCong tyN1 (ktmSucc (.var 0)) (KTm.inr Ty.one tyN1 (.var 0)).norm (.ax (.n2Inr Ty.one (.var 0)))
    mkEqTrans tyN1 (ktmSucc (.var 0)).norm pIn pInr
}

private def e_norm_zero_eq_leaf : KThmEntry := {
  ctx := [],
  goal := KFm.eq tyN1 ktmZeroN1.norm ktmLeaf.norm,
  budget := some Footprint.muIPV,
  proof :=
    let pZIn := .ax (.n2In fN1 (KTm.inl Ty.one tyN1 KTm.unit))
    let pZInl := mkCong tyN1 (ktmSucc (.var 0)) (KTm.inl Ty.one tyN1 KTm.unit).norm (.ax (.n2Inl tyN1 KTm.unit))
    let pZNorm := mkEqTrans tyN1 ktmZeroN1.norm pZIn pZInl
    let pLIn := .ax (.n2In fPureTree vLeaf)
    let pLInl := mkCong tyN1 (ktmSucc (.var 0)) vLeaf.norm (.ax (.n2Inl (tyPureTree.prod tyPureTree) KTm.unit))
    let pLNorm := mkEqTrans tyN1 ktmLeaf.norm pLIn pLInl
    mkEqTrans tyN1 ktmZeroN1.norm pZNorm (mkEqSym tyN1 ktmLeaf.norm pLNorm)
}

private def prLeafAtBProof (b : KTm) (pLeB : KProof) : KProof :=
  let iterBody := KTm.iter fPureTree tyPureTree (.var 0) (ktmRen (upRen Nat.succ) prStep) (ktmShift b)
  let pMapOne : KProof := .ax (.d5One [tyPureTree] [iterBody])
  let pMapSum : KProof := .ax (.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] KTm.unit)
  let pInlMap := mkCong (unfoldMu fPureTree) (KTm.inl Ty.one (tyPureTree.prod tyPureTree) (.var 0))
    (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody]) pMapOne
  let pMapLeaf := mkEqTrans (unfoldMu fPureTree) (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapSum pInlMap
  let cand := iterStepCand fPureTree tyPureTree vLeaf prStep b
  let pCandCase := mkCong tyPureTree prStep (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapLeaf
  let pBeta := .ax (.d3BetaL (tyPureTree.prod tyPureTree) KTm.unit ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
  let pCandEq := mkEqTrans tyPureTree cand pCandCase pBeta
  let pCandNorm := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pCandLe := mkSubEqL tyN1 tyN1 ktmLeaf.norm cand.norm b.norm (mkEqSym tyN1 cand.norm pCandNorm) pLeB
  let pI1 := .ax (.i1 fPureTree tyPureTree vLeaf prStep b)
  mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep b) (.impE pI1 pCandLe) pCandEq

private def e_prune_right_leaf : KThmEntry := {
  ctx := [],
  goal := KFm.eq tyPureTree (prune_right ktmLeaf) ktmLeaf,
  budget := some Footprint.muIPV,
  proof := prLeafAtBProof ktmLeaf (subRefl tyN1 ktmLeaf.norm)
}

private def e_pr_leaf_at_B : KThmEntry := {
  ctx := [tyPureTree],
  goal := (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm).imp (KFm.eq tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep (.var 0)) ktmLeaf),
  budget := some Footprint.muIPV,
  proof := .impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm) (prLeafAtBProof (.var 0) (.hyp 0))
}

private def e_pr_cand_eq : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := KFm.eq tyPureTree (iterStepCand fPureTree tyPureTree (vNode (.var 0) (.var 1)) prStep (.var 2)) (ktmNode (KTm.iter fPureTree tyPureTree (.var 0) prStep (.var 2)) ktmLeaf),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let b := KTm.var 2
    let v := vNode l r
    let iterBody := KTm.iter fPureTree tyPureTree (.var 0) (ktmRen (upRen Nat.succ) prStep) (ktmShift b)
    let pSumR := .ax (.d5SumR Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] (l.pair r))
    let pProd := .ax (.d5Prod (.var 0) (.var 0) [tyPureTree] [iterBody] l r)
    let pInrProd := mkCong (unfoldMu fPureTree) (KTm.inr Ty.one (tyPureTree.prod tyPureTree) (.var 0))
      (KTm.map ((.var 0).prod (.var 0)) [tyPureTree] (l.pair r) [iterBody]) pProd
    let ml := KTm.map (.var 0) [tyPureTree] l [iterBody]
    let mr := KTm.map (.var 0) [tyPureTree] r [iterBody]
    let pMapV := mkEqTrans (unfoldMu fPureTree) (KTm.map fPureTree [tyPureTree] v [iterBody]) pSumR pInrProd
    let pCand1 := mkCong tyPureTree prStep (KTm.map fPureTree [tyPureTree] v [iterBody]) pMapV
    let pBetaR := .ax (.d3BetaR Ty.one (ml.pair mr) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    let pFst := mkCong tyPureTree (ktmNode (.var 0) ktmLeaf) (ml.pair mr).fst (.ax (.d2Fst ml mr))
    let pVar := mkCong tyPureTree (ktmNode (.var 0) ktmLeaf) ml (.ax (.d5Var [tyPureTree] [iterBody] 0 l))
    mkEqTrans tyPureTree (iterStepCand fPureTree tyPureTree v prStep b) pCand1
      (mkEqTrans tyPureTree (KTm.case (KTm.inr Ty.one (tyPureTree.prod tyPureTree) (ml.pair mr)) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)) pBetaR
        (mkEqTrans tyPureTree (ktmNode (ml.pair mr).fst ktmLeaf) pFst pVar))
}

private def e_pr_norm_le_bound : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := (KFm.sub tyN1 tyN1 (.var 1).norm (.var 0).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyPureTree (.var 1) prStep (.var 0)).norm (.var 1).norm),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (.var 0).norm (.var 1).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyPureTree (.var 0) prStep (.var 1)).norm (.var 0).norm)
    let pBase :=
      .impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm)
        (mkSubEqL tyN1 tyN1 ktmLeaf.norm (KTm.iter fPureTree tyPureTree ktmLeaf prStep (.var 0)).norm ktmLeaf.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyPureTree ktmLeaf prStep (.var 0)).norm
            (mkCong tyN1 (.norm (.var 0)) (KTm.iter fPureTree tyPureTree ktmLeaf prStep (.var 0)) (.lemma 16 [.var 0] |>.impE (.hyp 0))))
          (subRefl tyN1 ktmLeaf.norm))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b := KTm.var 2
      let nd := ktmNode l r
      let recL := KTm.iter fPureTree tyPureTree l prStep b
      let pLleNd := .lemma 11 [l, r]
      let pLleB := mkSubTrans l.norm nd.norm b.norm pLleNd (.hyp 0)
      let pRecNormLe := (.hyp 2).impE pLleB
      let pLeafNormLe := .lemma 10 [r]
      let pAddLe := (.lemma 8 [recL.norm, l.norm, ktmLeaf.norm, r.norm]).impE (.andI pRecNormLe pLeafNormLe)
      let pS1 := (.lemma 3 [recL.norm.add ktmLeaf.norm, l.norm.add r.norm]).impE pAddLe
      let pS2 := (.lemma 3 [ktmSucc (recL.norm.add ktmLeaf.norm), ktmSucc (l.norm.add r.norm)]).impE pS1
      let pS3 := (.lemma 3 [ktmSucc (ktmSucc (recL.norm.add ktmLeaf.norm)), ktmSucc (ktmSucc (l.norm.add r.norm))]).impE pS2
      let pNormResLe :=
        mkSubEqR tyN1 tyN1 (ktmNode recL ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) nd.norm
          (mkEqSym tyN1 nd.norm (.lemma 12 [l, r]))
          (mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc (ktmSucc (recL.norm.add ktmLeaf.norm)))) (ktmNode recL ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm))))
            (mkEqSym tyN1 (ktmNode recL ktmLeaf).norm (.lemma 12 [recL, ktmLeaf]))
            pS3)
      let cand := iterStepCand fPureTree tyPureTree (vNode l r) prStep b
      let pCandEq := .lemma 17 [l, r, b]
      let pCandNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
      let pCandNormLeNd := mkSubEqL tyN1 tyN1 (ktmNode recL ktmLeaf).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
      let pCandNormLeB := mkSubTrans cand.norm nd.norm b.norm pCandNormLeNd (.hyp 0)
      let pIterEqCand := (.ax (.i1 fPureTree tyPureTree (vNode l r) prStep b)).impE pCandNormLeB
      let pIterNormEq := mkCong tyN1 (.norm (.var 0)) (KTm.iter fPureTree tyPureTree nd prStep b) pIterEqCand
      .impI (KFm.sub tyN1 tyN1 nd.norm b.norm)
        (mkSubEqL tyN1 tyN1 cand.norm (KTm.iter fPureTree tyPureTree nd prStep b).norm nd.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyPureTree nd prStep b).norm pIterNormEq) pCandNormLeNd)
    (mkPureTreeInd (.var 1) phi pBase pSucc).getD .topI
}

private def e_pr_bound_inv : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := ((KFm.sub tyN1 tyN1 (.var 2).norm (.var 0).norm).and (KFm.sub tyN1 tyN1 (.var 2).norm (.var 1).norm)).imp
    (KFm.eq tyPureTree (KTm.iter fPureTree tyPureTree (.var 2) prStep (.var 0)) (KTm.iter fPureTree tyPureTree (.var 2) prStep (.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := ((KFm.sub tyN1 tyN1 (.var 0).norm (.var 1).norm).and (KFm.sub tyN1 tyN1 (.var 0).norm (.var 2).norm)).imp
      (KFm.eq tyPureTree (KTm.iter fPureTree tyPureTree (.var 0) prStep (.var 1)) (KTm.iter fPureTree tyPureTree (.var 0) prStep (.var 2)))
    let pBase :=
      let p1 := (.lemma 16 [.var 0]).impE (.andE1 (.hyp 0))
      let p2 := (.lemma 16 [.var 1]).impE (.andE2 (.hyp 0))
      .impI ((KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm).and (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 1).norm))
        (mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep (.var 0)) p1 (mkEqSym tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep (.var 1)) p2))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b1 := KTm.var 2
      let b2 := KTm.var 3
      let nd := ktmNode l r
      let pLleNd := .lemma 11 [l, r]
      let pLleB1 := mkSubTrans l.norm nd.norm b1.norm pLleNd (.andE1 (.hyp 0))
      let pLleB2 := mkSubTrans l.norm nd.norm b2.norm pLleNd (.andE2 (.hyp 0))
      let pRecEq := (.hyp 2).impE (.andI pLleB1 pLleB2)
      let pRec1Le := (.lemma 18 [b1, l]).impE pLleB1
      let pRec2Le := (.lemma 18 [b2, l]).impE pLleB2
      let mkFire (b : KTm) (pRecLe : KProof) (pNdLeB : KProof) : KProof :=
        let recL := KTm.iter fPureTree tyPureTree l prStep b
        let pAddLe := (.lemma 8 [recL.norm, l.norm, ktmLeaf.norm, r.norm]).impE (.andI pRecLe (.lemma 10 [r]))
        let pS1 := (.lemma 3 [recL.norm.add ktmLeaf.norm, l.norm.add r.norm]).impE pAddLe
        let pS2 := (.lemma 3 [ktmSucc (recL.norm.add ktmLeaf.norm), ktmSucc (l.norm.add r.norm)]).impE pS1
        let pS3 := (.lemma 3 [ktmSucc (ktmSucc (recL.norm.add ktmLeaf.norm)), ktmSucc (ktmSucc (l.norm.add r.norm))]).impE pS2
        let pNormResLe :=
          mkSubEqR tyN1 tyN1 (ktmNode recL ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) nd.norm
            (mkEqSym tyN1 nd.norm (.lemma 12 [l, r]))
            (mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc (ktmSucc (recL.norm.add ktmLeaf.norm)))) (ktmNode recL ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm))))
              (mkEqSym tyN1 (ktmNode recL ktmLeaf).norm (.lemma 12 [recL, ktmLeaf]))
              pS3)
        let cand := iterStepCand fPureTree tyPureTree (vNode l r) prStep b
        let pCandEq := .lemma 17 [l, r, b]
        let pCandNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
        let pCandLeB := mkSubTrans cand.norm nd.norm b.norm
          (mkSubEqL tyN1 tyN1 (ktmNode recL ktmLeaf).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe) pNdLeB
        mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree nd prStep b) (.impE (.ax (.i1 fPureTree tyPureTree (vNode l r) prStep b)) pCandLeB) pCandEq
      let pEq1 := mkFire b1 pRec1Le (.andE1 (.hyp 0))
      let pEq2 := mkFire b2 pRec2Le (.andE2 (.hyp 0))
      let pCon := mkCong tyPureTree (ktmNode (.var 0) ktmLeaf) (KTm.iter fPureTree tyPureTree l prStep b1) pRecEq
      .impI ((KFm.sub tyN1 tyN1 nd.norm b1.norm).and (KFm.sub tyN1 tyN1 nd.norm b2.norm))
        (mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree nd prStep b1) pEq1
          (mkEqTrans tyPureTree (ktmNode (KTm.iter fPureTree tyPureTree l prStep b1) ktmLeaf) pCon
            (mkEqSym tyPureTree (KTm.iter fPureTree tyPureTree nd prStep b2) pEq2)))
    (mkPureTreeInd (.var 2) phi pBase pSucc).getD .topI
}

private def e_prune_right_node : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.eq tyPureTree (prune_right (ktmNode (.var 0) (.var 1))) (ktmNode (prune_right (.var 0)) ktmLeaf),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let nd := ktmNode l r
    let recLB := KTm.iter fPureTree tyPureTree l prStep nd
    let pLleNd := .lemma 11 [l, r]
    let pRecEq := (.lemma 19 [nd, l, l]).impE (.andI pLleNd (subRefl tyN1 l.norm))
    let pPrLe := (.lemma 18 [l, l]).impE (subRefl tyN1 l.norm)
    let pAddLe := (.lemma 8 [(prune_right l).norm, l.norm, ktmLeaf.norm, r.norm]).impE (.andI pPrLe (.lemma 10 [r]))
    let pS1 := (.lemma 3 [(prune_right l).norm.add ktmLeaf.norm, l.norm.add r.norm]).impE pAddLe
    let pS2 := (.lemma 3 [ktmSucc ((prune_right l).norm.add ktmLeaf.norm), ktmSucc (l.norm.add r.norm)]).impE pS1
    let pS3 := (.lemma 3 [ktmSucc (ktmSucc ((prune_right l).norm.add ktmLeaf.norm)), ktmSucc (ktmSucc (l.norm.add r.norm))]).impE pS2
    let pNormResLe :=
      mkSubEqR tyN1 tyN1 (ktmNode (prune_right l) ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) nd.norm
        (mkEqSym tyN1 nd.norm (.lemma 12 [l, r]))
        (mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc (ktmSucc ((prune_right l).norm.add ktmLeaf.norm)))) (ktmNode (prune_right l) ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm))))
          (mkEqSym tyN1 (ktmNode (prune_right l) ktmLeaf).norm (.lemma 12 [prune_right l, ktmLeaf]))
          pS3)
    let cand := iterStepCand fPureTree tyPureTree (vNode l r) prStep nd
    let pCandEq1 := .lemma 17 [l, r, nd]
    let pCandEq2 := mkCong tyPureTree (ktmNode (.var 0) ktmLeaf) recLB pRecEq
    let pCandEq := mkEqTrans tyPureTree cand pCandEq1 pCandEq2
    let pCandNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
    let pCandLe := mkSubEqL tyN1 tyN1 (ktmNode (prune_right l) ktmLeaf).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
    mkEqTrans tyPureTree (prune_right nd) (.impE (.ax (.i1 fPureTree tyPureTree (vNode l r) prStep nd)) pCandLe) pCandEq
}

private def ldLeafAtBProof (b : KTm) (pLeB : KProof) : KProof :=
  let iterBody := KTm.iter fPureTree tyN1 (.var 0) (ktmRen (upRen Nat.succ) ldStep) (ktmShift b)
  let pMapOne : KProof := .ax (.d5One [tyPureTree] [iterBody])
  let pMapSum : KProof := .ax (.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] KTm.unit)
  let pInlMap := mkCong (Ty.one.sum (tyN1.prod tyN1)) (KTm.inl Ty.one (tyN1.prod tyN1) (.var 0))
    (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody]) pMapOne
  let pMapLeaf := mkEqTrans (Ty.one.sum (tyN1.prod tyN1)) (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapSum pInlMap
  let cand := iterStepCand fPureTree tyN1 vLeaf ldStep b
  let pCandCase := mkCong tyN1 ldStep (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapLeaf
  let pBeta := .ax (.d3BetaL (tyN1.prod tyN1) KTm.unit ktmZeroN1 (ktmSucc (.fst (.var 0))))
  let pCandEq := mkEqTrans tyN1 cand pCandCase pBeta
  let pCandNorm := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pCandEqL := mkEqTrans tyN1 cand.norm pCandNorm (.lemma 14 [])
  let pCandLe := mkSubEqL tyN1 tyN1 ktmLeaf.norm cand.norm b.norm (mkEqSym tyN1 cand.norm pCandEqL) pLeB
  let pI1 := .ax (.i1 fPureTree tyN1 vLeaf ldStep b)
  mkEqTrans tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep b) (.impE pI1 pCandLe) pCandEq

private def e_left_depth_leaf : KThmEntry := {
  ctx := [],
  goal := KFm.eq tyN1 (left_depth ktmLeaf) ktmZeroN1,
  budget := some Footprint.muIPV,
  proof := ldLeafAtBProof ktmLeaf (subRefl tyN1 ktmLeaf.norm)
}

private def e_ld_leaf_at_B : KThmEntry := {
  ctx := [tyPureTree],
  goal := (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm).imp (KFm.eq tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 0)) ktmZeroN1),
  budget := some Footprint.muIPV,
  proof := .impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm) (ldLeafAtBProof (.var 0) (.hyp 0))
}

private def e_ld_cand_eq : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := KFm.eq tyN1 (iterStepCand fPureTree tyN1 (vNode (.var 0) (.var 1)) ldStep (.var 2)) (ktmSucc (KTm.iter fPureTree tyN1 (.var 0) ldStep (.var 2))),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let b := KTm.var 2
    let v := vNode l r
    let iterBody := KTm.iter fPureTree tyN1 (.var 0) (ktmRen (upRen Nat.succ) ldStep) (ktmShift b)
    let pSumR := .ax (.d5SumR Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] (l.pair r))
    let pProd := .ax (.d5Prod (.var 0) (.var 0) [tyPureTree] [iterBody] l r)
    let pInrProd := mkCong (Ty.one.sum (tyN1.prod tyN1)) (KTm.inr Ty.one (tyN1.prod tyN1) (.var 0))
      (KTm.map ((.var 0).prod (.var 0)) [tyPureTree] (l.pair r) [iterBody]) pProd
    let ml := KTm.map (.var 0) [tyPureTree] l [iterBody]
    let mr := KTm.map (.var 0) [tyPureTree] r [iterBody]
    let pMapV := mkEqTrans (Ty.one.sum (tyN1.prod tyN1)) (KTm.map fPureTree [tyPureTree] v [iterBody]) pSumR pInrProd
    let pCand1 := mkCong tyN1 ldStep (KTm.map fPureTree [tyPureTree] v [iterBody]) pMapV
    let pBetaR := .ax (.d3BetaR Ty.one (ml.pair mr) ktmZeroN1 (ktmSucc (.fst (.var 0))))
    let pFst := mkCong tyN1 (ktmSucc (.var 0)) (ml.pair mr).fst (.ax (.d2Fst ml mr))
    let pVar := mkCong tyN1 (ktmSucc (.var 0)) ml (.ax (.d5Var [tyPureTree] [iterBody] 0 l))
    mkEqTrans tyN1 (iterStepCand fPureTree tyN1 v ldStep b) pCand1
      (mkEqTrans tyN1 (KTm.case (KTm.inr Ty.one (tyN1.prod tyN1) (ml.pair mr)) ktmZeroN1 (ktmSucc (.fst (.var 0)))) pBetaR
        (mkEqTrans tyN1 (ktmSucc (ml.pair mr).fst) pFst pVar))
}

private def mkLdResNormLeNode (resL l r : KTm) (pResLeL : KProof) : KProof :=
  let pRGe0 := .lemma 0 [r.norm]
  let pAddLe := (.lemma 8 [resL.norm, l.norm, ktmZeroN1, r.norm]).impE (.andI pResLeL pRGe0)
  let pLAdd0 := mkSubEqL tyN1 tyN1 (resL.norm.add ktmZeroN1) resL.norm (l.norm.add r.norm) (.lemma 4 [resL.norm]) pAddLe
  let pS1 := (.lemma 3 [resL.norm, l.norm.add r.norm]).impE pLAdd0
  let pS2 := (.lemma 3 [ktmSucc resL.norm, ktmSucc (l.norm.add r.norm)]).impE pS1
  let pS3 := mkSubTrans (ktmSucc (ktmSucc resL.norm)) (ktmSucc (ktmSucc (l.norm.add r.norm)))
    (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) pS2 (.lemma 1 [ktmSucc (ktmSucc (l.norm.add r.norm))])
  mkSubEqR tyN1 tyN1 (ktmSucc resL).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) (ktmNode l r).norm
    (mkEqSym tyN1 (ktmNode l r).norm (.lemma 12 [l, r]))
    (mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc resL.norm)) (ktmSucc resL).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm))))
      (mkEqSym tyN1 (ktmSucc resL).norm (.lemma 13 [resL]))
      pS3)

private def e_ld_norm_le_bound : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := (KFm.sub tyN1 tyN1 (.var 1).norm (.var 0).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyN1 (.var 1) ldStep (.var 0)).norm (.var 1).norm),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (.var 0).norm (.var 1).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyN1 (.var 0) ldStep (.var 1)).norm (.var 0).norm)
    let pBase :=
      let pIterEqZ := (.lemma 22 [.var 0]).impE (.hyp 0)
      let pIterNormEq := mkCong tyN1 (.norm (.var 0)) (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 0)) pIterEqZ
      let pIterEqL := mkEqTrans tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 0)).norm pIterNormEq (.lemma 14 [])
      .impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm)
        (mkSubEqL tyN1 tyN1 ktmLeaf.norm (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 0)).norm ktmLeaf.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 0)).norm pIterEqL)
          (subRefl tyN1 ktmLeaf.norm))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b := KTm.var 2
      let nd := ktmNode l r
      let recL := KTm.iter fPureTree tyN1 l ldStep b
      let pLleNd := .lemma 11 [l, r]
      let pLleB := mkSubTrans l.norm nd.norm b.norm pLleNd (.hyp 0)
      let pRecNormLe := (.hyp 2).impE pLleB
      let pNormResLe := mkLdResNormLeNode recL l r pRecNormLe
      let cand := iterStepCand fPureTree tyN1 (vNode l r) ldStep b
      let pCandEq := .lemma 23 [l, r, b]
      let pCandNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
      let pCandNormLeNd := mkSubEqL tyN1 tyN1 (ktmSucc recL).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
      let pCandNormLeB := mkSubTrans cand.norm nd.norm b.norm pCandNormLeNd (.hyp 0)
      let pIterEqCand := (.ax (.i1 fPureTree tyN1 (vNode l r) ldStep b)).impE pCandNormLeB
      let pIterNormEq := mkCong tyN1 (.norm (.var 0)) (KTm.iter fPureTree tyN1 nd ldStep b) pIterEqCand
      .impI (KFm.sub tyN1 tyN1 nd.norm b.norm)
        (mkSubEqL tyN1 tyN1 cand.norm (KTm.iter fPureTree tyN1 nd ldStep b).norm nd.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyN1 nd ldStep b).norm pIterNormEq) pCandNormLeNd)
    (mkPureTreeInd (.var 1) phi pBase pSucc).getD .topI
}

private def e_ld_bound_inv : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := ((KFm.sub tyN1 tyN1 (.var 2).norm (.var 0).norm).and (KFm.sub tyN1 tyN1 (.var 2).norm (.var 1).norm)).imp
    (KFm.eq tyN1 (KTm.iter fPureTree tyN1 (.var 2) ldStep (.var 0)) (KTm.iter fPureTree tyN1 (.var 2) ldStep (.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := ((KFm.sub tyN1 tyN1 (.var 0).norm (.var 1).norm).and (KFm.sub tyN1 tyN1 (.var 0).norm (.var 2).norm)).imp
      (KFm.eq tyN1 (KTm.iter fPureTree tyN1 (.var 0) ldStep (.var 1)) (KTm.iter fPureTree tyN1 (.var 0) ldStep (.var 2)))
    let pBase :=
      let p1 := (.lemma 22 [.var 0]).impE (.andE1 (.hyp 0))
      let p2 := (.lemma 22 [.var 1]).impE (.andE2 (.hyp 0))
      .impI ((KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 0).norm).and (KFm.sub tyN1 tyN1 ktmLeaf.norm (.var 1).norm))
        (mkEqTrans tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 0)) p1 (mkEqSym tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (.var 1)) p2))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b1 := KTm.var 2
      let b2 := KTm.var 3
      let nd := ktmNode l r
      let pLleNd := .lemma 11 [l, r]
      let pLleB1 := mkSubTrans l.norm nd.norm b1.norm pLleNd (.andE1 (.hyp 0))
      let pLleB2 := mkSubTrans l.norm nd.norm b2.norm pLleNd (.andE2 (.hyp 0))
      let pRecEq := (.hyp 2).impE (.andI pLleB1 pLleB2)
      let pRec1Le := (.lemma 24 [b1, l]).impE pLleB1
      let pRec2Le := (.lemma 24 [b2, l]).impE pLleB2
      let mkFire (b : KTm) (pRecLe : KProof) (pNdLeB : KProof) : KProof :=
        let recL := KTm.iter fPureTree tyN1 l ldStep b
        let pNormResLe := mkLdResNormLeNode recL l r pRecLe
        let cand := iterStepCand fPureTree tyN1 (vNode l r) ldStep b
        let pCandEq := .lemma 23 [l, r, b]
        let pCandNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
        let pCandLeB := mkSubTrans cand.norm nd.norm b.norm
          (mkSubEqL tyN1 tyN1 (ktmSucc recL).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe) pNdLeB
        mkEqTrans tyN1 (KTm.iter fPureTree tyN1 nd ldStep b) (.impE (.ax (.i1 fPureTree tyN1 (vNode l r) ldStep b)) pCandLeB) pCandEq
      let pEq1 := mkFire b1 pRec1Le (.andE1 (.hyp 0))
      let pEq2 := mkFire b2 pRec2Le (.andE2 (.hyp 0))
      let pCon := mkCong tyN1 (ktmSucc (.var 0)) (KTm.iter fPureTree tyN1 l ldStep b1) pRecEq
      .impI ((KFm.sub tyN1 tyN1 nd.norm b1.norm).and (KFm.sub tyN1 tyN1 nd.norm b2.norm))
        (mkEqTrans tyN1 (KTm.iter fPureTree tyN1 nd ldStep b1) pEq1
          (mkEqTrans tyN1 (ktmSucc (KTm.iter fPureTree tyN1 l ldStep b1)) pCon
            (mkEqSym tyN1 (KTm.iter fPureTree tyN1 nd ldStep b2) pEq2)))
    (mkPureTreeInd (.var 2) phi pBase pSucc).getD .topI
}

private def e_left_depth_node : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.eq tyN1 (left_depth (ktmNode (.var 0) (.var 1))) (ktmSucc (left_depth (.var 0))),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let nd := ktmNode l r
    let recLB := KTm.iter fPureTree tyN1 l ldStep nd
    let pLleNd := .lemma 11 [l, r]
    let pRecEq := (.lemma 25 [nd, l, l]).impE (.andI pLleNd (subRefl tyN1 l.norm))
    let pLdLe := (.lemma 24 [l, l]).impE (subRefl tyN1 l.norm)
    let pNormResLe := mkLdResNormLeNode (left_depth l) l r pLdLe
    let cand := iterStepCand fPureTree tyN1 (vNode l r) ldStep nd
    let pCandEq1 := .lemma 23 [l, r, nd]
    let pCandEq2 := mkCong tyN1 (ktmSucc (.var 0)) recLB pRecEq
    let pCandEq := mkEqTrans tyN1 cand pCandEq1 pCandEq2
    let pCandNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
    let pCandLe := mkSubEqL tyN1 tyN1 (ktmSucc (left_depth l)).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
    mkEqTrans tyN1 (left_depth nd) (.impE (.ax (.i1 fPureTree tyN1 (vNode l r) ldStep nd)) pCandLe) pCandEq
}

private def e_prune_right_idem : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.eq tyPureTree (prune_right (prune_right (.var 0))) (prune_right (.var 0)),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyPureTree (prune_right (prune_right (.var 0))) (prune_right (.var 0))
    let pBase := mkCong tyPureTree (prune_right (.var 0)) (prune_right ktmLeaf) (.lemma 15 [])
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let nd := ktmNode l r
      let pNode := .lemma 20 [l, r]
      let p1 := mkCong tyPureTree (prune_right (.var 0)) (prune_right nd) pNode
      let p2 := .lemma 20 [prune_right l, ktmLeaf]
      let p3 := mkCong tyPureTree (ktmNode (.var 0) ktmLeaf) (prune_right (prune_right l)) (.hyp 1)
      let p4 := mkEqSym tyPureTree (prune_right nd) pNode
      mkEqTrans tyPureTree (prune_right (prune_right nd)) p1
        (mkEqTrans tyPureTree (prune_right (ktmNode (prune_right l) ktmLeaf)) p2
          (mkEqTrans tyPureTree (ktmNode (prune_right (prune_right l)) ktmLeaf) p3 p4))
    (mkPureTreeInd (.var 0) phi pBase pSucc).getD .topI
}

private def e_left_depth_prune : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.eq tyN1 (left_depth (prune_right (.var 0))) (left_depth (.var 0)),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyN1 (left_depth (prune_right (.var 0))) (left_depth (.var 0))
    let pBase := mkCong tyN1 (left_depth (.var 0)) (prune_right ktmLeaf) (.lemma 15 [])
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let nd := ktmNode l r
      let pNode := .lemma 20 [l, r]
      let p1 := mkCong tyN1 (left_depth (.var 0)) (prune_right nd) pNode
      let p2 := .lemma 26 [prune_right l, ktmLeaf]
      let p3 := mkCong tyN1 (ktmSucc (.var 0)) (left_depth (prune_right l)) (.hyp 1)
      let p4 := mkEqSym tyN1 (left_depth nd) (.lemma 26 [l, r])
      mkEqTrans tyN1 (left_depth (prune_right nd)) p1
        (mkEqTrans tyN1 (left_depth (ktmNode (prune_right l) ktmLeaf)) p2
          (mkEqTrans tyN1 (ktmSucc (left_depth (prune_right l))) p3 p4))
    (mkPureTreeInd (.var 0) phi pBase pSucc).getD .topI
}

private def allEntries : List KThmEntry := [
  e_n1_zero_le,          -- 0
  e_n1_le_succ,          -- 1
  e_n1_le_zero_succ,     -- 2
  e_n1_succ_le_mono,     -- 3
  e_n1_add_zero_r,       -- 4
  e_n1_add_succ_r,       -- 5
  e_n1_add_le_mono_l,    -- 6
  e_n1_add_le_mono_r,    -- 7
  e_n1_add_le_mono,      -- 8
  e_leaf_le_tree,        -- 9
  e_leaf_norm_le,        -- 10
  e_node_left_norm_le,   -- 11
  e_norm_node,           -- 12
  e_norm_succ,           -- 13
  e_norm_zero_eq_leaf,   -- 14
  e_prune_right_leaf,    -- 15
  e_pr_leaf_at_B,        -- 16
  e_pr_cand_eq,          -- 17
  e_pr_norm_le_bound,    -- 18
  e_pr_bound_inv,        -- 19
  e_prune_right_node,    -- 20
  e_left_depth_leaf,     -- 21
  e_ld_leaf_at_B,        -- 22
  e_ld_cand_eq,          -- 23
  e_ld_norm_le_bound,    -- 24
  e_ld_bound_inv,        -- 25
  e_left_depth_node,     -- 26
  e_prune_right_idem,    -- 27
  e_left_depth_prune     -- 28
]

private example : checkModule (allEntries.take 9) = true := rfl
private example : checkModule (allEntries.take 16) = true := rfl
private example : checkModule (allEntries.take 21) = true := rfl
private example : checkModule (allEntries.take 27) = true := rfl

private theorem allValid : ModuleValid allEntries :=
  checkModule_sound allEntries rfl

theorem prune_right_leaf : NDPrv Footprint.muIPV [] [] (.eq tyPureTree (prune_right ktmLeaf) ktmLeaf) :=
  allValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem prune_right_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyPureTree (prune_right (ktmNode (.var 0) (.var 1))) (ktmNode (prune_right (.var 0)) ktmLeaf)) :=
  allValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem left_depth_leaf : NDPrv Footprint.muIPV [] [] (.eq tyN1 (left_depth ktmLeaf) ktmZeroN1) :=
  allValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem left_depth_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyN1 (left_depth (ktmNode (.var 0) (.var 1))) (ktmSucc (left_depth (.var 0)))) :=
  allValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem prune_right_idem : NDPrv Footprint.muIPV [tyPureTree] [] (.eq tyPureTree (prune_right (prune_right (.var 0))) (prune_right (.var 0))) :=
  allValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem left_depth_prune : NDPrv Footprint.muIPV [tyPureTree] [] (.eq tyN1 (left_depth (prune_right (.var 0))) (left_depth (.var 0))) :=
  allValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
