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

private def prStep : KTm := KTm.case (KTm.var 0) ktmLeaf (ktmNode (KTm.fst (KTm.var 0)) ktmLeaf)
private def ldStep : KTm := KTm.case (KTm.var 0) ktmZeroN1 (ktmSucc (KTm.fst (KTm.var 0)))
private def vLeaf : KTm := KTm.inl Ty.one (tyPureTree.prod tyPureTree) KTm.unit
private def vNode (l r : KTm) : KTm := KTm.inr Ty.one (tyPureTree.prod tyPureTree) (l.pair r)

private def subRefl (sig : Ty) (tm : KTm) : KProof :=
  (mkSubReflOfTy sig tm).getD KProof.topI

private def mkSubTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  KProof.impE (KProof.ax (KAxiom.s5Trans a b c)) (KProof.andI p1 p2)

private def mkSubEqL (sig tau : Ty) (s t rhs : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (KTm.var 0) (ktmShift rhs)) pEq pSub

private def mkSubEqR (sig tau : Ty) (lhs s t : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (ktmShift lhs) (KTm.var 0)) pEq pSub

private def mkN1LeSucc (x : KTm) : KProof :=
  let inrX := KTm.inr Ty.one tyN1 x
  let pLeInr : KProof :=
    KProof.impE (KProof.andE2 (KProof.ax (KAxiom.s3R Ty.one x x)))
      (KProof.orI2 KFm.bot (subRefl tyN1 x))
  KProof.impE (KProof.andE2 (KProof.ax (KAxiom.s4 fN1 x inrX)))
    (KProof.orI2 (KFm.eq tyN1 x (ktmSucc x)) pLeInr)

private def e_n1_zero_le : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0)
    let pBase := subRefl tyN1 ktmZeroN1
    let pSucc := mkSubTrans ktmZeroN1 (KTm.var 0) (ktmSucc (KTm.var 0)) (KProof.hyp 0) (mkN1LeSucc (KTm.var 0))
    (mkN1Ind (KTm.var 0) phi pBase pSucc).getD KProof.topI
}

private def e_n1_le_succ : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.sub tyN1 tyN1 (KTm.var 0) (ktmSucc (KTm.var 0)),
  budget := some Footprint.muIPV,
  proof := mkN1LeSucc (KTm.var 0)
}

private def e_n1_le_zero_succ : KThmEntry := {
  ctx := [tyN1],
  goal := (KFm.sub tyN1 tyN1 (KTm.var 0) ktmZeroN1).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc ktmZeroN1)),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (KTm.var 0) ktmZeroN1).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc ktmZeroN1))
    let pBase := KProof.impI (KFm.sub tyN1 tyN1 ktmZeroN1 ktmZeroN1) (subRefl tyN1 (ktmSucc ktmZeroN1))
    let pSucc :=
      let goal := KFm.sub tyN1 tyN1 (ktmSucc (ktmSucc (KTm.var 0))) (ktmSucc ktmZeroN1)
      let vZero := KTm.inl Ty.one tyN1 KTm.unit
      let pOr1 := KProof.impE (KProof.andE1 (KProof.ax (KAxiom.s4 fN1 (ktmSucc (KTm.var 0)) vZero))) (KProof.hyp 0)
      let pBr1 :=
        let pOutEq := mkCong (Ty.one.sum tyN1) (KTm.out (KTm.var 0)) (ktmSucc (KTm.var 0)) (KProof.hyp 0)
        let pL := mkEqSym (Ty.one.sum tyN1) (ktmSucc (KTm.var 0)).out (KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 (KTm.var 0))))
        let pR := KProof.ax (KAxiom.d4Beta fN1 vZero)
        let pInrEqInl := mkEqTrans (Ty.one.sum tyN1) (KTm.inr Ty.one tyN1 (KTm.var 0)) pL
          (mkEqTrans (Ty.one.sum tyN1) (ktmSucc (KTm.var 0)).out pOutEq pR)
        let pInlEqInr := mkEqSym (Ty.one.sum tyN1) (KTm.inr Ty.one tyN1 (KTm.var 0)) pInrEqInl
        KProof.botE goal (KProof.impE (KProof.ax (KAxiom.d3Disj KTm.unit (KTm.var 0))) pInlEqInr)
      let pBr2 :=
        let pOr2 := KProof.impE (KProof.andE1 (KProof.ax (KAxiom.s3L tyN1 (ktmSucc (KTm.var 0)) KTm.unit))) (KProof.hyp 0)
        let p2a := KProof.botE goal (KProof.hyp 0)
        let p2b := KProof.botE goal (KProof.impE (KProof.andE1 (KProof.ax (KAxiom.s1 (ktmSucc (KTm.var 0))))) (KProof.hyp 0))
        KProof.orE pOr2 p2a p2b
      KProof.impI (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) ktmZeroN1) (KProof.orE pOr1 pBr1 pBr2)
    (mkN1Ind (KTm.var 0) phi pBase pSucc).getD KProof.topI
}

private def e_n1_succ_le_mono : KThmEntry := {
  ctx := [tyN1, tyN1],
  goal := (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 0)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0)))
    let pBase := KProof.lemma 2 [KTm.var 0]
    let pSucc :=
      let goal := KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (ktmSucc (KTm.var 0)))
      let pOr1 := KProof.impE (KProof.andE1 (KProof.ax (KAxiom.s4 fN1 (KTm.var 1) (KTm.inr Ty.one tyN1 (KTm.var 0))))) (KProof.hyp 0)
      let pBr1 :=
        let pSuccEq := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.var 1) (KProof.hyp 0)
        mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc (KTm.var 0))) (ktmSucc (KTm.var 1)) (ktmSucc (ktmSucc (KTm.var 0)))
          (mkEqSym tyN1 (ktmSucc (KTm.var 1)) pSuccEq) (subRefl tyN1 (ktmSucc (ktmSucc (KTm.var 0))))
      let pBr2 :=
        let pOr2 := KProof.impE (KProof.andE1 (KProof.ax (KAxiom.s3R Ty.one (KTm.var 1) (KTm.var 0)))) (KProof.hyp 0)
        let p2a := KProof.botE goal (KProof.hyp 0)
        let p2b :=
          let pIH := KProof.impE (KProof.hyp 3) (KProof.hyp 0)
          mkSubTrans (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0)) (ktmSucc (ktmSucc (KTm.var 0)))
            pIH (KProof.lemma 1 [ktmSucc (KTm.var 0)])
        KProof.orE pOr2 p2a p2b
      KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 1) (ktmSucc (KTm.var 0))) (KProof.orE pOr1 pBr1 pBr2)
    (mkN1Ind (KTm.var 1) phi pBase pSucc).getD KProof.topI
}

private def e_n1_add_zero_r : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.eq tyN1 ((KTm.var 0).add ktmZeroN1) (KTm.var 0),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyN1 ((KTm.var 0).add ktmZeroN1) (KTm.var 0)
    let pBase := KProof.ax (KAxiom.n1AddZero ktmZeroN1)
    let pSucc :=
      let p1 := KProof.ax (KAxiom.n1AddSucc (KTm.var 0) ktmZeroN1)
      let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((KTm.var 0).add ktmZeroN1) (KProof.hyp 0)
      mkEqTrans tyN1 ((ktmSucc (KTm.var 0)).add ktmZeroN1) p1 p2
    (mkN1Ind (KTm.var 0) phi pBase pSucc).getD KProof.topI
}

private def e_n1_add_succ_r : KThmEntry := {
  ctx := [tyN1, tyN1],
  goal := KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 1))) (ktmSucc ((KTm.var 0).add (KTm.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 2))) (ktmSucc ((KTm.var 0).add (KTm.var 2)))
    let pBase :=
      let p1 := KProof.ax (KAxiom.n1AddZero (ktmSucc (KTm.var 1)))
      let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.var 1) (mkEqSym tyN1 (ktmZeroN1.add (KTm.var 1)) (KProof.ax (KAxiom.n1AddZero (KTm.var 1))))
      mkEqTrans tyN1 (ktmZeroN1.add (ktmSucc (KTm.var 1))) p1 p2
    let pSucc :=
      let p1 := KProof.ax (KAxiom.n1AddSucc (KTm.var 0) (ktmSucc (KTm.var 2)))
      let p2 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((KTm.var 0).add (ktmSucc (KTm.var 2))) (KProof.hyp 0)
      let p3 := mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmSucc ((KTm.var 0).add (KTm.var 2))) (mkEqSym tyN1 ((ktmSucc (KTm.var 0)).add (KTm.var 2)) (KProof.ax (KAxiom.n1AddSucc (KTm.var 0) (KTm.var 2))))
      mkEqTrans tyN1 ((ktmSucc (KTm.var 0)).add (ktmSucc (KTm.var 2))) p1 (mkEqTrans tyN1 (ktmSucc ((KTm.var 0).add (ktmSucc (KTm.var 2)))) p2 p3)
    (mkN1Ind (KTm.var 0) phi pBase pSucc).getD KProof.topI
}

private def e_n1_add_le_mono_l : KThmEntry := {
  ctx := [tyN1, tyN1, tyN1],
  goal := (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 ((KTm.var 0).add (KTm.var 2)) ((KTm.var 1).add (KTm.var 2))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2)).imp (KFm.sub tyN1 tyN1 ((KTm.var 1).add (KTm.var 0)) ((KTm.var 2).add (KTm.var 0)))
    let pBase :=
      let pL := mkEqSym tyN1 ((KTm.var 0).add ktmZeroN1) (KProof.lemma 4 [KTm.var 0])
      let pR := KProof.lemma 4 [KTm.var 1]
      KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1))
        (mkSubEqR tyN1 tyN1 ((KTm.var 0).add ktmZeroN1) (KTm.var 1) ((KTm.var 1).add ktmZeroN1) (mkEqSym tyN1 ((KTm.var 1).add ktmZeroN1) pR)
          (mkSubEqL tyN1 tyN1 (KTm.var 0) ((KTm.var 0).add ktmZeroN1) (KTm.var 1) pL (KProof.hyp 0)))
    let pSucc :=
      let pIH := KProof.impE (KProof.hyp 1) (KProof.hyp 0)
      let pStep := KProof.impE (KProof.lemma 3 [(KTm.var 1).add (KTm.var 0), (KTm.var 2).add (KTm.var 0)]) pIH
      let pL := mkEqSym tyN1 ((KTm.var 1).add (ktmSucc (KTm.var 0))) (KProof.lemma 5 [KTm.var 1, KTm.var 0])
      let pR := mkEqSym tyN1 ((KTm.var 2).add (ktmSucc (KTm.var 0))) (KProof.lemma 5 [KTm.var 2, KTm.var 0])
      KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2))
        (mkSubEqR tyN1 tyN1 ((KTm.var 1).add (ktmSucc (KTm.var 0))) (ktmSucc ((KTm.var 2).add (KTm.var 0))) ((KTm.var 2).add (ktmSucc (KTm.var 0))) pR
          (mkSubEqL tyN1 tyN1 (ktmSucc ((KTm.var 1).add (KTm.var 0))) ((KTm.var 1).add (ktmSucc (KTm.var 0))) (ktmSucc ((KTm.var 2).add (KTm.var 0))) pL pStep))
    (mkN1Ind (KTm.var 2) phi pBase pSucc).getD KProof.topI
}

private def e_n1_add_le_mono_r : KThmEntry := {
  ctx := [tyN1, tyN1, tyN1],
  goal := (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 ((KTm.var 2).add (KTm.var 0)) ((KTm.var 2).add (KTm.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2)).imp (KFm.sub tyN1 tyN1 ((KTm.var 0).add (KTm.var 1)) ((KTm.var 0).add (KTm.var 2)))
    let pBase :=
      let pL := mkEqSym tyN1 (ktmZeroN1.add (KTm.var 0)) (KProof.ax (KAxiom.n1AddZero (KTm.var 0)))
      let pR := mkEqSym tyN1 (ktmZeroN1.add (KTm.var 1)) (KProof.ax (KAxiom.n1AddZero (KTm.var 1)))
      KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1))
        (mkSubEqR tyN1 tyN1 (ktmZeroN1.add (KTm.var 0)) (KTm.var 1) (ktmZeroN1.add (KTm.var 1)) pR
          (mkSubEqL tyN1 tyN1 (KTm.var 0) (ktmZeroN1.add (KTm.var 0)) (KTm.var 1) pL (KProof.hyp 0)))
    let pSucc :=
      let pIH := KProof.impE (KProof.hyp 1) (KProof.hyp 0)
      let pStep := KProof.impE (KProof.lemma 3 [(KTm.var 0).add (KTm.var 1), (KTm.var 0).add (KTm.var 2)]) pIH
      let pL := mkEqSym tyN1 ((ktmSucc (KTm.var 0)).add (KTm.var 1)) (KProof.ax (KAxiom.n1AddSucc (KTm.var 0) (KTm.var 1)))
      let pR := mkEqSym tyN1 ((ktmSucc (KTm.var 0)).add (KTm.var 2)) (KProof.ax (KAxiom.n1AddSucc (KTm.var 0) (KTm.var 2)))
      KProof.impI (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2))
        (mkSubEqR tyN1 tyN1 ((ktmSucc (KTm.var 0)).add (KTm.var 1)) (ktmSucc ((KTm.var 0).add (KTm.var 2))) ((ktmSucc (KTm.var 0)).add (KTm.var 2)) pR
          (mkSubEqL tyN1 tyN1 (ktmSucc ((KTm.var 0).add (KTm.var 1))) ((ktmSucc (KTm.var 0)).add (KTm.var 1)) (ktmSucc ((KTm.var 0).add (KTm.var 2))) pL pStep))
    (mkN1Ind (KTm.var 2) phi pBase pSucc).getD KProof.topI
}

private def e_n1_add_le_mono : KThmEntry := {
  ctx := [tyN1, tyN1, tyN1, tyN1],
  goal := ((KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).and (KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.var 3))).imp (KFm.sub tyN1 tyN1 ((KTm.var 0).add (KTm.var 2)) ((KTm.var 1).add (KTm.var 3))),
  budget := some Footprint.muIPV,
  proof :=
    KProof.impI ((KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).and (KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.var 3)))
      (mkSubTrans ((KTm.var 0).add (KTm.var 2)) ((KTm.var 1).add (KTm.var 2)) ((KTm.var 1).add (KTm.var 3))
        (KProof.impE (KProof.lemma 6 [KTm.var 0, KTm.var 1, KTm.var 2]) (KProof.andE1 (KProof.hyp 0)))
        (KProof.impE (KProof.lemma 7 [KTm.var 2, KTm.var 3, KTm.var 1]) (KProof.andE2 (KProof.hyp 0))))
}

private def mkSubLeftInNode (l r : KTm) : KProof :=
  let pr := l.pair r
  let inrPr := vNode l r
  let p1 := KProof.impE (KProof.andE2 (KProof.ax (KAxiom.s2 l l r)))
    (KProof.orI1 (KProof.orI2 KFm.bot (subRefl tyPureTree l)) (KFm.sub tyPureTree tyPureTree l r))
  let p2 := KProof.impE (KProof.andE2 (KProof.ax (KAxiom.s3R Ty.one pr pr)))
    (KProof.orI2 KFm.bot (subRefl (tyPureTree.prod tyPureTree) pr))
  let p3 := KProof.impE (KProof.andE2 (KProof.ax (KAxiom.s4 fPureTree inrPr inrPr)))
    (KProof.orI2 KFm.bot (subRefl (unfoldMu fPureTree) inrPr))
  mkSubTrans l pr (ktmNode l r) p1 (mkSubTrans pr inrPr (ktmNode l r) p2 p3)

private def e_leaf_le_tree : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.sub tyPureTree tyPureTree ktmLeaf (KTm.var 0),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.sub tyPureTree tyPureTree ktmLeaf (KTm.var 0)
    let pBase := subRefl tyPureTree ktmLeaf
    let pSucc := mkSubTrans ktmLeaf (KTm.var 1) (ktmNode (KTm.var 1) (KTm.var 0)) (KProof.hyp 1) (mkSubLeftInNode (KTm.var 1) (KTm.var 0))
    (mkPureTreeInd (KTm.var 0) phi pBase pSucc).getD KProof.topI
}

private def e_leaf_norm_le : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm,
  budget := some Footprint.muIPV,
  proof := KProof.impE (KProof.ax (KAxiom.s5NormMono ktmLeaf (KTm.var 0))) (KProof.lemma 9 [KTm.var 0])
}

private def e_node_left_norm_le : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.sub tyN1 tyN1 (KTm.var 0).norm (ktmNode (KTm.var 0) (KTm.var 1)).norm,
  budget := some Footprint.muIPV,
  proof := KProof.impE (KProof.ax (KAxiom.s5NormMono (KTm.var 0) (ktmNode (KTm.var 0) (KTm.var 1)))) (mkSubLeftInNode (KTm.var 0) (KTm.var 1))
}

private def e_norm_node : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.eq tyN1 (ktmNode (KTm.var 0) (KTm.var 1)).norm (ktmSucc (ktmSucc (ktmSucc ((KTm.var 0).norm.add (KTm.var 1).norm)))),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let pr := l.pair r
    let pIn := KProof.ax (KAxiom.n2In fPureTree (vNode l r))
    let pInr := mkCong tyN1 (ktmSucc (KTm.var 0)) (vNode l r).norm (KProof.ax (KAxiom.n2Inr Ty.one pr))
    let pPair := mkCong tyN1 (ktmSucc (ktmSucc (KTm.var 0))) pr.norm (KProof.ax (KAxiom.n2Pair l r))
    mkEqTrans tyN1 (ktmNode l r).norm pIn (mkEqTrans tyN1 (ktmSucc (vNode l r).norm) pInr pPair)
}

private def e_norm_succ : KThmEntry := {
  ctx := [tyN1],
  goal := KFm.eq tyN1 (ktmSucc (KTm.var 0)).norm (ktmSucc (ktmSucc (KTm.var 0).norm)),
  budget := some Footprint.muIPV,
  proof :=
    let pIn := KProof.ax (KAxiom.n2In fN1 (KTm.inr Ty.one tyN1 (KTm.var 0)))
    let pInr := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inr Ty.one tyN1 (KTm.var 0)).norm (KProof.ax (KAxiom.n2Inr Ty.one (KTm.var 0)))
    mkEqTrans tyN1 (ktmSucc (KTm.var 0)).norm pIn pInr
}

private def e_norm_zero_eq_leaf : KThmEntry := {
  ctx := [],
  goal := KFm.eq tyN1 ktmZeroN1.norm ktmLeaf.norm,
  budget := some Footprint.muIPV,
  proof :=
    let pZIn := KProof.ax (KAxiom.n2In fN1 (KTm.inl Ty.one tyN1 KTm.unit))
    let pZInl := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inl Ty.one tyN1 KTm.unit).norm (KProof.ax (KAxiom.n2Inl tyN1 KTm.unit))
    let pZNorm := mkEqTrans tyN1 ktmZeroN1.norm pZIn pZInl
    let pLIn := KProof.ax (KAxiom.n2In fPureTree vLeaf)
    let pLInl := mkCong tyN1 (ktmSucc (KTm.var 0)) vLeaf.norm (KProof.ax (KAxiom.n2Inl (tyPureTree.prod tyPureTree) KTm.unit))
    let pLNorm := mkEqTrans tyN1 ktmLeaf.norm pLIn pLInl
    mkEqTrans tyN1 ktmZeroN1.norm pZNorm (mkEqSym tyN1 ktmLeaf.norm pLNorm)
}

private def prLeafAtBProof (b : KTm) (pLeB : KProof) : KProof :=
  let iterBody := KTm.iter fPureTree tyPureTree (KTm.var 0) (ktmRen (upRen Nat.succ) prStep) (ktmShift b)
  let pMapOne := KProof.ax (KAxiom.d5One [tyPureTree] [iterBody])
  let pMapSum := KProof.ax (KAxiom.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] KTm.unit)
  let pInlMap := mkCong (unfoldMu fPureTree) (KTm.inl Ty.one (tyPureTree.prod tyPureTree) (KTm.var 0))
    (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody]) pMapOne
  let pMapLeaf := mkEqTrans (unfoldMu fPureTree) (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapSum pInlMap
  let cand := iterStepCand fPureTree tyPureTree vLeaf prStep b
  let pCandCase := mkCong tyPureTree prStep (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapLeaf
  let pBeta := KProof.ax (KAxiom.d3BetaL (tyPureTree.prod tyPureTree) KTm.unit ktmLeaf (ktmNode (KTm.fst (KTm.var 0)) ktmLeaf))
  let pCandEq := mkEqTrans tyPureTree cand pCandCase pBeta
  let pCandNorm := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
  let pCandLe := mkSubEqL tyN1 tyN1 ktmLeaf.norm cand.norm b.norm (mkEqSym tyN1 cand.norm pCandNorm) pLeB
  let pI1 := KProof.ax (KAxiom.i1 fPureTree tyPureTree vLeaf prStep b)
  mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep b) (KProof.impE pI1 pCandLe) pCandEq

private def e_prune_right_leaf : KThmEntry := {
  ctx := [],
  goal := KFm.eq tyPureTree (prune_right ktmLeaf) ktmLeaf,
  budget := some Footprint.muIPV,
  proof := prLeafAtBProof ktmLeaf (subRefl tyN1 ktmLeaf.norm)
}

private def e_pr_leaf_at_B : KThmEntry := {
  ctx := [tyPureTree],
  goal := (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm).imp (KFm.eq tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep (KTm.var 0)) ktmLeaf),
  budget := some Footprint.muIPV,
  proof := KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm) (prLeafAtBProof (KTm.var 0) (KProof.hyp 0))
}

private def e_pr_cand_eq : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := KFm.eq tyPureTree (iterStepCand fPureTree tyPureTree (vNode (KTm.var 0) (KTm.var 1)) prStep (KTm.var 2)) (ktmNode (KTm.iter fPureTree tyPureTree (KTm.var 0) prStep (KTm.var 2)) ktmLeaf),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let b := KTm.var 2
    let v := vNode l r
    let iterBody := KTm.iter fPureTree tyPureTree (KTm.var 0) (ktmRen (upRen Nat.succ) prStep) (ktmShift b)
    let pSumR := KProof.ax (KAxiom.d5SumR Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] (l.pair r))
    let pProd := KProof.ax (KAxiom.d5Prod (Ty.var 0) (Ty.var 0) [tyPureTree] [iterBody] l r)
    let pInrProd := mkCong (unfoldMu fPureTree) (KTm.inr Ty.one (tyPureTree.prod tyPureTree) (KTm.var 0))
      (KTm.map ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] (l.pair r) [iterBody]) pProd
    let ml := KTm.map (Ty.var 0) [tyPureTree] l [iterBody]
    let mr := KTm.map (Ty.var 0) [tyPureTree] r [iterBody]
    let pMapV := mkEqTrans (unfoldMu fPureTree) (KTm.map fPureTree [tyPureTree] v [iterBody]) pSumR pInrProd
    let pCand1 := mkCong tyPureTree prStep (KTm.map fPureTree [tyPureTree] v [iterBody]) pMapV
    let pBetaR := KProof.ax (KAxiom.d3BetaR Ty.one (ml.pair mr) ktmLeaf (ktmNode (KTm.fst (KTm.var 0)) ktmLeaf))
    let pFst := mkCong tyPureTree (ktmNode (KTm.var 0) ktmLeaf) (ml.pair mr).fst (KProof.ax (KAxiom.d2Fst ml mr))
    let pVar := mkCong tyPureTree (ktmNode (KTm.var 0) ktmLeaf) ml (KProof.ax (KAxiom.d5Var [tyPureTree] [iterBody] 0 l))
    mkEqTrans tyPureTree (iterStepCand fPureTree tyPureTree v prStep b) pCand1
      (mkEqTrans tyPureTree (KTm.case (KTm.inr Ty.one (tyPureTree.prod tyPureTree) (ml.pair mr)) ktmLeaf (ktmNode (KTm.fst (KTm.var 0)) ktmLeaf)) pBetaR
        (mkEqTrans tyPureTree (ktmNode (ml.pair mr).fst ktmLeaf) pFst pVar))
}

private def mkPrResNormLeNode (recL l r : KTm) (pRecNormLe : KProof) : KProof :=
  let pLeafNormLe := KProof.lemma 10 [r]
  let pAddLe := KProof.impE (KProof.lemma 8 [recL.norm, l.norm, ktmLeaf.norm, r.norm]) (KProof.andI pRecNormLe pLeafNormLe)
  let pS1 := KProof.impE (KProof.lemma 3 [recL.norm.add ktmLeaf.norm, l.norm.add r.norm]) pAddLe
  let pS2 := KProof.impE (KProof.lemma 3 [ktmSucc (recL.norm.add ktmLeaf.norm), ktmSucc (l.norm.add r.norm)]) pS1
  let pS3 := KProof.impE (KProof.lemma 3 [ktmSucc (ktmSucc (recL.norm.add ktmLeaf.norm)), ktmSucc (ktmSucc (l.norm.add r.norm))]) pS2
  mkSubEqR tyN1 tyN1 (ktmNode recL ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) (ktmNode l r).norm
    (mkEqSym tyN1 (ktmNode l r).norm (KProof.lemma 12 [l, r]))
    (mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc (ktmSucc (recL.norm.add ktmLeaf.norm)))) (ktmNode recL ktmLeaf).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm))))
      (mkEqSym tyN1 (ktmNode recL ktmLeaf).norm (KProof.lemma 12 [recL, ktmLeaf]))
      pS3)

private def e_pr_norm_le_bound : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := (KFm.sub tyN1 tyN1 (KTm.var 1).norm (KTm.var 0).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyPureTree (KTm.var 1) prStep (KTm.var 0)).norm (KTm.var 1).norm),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyPureTree (KTm.var 0) prStep (KTm.var 1)).norm (KTm.var 0).norm)
    let pBase :=
      let pIterEq := KProof.impE (KProof.lemma 16 [KTm.var 0]) (KProof.hyp 0)
      let pIterNorm := mkCong tyN1 (KTm.norm (KTm.var 0)) (KTm.iter fPureTree tyPureTree ktmLeaf prStep (KTm.var 0)) pIterEq
      KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm)
        (mkSubEqL tyN1 tyN1 ktmLeaf.norm (KTm.iter fPureTree tyPureTree ktmLeaf prStep (KTm.var 0)).norm ktmLeaf.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyPureTree ktmLeaf prStep (KTm.var 0)).norm pIterNorm)
          (subRefl tyN1 ktmLeaf.norm))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b := KTm.var 2
      let nd := ktmNode l r
      let recL := KTm.iter fPureTree tyPureTree l prStep b
      let pLleNd := KProof.lemma 11 [l, r]
      let pLleB := mkSubTrans l.norm nd.norm b.norm pLleNd (KProof.hyp 0)
      let pRecNormLe := KProof.impE (KProof.hyp 2) pLleB
      let pNormResLe := mkPrResNormLeNode recL l r pRecNormLe
      let cand := iterStepCand fPureTree tyPureTree (vNode l r) prStep b
      let pCandEq := KProof.lemma 17 [l, r, b]
      let pCandNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
      let pCandNormLeNd := mkSubEqL tyN1 tyN1 (ktmNode recL ktmLeaf).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
      let pCandNormLeB := mkSubTrans cand.norm nd.norm b.norm pCandNormLeNd (KProof.hyp 0)
      let pIterEqCand := KProof.impE (KProof.ax (KAxiom.i1 fPureTree tyPureTree (vNode l r) prStep b)) pCandNormLeB
      let pIterNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) (KTm.iter fPureTree tyPureTree nd prStep b) pIterEqCand
      KProof.impI (KFm.sub tyN1 tyN1 nd.norm b.norm)
        (mkSubEqL tyN1 tyN1 cand.norm (KTm.iter fPureTree tyPureTree nd prStep b).norm nd.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyPureTree nd prStep b).norm pIterNormEq) pCandNormLeNd)
    (mkPureTreeInd (KTm.var 1) phi pBase pSucc).getD KProof.topI
}

private def e_pr_bound_inv : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := ((KFm.sub tyN1 tyN1 (KTm.var 2).norm (KTm.var 0).norm).and (KFm.sub tyN1 tyN1 (KTm.var 2).norm (KTm.var 1).norm)).imp
    (KFm.eq tyPureTree (KTm.iter fPureTree tyPureTree (KTm.var 2) prStep (KTm.var 0)) (KTm.iter fPureTree tyPureTree (KTm.var 2) prStep (KTm.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := ((KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1).norm).and (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2).norm)).imp
      (KFm.eq tyPureTree (KTm.iter fPureTree tyPureTree (KTm.var 0) prStep (KTm.var 1)) (KTm.iter fPureTree tyPureTree (KTm.var 0) prStep (KTm.var 2)))
    let pBase :=
      let p1 := KProof.impE (KProof.lemma 16 [KTm.var 0]) (KProof.andE1 (KProof.hyp 0))
      let p2 := KProof.impE (KProof.lemma 16 [KTm.var 1]) (KProof.andE2 (KProof.hyp 0))
      KProof.impI ((KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm).and (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 1).norm))
        (mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep (KTm.var 0)) p1 (mkEqSym tyPureTree (KTm.iter fPureTree tyPureTree ktmLeaf prStep (KTm.var 1)) p2))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b1 := KTm.var 2
      let b2 := KTm.var 3
      let nd := ktmNode l r
      let pLleNd := KProof.lemma 11 [l, r]
      let pLleB1 := mkSubTrans l.norm nd.norm b1.norm pLleNd (KProof.andE1 (KProof.hyp 0))
      let pLleB2 := mkSubTrans l.norm nd.norm b2.norm pLleNd (KProof.andE2 (KProof.hyp 0))
      let pRecEq := KProof.impE (KProof.hyp 2) (KProof.andI pLleB1 pLleB2)
      let pRec1Le := KProof.impE (KProof.lemma 18 [b1, l]) pLleB1
      let pRec2Le := KProof.impE (KProof.lemma 18 [b2, l]) pLleB2
      let mkFire (b : KTm) (pRecLe : KProof) (pNdLeB : KProof) : KProof :=
        let recL := KTm.iter fPureTree tyPureTree l prStep b
        let pNormResLe := mkPrResNormLeNode recL l r pRecLe
        let cand := iterStepCand fPureTree tyPureTree (vNode l r) prStep b
        let pCandEq := KProof.lemma 17 [l, r, b]
        let pCandNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
        let pCandLeB := mkSubTrans cand.norm nd.norm b.norm
          (mkSubEqL tyN1 tyN1 (ktmNode recL ktmLeaf).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe) pNdLeB
        mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree nd prStep b) (KProof.impE (KProof.ax (KAxiom.i1 fPureTree tyPureTree (vNode l r) prStep b)) pCandLeB) pCandEq
      let pEq1 := mkFire b1 pRec1Le (KProof.andE1 (KProof.hyp 0))
      let pEq2 := mkFire b2 pRec2Le (KProof.andE2 (KProof.hyp 0))
      let pCon := mkCong tyPureTree (ktmNode (KTm.var 0) ktmLeaf) (KTm.iter fPureTree tyPureTree l prStep b1) pRecEq
      KProof.impI ((KFm.sub tyN1 tyN1 nd.norm b1.norm).and (KFm.sub tyN1 tyN1 nd.norm b2.norm))
        (mkEqTrans tyPureTree (KTm.iter fPureTree tyPureTree nd prStep b1) pEq1
          (mkEqTrans tyPureTree (ktmNode (KTm.iter fPureTree tyPureTree l prStep b1) ktmLeaf) pCon
            (mkEqSym tyPureTree (KTm.iter fPureTree tyPureTree nd prStep b2) pEq2)))
    (mkPureTreeInd (KTm.var 2) phi pBase pSucc).getD KProof.topI
}

private def e_prune_right_node : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.eq tyPureTree (prune_right (ktmNode (KTm.var 0) (KTm.var 1))) (ktmNode (prune_right (KTm.var 0)) ktmLeaf),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let nd := ktmNode l r
    let recLB := KTm.iter fPureTree tyPureTree l prStep nd
    let pLleNd := KProof.lemma 11 [l, r]
    let pRecEq := KProof.impE (KProof.lemma 19 [nd, l, l]) (KProof.andI pLleNd (subRefl tyN1 l.norm))
    let pPrLe := KProof.impE (KProof.lemma 18 [l, l]) (subRefl tyN1 l.norm)
    let pNormResLe := mkPrResNormLeNode (prune_right l) l r pPrLe
    let cand := iterStepCand fPureTree tyPureTree (vNode l r) prStep nd
    let pCandEq1 := KProof.lemma 17 [l, r, nd]
    let pCandEq2 := mkCong tyPureTree (ktmNode (KTm.var 0) ktmLeaf) recLB pRecEq
    let pCandEq := mkEqTrans tyPureTree cand pCandEq1 pCandEq2
    let pCandNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
    let pCandLe := mkSubEqL tyN1 tyN1 (ktmNode (prune_right l) ktmLeaf).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
    mkEqTrans tyPureTree (prune_right nd) (KProof.impE (KProof.ax (KAxiom.i1 fPureTree tyPureTree (vNode l r) prStep nd)) pCandLe) pCandEq
}

private def ldLeafAtBProof (b : KTm) (pLeB : KProof) : KProof :=
  let iterBody := KTm.iter fPureTree tyN1 (KTm.var 0) (ktmRen (upRen Nat.succ) ldStep) (ktmShift b)
  let pMapOne := KProof.ax (KAxiom.d5One [tyPureTree] [iterBody])
  let pMapSum := KProof.ax (KAxiom.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] KTm.unit)
  let pInlMap := mkCong (Ty.one.sum (tyN1.prod tyN1)) (KTm.inl Ty.one (tyN1.prod tyN1) (KTm.var 0))
    (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody]) pMapOne
  let pMapLeaf := mkEqTrans (Ty.one.sum (tyN1.prod tyN1)) (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapSum pInlMap
  let cand := iterStepCand fPureTree tyN1 vLeaf ldStep b
  let pCandCase := mkCong tyN1 ldStep (KTm.map fPureTree [tyPureTree] vLeaf [iterBody]) pMapLeaf
  let pBeta := KProof.ax (KAxiom.d3BetaL (tyN1.prod tyN1) KTm.unit ktmZeroN1 (ktmSucc (KTm.fst (KTm.var 0))))
  let pCandEq := mkEqTrans tyN1 cand pCandCase pBeta
  let pCandNorm := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
  let pCandEqL := mkEqTrans tyN1 cand.norm pCandNorm (KProof.lemma 14 [])
  let pCandLe := mkSubEqL tyN1 tyN1 ktmLeaf.norm cand.norm b.norm (mkEqSym tyN1 cand.norm pCandEqL) pLeB
  let pI1 := KProof.ax (KAxiom.i1 fPureTree tyN1 vLeaf ldStep b)
  mkEqTrans tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep b) (KProof.impE pI1 pCandLe) pCandEq

private def e_left_depth_leaf : KThmEntry := {
  ctx := [],
  goal := KFm.eq tyN1 (left_depth ktmLeaf) ktmZeroN1,
  budget := some Footprint.muIPV,
  proof := ldLeafAtBProof ktmLeaf (subRefl tyN1 ktmLeaf.norm)
}

private def e_ld_leaf_at_B : KThmEntry := {
  ctx := [tyPureTree],
  goal := (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm).imp (KFm.eq tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 0)) ktmZeroN1),
  budget := some Footprint.muIPV,
  proof := KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm) (ldLeafAtBProof (KTm.var 0) (KProof.hyp 0))
}

private def e_ld_cand_eq : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := KFm.eq tyN1 (iterStepCand fPureTree tyN1 (vNode (KTm.var 0) (KTm.var 1)) ldStep (KTm.var 2)) (ktmSucc (KTm.iter fPureTree tyN1 (KTm.var 0) ldStep (KTm.var 2))),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let b := KTm.var 2
    let v := vNode l r
    let iterBody := KTm.iter fPureTree tyN1 (KTm.var 0) (ktmRen (upRen Nat.succ) ldStep) (ktmShift b)
    let pSumR := KProof.ax (KAxiom.d5SumR Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] (l.pair r))
    let pProd := KProof.ax (KAxiom.d5Prod (Ty.var 0) (Ty.var 0) [tyPureTree] [iterBody] l r)
    let pInrProd := mkCong (Ty.one.sum (tyN1.prod tyN1)) (KTm.inr Ty.one (tyN1.prod tyN1) (KTm.var 0))
      (KTm.map ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] (l.pair r) [iterBody]) pProd
    let ml := KTm.map (Ty.var 0) [tyPureTree] l [iterBody]
    let mr := KTm.map (Ty.var 0) [tyPureTree] r [iterBody]
    let pMapV := mkEqTrans (Ty.one.sum (tyN1.prod tyN1)) (KTm.map fPureTree [tyPureTree] v [iterBody]) pSumR pInrProd
    let pCand1 := mkCong tyN1 ldStep (KTm.map fPureTree [tyPureTree] v [iterBody]) pMapV
    let pBetaR := KProof.ax (KAxiom.d3BetaR Ty.one (ml.pair mr) ktmZeroN1 (ktmSucc (KTm.fst (KTm.var 0))))
    let pFst := mkCong tyN1 (ktmSucc (KTm.var 0)) (ml.pair mr).fst (KProof.ax (KAxiom.d2Fst ml mr))
    let pVar := mkCong tyN1 (ktmSucc (KTm.var 0)) ml (KProof.ax (KAxiom.d5Var [tyPureTree] [iterBody] 0 l))
    mkEqTrans tyN1 (iterStepCand fPureTree tyN1 v ldStep b) pCand1
      (mkEqTrans tyN1 (KTm.case (KTm.inr Ty.one (tyN1.prod tyN1) (ml.pair mr)) ktmZeroN1 (ktmSucc (KTm.fst (KTm.var 0)))) pBetaR
        (mkEqTrans tyN1 (ktmSucc (ml.pair mr).fst) pFst pVar))
}

private def mkLdResNormLeNode (resL l r : KTm) (pResLeL : KProof) : KProof :=
  let pRGe0 := KProof.lemma 0 [r.norm]
  let pAddLe := KProof.impE (KProof.lemma 8 [resL.norm, l.norm, ktmZeroN1, r.norm]) (KProof.andI pResLeL pRGe0)
  let pLAdd0 := mkSubEqL tyN1 tyN1 (resL.norm.add ktmZeroN1) resL.norm (l.norm.add r.norm) (KProof.lemma 4 [resL.norm]) pAddLe
  let pS1 := KProof.impE (KProof.lemma 3 [resL.norm, l.norm.add r.norm]) pLAdd0
  let pS2 := KProof.impE (KProof.lemma 3 [ktmSucc resL.norm, ktmSucc (l.norm.add r.norm)]) pS1
  let pS3 := mkSubTrans (ktmSucc (ktmSucc resL.norm)) (ktmSucc (ktmSucc (l.norm.add r.norm)))
    (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) pS2 (KProof.lemma 1 [ktmSucc (ktmSucc (l.norm.add r.norm))])
  mkSubEqR tyN1 tyN1 (ktmSucc resL).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) (ktmNode l r).norm
    (mkEqSym tyN1 (ktmNode l r).norm (KProof.lemma 12 [l, r]))
    (mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc resL.norm)) (ktmSucc resL).norm (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm))))
      (mkEqSym tyN1 (ktmSucc resL).norm (KProof.lemma 13 [resL]))
      pS3)

private def e_ld_norm_le_bound : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := (KFm.sub tyN1 tyN1 (KTm.var 1).norm (KTm.var 0).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyN1 (KTm.var 1) ldStep (KTm.var 0)).norm (KTm.var 1).norm),
  budget := some Footprint.muIPV,
  proof :=
    let phi := (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1).norm).imp (KFm.sub tyN1 tyN1 (KTm.iter fPureTree tyN1 (KTm.var 0) ldStep (KTm.var 1)).norm (KTm.var 0).norm)
    let pBase :=
      let pIterEqZ := KProof.impE (KProof.lemma 22 [KTm.var 0]) (KProof.hyp 0)
      let pIterNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 0)) pIterEqZ
      let pIterEqL := mkEqTrans tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 0)).norm pIterNormEq (KProof.lemma 14 [])
      KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm)
        (mkSubEqL tyN1 tyN1 ktmLeaf.norm (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 0)).norm ktmLeaf.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 0)).norm pIterEqL)
          (subRefl tyN1 ktmLeaf.norm))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b := KTm.var 2
      let nd := ktmNode l r
      let recL := KTm.iter fPureTree tyN1 l ldStep b
      let pLleNd := KProof.lemma 11 [l, r]
      let pLleB := mkSubTrans l.norm nd.norm b.norm pLleNd (KProof.hyp 0)
      let pRecNormLe := KProof.impE (KProof.hyp 2) pLleB
      let pNormResLe := mkLdResNormLeNode recL l r pRecNormLe
      let cand := iterStepCand fPureTree tyN1 (vNode l r) ldStep b
      let pCandEq := KProof.lemma 23 [l, r, b]
      let pCandNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
      let pCandNormLeNd := mkSubEqL tyN1 tyN1 (ktmSucc recL).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
      let pCandNormLeB := mkSubTrans cand.norm nd.norm b.norm pCandNormLeNd (KProof.hyp 0)
      let pIterEqCand := KProof.impE (KProof.ax (KAxiom.i1 fPureTree tyN1 (vNode l r) ldStep b)) pCandNormLeB
      let pIterNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) (KTm.iter fPureTree tyN1 nd ldStep b) pIterEqCand
      KProof.impI (KFm.sub tyN1 tyN1 nd.norm b.norm)
        (mkSubEqL tyN1 tyN1 cand.norm (KTm.iter fPureTree tyN1 nd ldStep b).norm nd.norm
          (mkEqSym tyN1 (KTm.iter fPureTree tyN1 nd ldStep b).norm pIterNormEq) pCandNormLeNd)
    (mkPureTreeInd (KTm.var 1) phi pBase pSucc).getD KProof.topI
}

private def e_ld_bound_inv : KThmEntry := {
  ctx := [tyPureTree, tyPureTree, tyPureTree],
  goal := ((KFm.sub tyN1 tyN1 (KTm.var 2).norm (KTm.var 0).norm).and (KFm.sub tyN1 tyN1 (KTm.var 2).norm (KTm.var 1).norm)).imp
    (KFm.eq tyN1 (KTm.iter fPureTree tyN1 (KTm.var 2) ldStep (KTm.var 0)) (KTm.iter fPureTree tyN1 (KTm.var 2) ldStep (KTm.var 1))),
  budget := some Footprint.muIPV,
  proof :=
    let phi := ((KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1).norm).and (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2).norm)).imp
      (KFm.eq tyN1 (KTm.iter fPureTree tyN1 (KTm.var 0) ldStep (KTm.var 1)) (KTm.iter fPureTree tyN1 (KTm.var 0) ldStep (KTm.var 2)))
    let pBase :=
      let p1 := KProof.impE (KProof.lemma 22 [KTm.var 0]) (KProof.andE1 (KProof.hyp 0))
      let p2 := KProof.impE (KProof.lemma 22 [KTm.var 1]) (KProof.andE2 (KProof.hyp 0))
      KProof.impI ((KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 0).norm).and (KFm.sub tyN1 tyN1 ktmLeaf.norm (KTm.var 1).norm))
        (mkEqTrans tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 0)) p1 (mkEqSym tyN1 (KTm.iter fPureTree tyN1 ktmLeaf ldStep (KTm.var 1)) p2))
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let b1 := KTm.var 2
      let b2 := KTm.var 3
      let nd := ktmNode l r
      let pLleNd := KProof.lemma 11 [l, r]
      let pLleB1 := mkSubTrans l.norm nd.norm b1.norm pLleNd (KProof.andE1 (KProof.hyp 0))
      let pLleB2 := mkSubTrans l.norm nd.norm b2.norm pLleNd (KProof.andE2 (KProof.hyp 0))
      let pRecEq := KProof.impE (KProof.hyp 2) (KProof.andI pLleB1 pLleB2)
      let pRec1Le := KProof.impE (KProof.lemma 24 [b1, l]) pLleB1
      let pRec2Le := KProof.impE (KProof.lemma 24 [b2, l]) pLleB2
      let mkFire (b : KTm) (pRecLe : KProof) (pNdLeB : KProof) : KProof :=
        let recL := KTm.iter fPureTree tyN1 l ldStep b
        let pNormResLe := mkLdResNormLeNode recL l r pRecLe
        let cand := iterStepCand fPureTree tyN1 (vNode l r) ldStep b
        let pCandEq := KProof.lemma 23 [l, r, b]
        let pCandNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
        let pCandLeB := mkSubTrans cand.norm nd.norm b.norm
          (mkSubEqL tyN1 tyN1 (ktmSucc recL).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe) pNdLeB
        mkEqTrans tyN1 (KTm.iter fPureTree tyN1 nd ldStep b) (KProof.impE (KProof.ax (KAxiom.i1 fPureTree tyN1 (vNode l r) ldStep b)) pCandLeB) pCandEq
      let pEq1 := mkFire b1 pRec1Le (KProof.andE1 (KProof.hyp 0))
      let pEq2 := mkFire b2 pRec2Le (KProof.andE2 (KProof.hyp 0))
      let pCon := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.iter fPureTree tyN1 l ldStep b1) pRecEq
      KProof.impI ((KFm.sub tyN1 tyN1 nd.norm b1.norm).and (KFm.sub tyN1 tyN1 nd.norm b2.norm))
        (mkEqTrans tyN1 (KTm.iter fPureTree tyN1 nd ldStep b1) pEq1
          (mkEqTrans tyN1 (ktmSucc (KTm.iter fPureTree tyN1 l ldStep b1)) pCon
            (mkEqSym tyN1 (KTm.iter fPureTree tyN1 nd ldStep b2) pEq2)))
    (mkPureTreeInd (KTm.var 2) phi pBase pSucc).getD KProof.topI
}

private def e_left_depth_node : KThmEntry := {
  ctx := [tyPureTree, tyPureTree],
  goal := KFm.eq tyN1 (left_depth (ktmNode (KTm.var 0) (KTm.var 1))) (ktmSucc (left_depth (KTm.var 0))),
  budget := some Footprint.muIPV,
  proof :=
    let l := KTm.var 0
    let r := KTm.var 1
    let nd := ktmNode l r
    let recLB := KTm.iter fPureTree tyN1 l ldStep nd
    let pLleNd := KProof.lemma 11 [l, r]
    let pRecEq := KProof.impE (KProof.lemma 25 [nd, l, l]) (KProof.andI pLleNd (subRefl tyN1 l.norm))
    let pLdLe := KProof.impE (KProof.lemma 24 [l, l]) (subRefl tyN1 l.norm)
    let pNormResLe := mkLdResNormLeNode (left_depth l) l r pLdLe
    let cand := iterStepCand fPureTree tyN1 (vNode l r) ldStep nd
    let pCandEq1 := KProof.lemma 23 [l, r, nd]
    let pCandEq2 := mkCong tyN1 (ktmSucc (KTm.var 0)) recLB pRecEq
    let pCandEq := mkEqTrans tyN1 cand pCandEq1 pCandEq2
    let pCandNormEq := mkCong tyN1 (KTm.norm (KTm.var 0)) cand pCandEq
    let pCandLe := mkSubEqL tyN1 tyN1 (ktmSucc (left_depth l)).norm cand.norm nd.norm (mkEqSym tyN1 cand.norm pCandNormEq) pNormResLe
    mkEqTrans tyN1 (left_depth nd) (KProof.impE (KProof.ax (KAxiom.i1 fPureTree tyN1 (vNode l r) ldStep nd)) pCandLe) pCandEq
}

private def e_prune_right_idem : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.eq tyPureTree (prune_right (prune_right (KTm.var 0))) (prune_right (KTm.var 0)),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyPureTree (prune_right (prune_right (KTm.var 0))) (prune_right (KTm.var 0))
    let pBase := mkCong tyPureTree (prune_right (KTm.var 0)) (prune_right ktmLeaf) (KProof.lemma 15 [])
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let nd := ktmNode l r
      let pNode := KProof.lemma 20 [l, r]
      let p1 := mkCong tyPureTree (prune_right (KTm.var 0)) (prune_right nd) pNode
      let p2 := KProof.lemma 20 [prune_right l, ktmLeaf]
      let p3 := mkCong tyPureTree (ktmNode (KTm.var 0) ktmLeaf) (prune_right (prune_right l)) (KProof.hyp 1)
      let p4 := mkEqSym tyPureTree (prune_right nd) pNode
      mkEqTrans tyPureTree (prune_right (prune_right nd)) p1
        (mkEqTrans tyPureTree (prune_right (ktmNode (prune_right l) ktmLeaf)) p2
          (mkEqTrans tyPureTree (ktmNode (prune_right (prune_right l)) ktmLeaf) p3 p4))
    (mkPureTreeInd (KTm.var 0) phi pBase pSucc).getD KProof.topI
}

private def e_left_depth_prune : KThmEntry := {
  ctx := [tyPureTree],
  goal := KFm.eq tyN1 (left_depth (prune_right (KTm.var 0))) (left_depth (KTm.var 0)),
  budget := some Footprint.muIPV,
  proof :=
    let phi := KFm.eq tyN1 (left_depth (prune_right (KTm.var 0))) (left_depth (KTm.var 0))
    let pBase := mkCong tyN1 (left_depth (KTm.var 0)) (prune_right ktmLeaf) (KProof.lemma 15 [])
    let pSucc :=
      let r := KTm.var 0
      let l := KTm.var 1
      let nd := ktmNode l r
      let pNode := KProof.lemma 20 [l, r]
      let p1 := mkCong tyN1 (left_depth (KTm.var 0)) (prune_right nd) pNode
      let p2 := KProof.lemma 26 [prune_right l, ktmLeaf]
      let p3 := mkCong tyN1 (ktmSucc (KTm.var 0)) (left_depth (prune_right l)) (KProof.hyp 1)
      let p4 := mkEqSym tyN1 (left_depth nd) (KProof.lemma 26 [l, r])
      mkEqTrans tyN1 (left_depth (prune_right nd)) p1
        (mkEqTrans tyN1 (left_depth (ktmNode (prune_right l) ktmLeaf)) p2
          (mkEqTrans tyN1 (ktmSucc (left_depth (prune_right l))) p3 p4))
    (mkPureTreeInd (KTm.var 0) phi pBase pSucc).getD KProof.topI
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

private example : checkModule (allEntries.take 1) = true := rfl
private example : checkModule (allEntries.take 2) = true := rfl
private example : checkModule (allEntries.take 3) = true := rfl
private example : checkModule (allEntries.take 4) = true := rfl
private example : checkModule (allEntries.take 5) = true := rfl
private example : checkModule (allEntries.take 6) = true := rfl
private example : checkModule (allEntries.take 7) = true := rfl
private example : checkModule (allEntries.take 8) = true := rfl
private example : checkModule (allEntries.take 9) = true := rfl
private example : checkModule (allEntries.take 12) = true := rfl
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
