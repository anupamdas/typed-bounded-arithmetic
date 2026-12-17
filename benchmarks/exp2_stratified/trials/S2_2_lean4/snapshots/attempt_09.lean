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

private def prLeafProof : KProof :=
  let vLeaf := KTm.inl Ty.one (tyPureTree.prod tyPureTree) KTm.unit
  let iterBody := KTm.iter fPureTree tyPureTree (.var 0) (ktmRen (upRen Nat.succ) prStep) (ktmShift ktmLeaf)
  let pMapOne : KProof := .ax (.d5One [tyPureTree] [iterBody])
  let pMapSum : KProof := .ax (.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] KTm.unit)
  let pInlMap : KProof :=
    mkCong (Ty.one.sum (tyPureTree.prod tyPureTree))
      (KTm.inl Ty.one (tyPureTree.prod tyPureTree) (.var 0))
      (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody])
      pMapOne
  let pMapLeaf : KProof :=
    mkEqTrans (Ty.one.sum (tyPureTree.prod tyPureTree))
      (KTm.map fPureTree [tyPureTree] vLeaf [iterBody])
      pMapSum pInlMap
  let cand := iterStepCand fPureTree tyPureTree vLeaf prStep ktmLeaf
  let pCandCase : KProof :=
    mkCong tyPureTree
      (KTm.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
      (KTm.map fPureTree [tyPureTree] vLeaf [iterBody])
      pMapLeaf
  let pBeta : KProof := .ax (.d3BetaL (tyPureTree.prod tyPureTree) KTm.unit ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
  let pCandEq : KProof := mkEqTrans tyPureTree cand pCandCase pBeta
  let pCandNorm : KProof := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pRefl : KProof := (mkSubReflOfTy tyN1 ktmLeaf.norm).getD .topI
  let pCandLe : KProof :=
    .eqE (KFm.sub tyN1 tyN1 (.var 0) ktmLeaf.norm)
      (mkEqSym tyN1 cand.norm pCandNorm)
      pRefl
  let pI1 : KProof := .ax (.i1 fPureTree tyPureTree vLeaf prStep ktmLeaf)
  mkEqTrans tyPureTree (prune_right ktmLeaf) (.impE pI1 pCandLe) pCandEq

private def prLeafEntry : KThmEntry := {
  ctx := [],
  goal := .eq tyPureTree (prune_right ktmLeaf) ktmLeaf,
  budget := some Footprint.muIPV,
  proof := prLeafProof
}

theorem prune_right_leaf : NDPrv Footprint.muIPV [] [] (.eq tyPureTree (prune_right ktmLeaf) ktmLeaf) :=
  checkSingle_sound prLeafEntry Footprint.muIPV rfl rfl

private def ldLeafProof : KProof :=
  let vLeaf := KTm.inl Ty.one (tyPureTree.prod tyPureTree) KTm.unit
  let iterBody := KTm.iter fPureTree tyN1 (.var 0) (ktmRen (upRen Nat.succ) ldStep) (ktmShift ktmLeaf)
  let pMapOne : KProof := .ax (.d5One [tyPureTree] [iterBody])
  let pMapSum : KProof := .ax (.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBody] KTm.unit)
  let pInlMap : KProof :=
    mkCong (Ty.one.sum (tyN1.prod tyN1))
      (KTm.inl Ty.one (tyN1.prod tyN1) (.var 0))
      (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody])
      pMapOne
  let pMapLeaf : KProof :=
    mkEqTrans (Ty.one.sum (tyN1.prod tyN1))
      (KTm.map fPureTree [tyPureTree] vLeaf [iterBody])
      pMapSum pInlMap
  let cand := iterStepCand fPureTree tyN1 vLeaf ldStep ktmLeaf
  let pCandCase : KProof :=
    mkCong tyN1
      (KTm.case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0))))
      (KTm.map fPureTree [tyPureTree] vLeaf [iterBody])
      pMapLeaf
  let pBeta : KProof := .ax (.d3BetaL (tyN1.prod tyN1) KTm.unit ktmZeroN1 (ktmSucc (.fst (.var 0))))
  let pCandEq : KProof := mkEqTrans tyN1 cand pCandCase pBeta
  let pCandNorm : KProof := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pZIn : KProof := .ax (.n2In fN1 (KTm.inl Ty.one tyN1 KTm.unit))
  let pZInl : KProof := .ax (.n2Inl tyN1 KTm.unit)
  let pZSucc : KProof := mkCong tyN1 (ktmSucc (.var 0)) (KTm.inl Ty.one tyN1 KTm.unit).norm pZInl
  let pZNorm : KProof := mkEqTrans tyN1 ktmZeroN1.norm pZIn pZSucc
  let pLIn : KProof := .ax (.n2In fPureTree vLeaf)
  let pLInl : KProof := .ax (.n2Inl (tyPureTree.prod tyPureTree) KTm.unit)
  let pLSucc : KProof := mkCong tyN1 (ktmSucc (.var 0)) vLeaf.norm pLInl
  let pLNorm : KProof := mkEqTrans tyN1 ktmLeaf.norm pLIn pLSucc
  let pZEqL : KProof := mkEqTrans tyN1 ktmZeroN1.norm pZNorm (mkEqSym tyN1 ktmLeaf.norm pLNorm)
  let pCandEqL : KProof := mkEqTrans tyN1 cand.norm pCandNorm pZEqL
  let pRefl : KProof := (mkSubReflOfTy tyN1 ktmLeaf.norm).getD .topI
  let pCandLe : KProof :=
    .eqE (KFm.sub tyN1 tyN1 (.var 0) ktmLeaf.norm)
      (mkEqSym tyN1 cand.norm pCandEqL)
      pRefl
  let pI1 : KProof := .ax (.i1 fPureTree tyN1 vLeaf ldStep ktmLeaf)
  mkEqTrans tyN1 (left_depth ktmLeaf) (.impE pI1 pCandLe) pCandEq

private def ldLeafEntry : KThmEntry := {
  ctx := [],
  goal := .eq tyN1 (left_depth ktmLeaf) ktmZeroN1,
  budget := some Footprint.muIPV,
  proof := ldLeafProof
}

theorem left_depth_leaf : NDPrv Footprint.muIPV [] [] (.eq tyN1 (left_depth ktmLeaf) ktmZeroN1) :=
  checkSingle_sound ldLeafEntry Footprint.muIPV rfl rfl

private def _dbg_ge (s t : Ty) (phi : KFm) (h : kfmGuardEq s t phi = .bot) : Unit := by
  delta kfmGuardEq at h; exact h
