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

private def _dbg_n2p (G : Ctx) (a b : KTm) (h : checkKAxiom G (.n2Pair a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2il (G : Ctx) (t : Ty) (a : KTm) (h : checkKAxiom G (.n2Inl t a) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2ir (G : Ctx) (t : Ty) (b : KTm) (h : checkKAxiom G (.n2Inr t b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2in (G : Ctx) (f : Ty) (w : KTm) (h : checkKAxiom G (.n2In f w) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_sym (s : Ty) (tm : KTm) (p : KProof) (h : mkEqSym s tm p = .topI) : Unit := by
  delta mkEqSym at h; exact h

private def _dbg_tr (s : Ty) (tm : KTm) (p1 p2 : KProof) (h : mkEqTrans s tm p1 p2 = .topI) : Unit := by
  delta mkEqTrans at h; exact h

private def _dbg_sr (s : Ty) (tm : KTm) (h : mkSubReflOfTy s tm = none) : Unit := by
  delta mkSubReflOfTy at h; exact h

private def prStep : KTm := .case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)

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
      (KTm.inl Ty.one (tyPureTree.prod tyPureTree) (KTm.map Ty.one [tyPureTree] KTm.unit [iterBody]))
      pMapSum pInlMap
  let cand := iterStepCand fPureTree tyPureTree vLeaf prStep ktmLeaf
  let pCandCase : KProof :=
    mkCong tyPureTree
      (KTm.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
      (KTm.map fPureTree [tyPureTree] vLeaf [iterBody])
      pMapLeaf
  let pBeta : KProof := .ax (.d3BetaL (tyPureTree.prod tyPureTree) KTm.unit ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
  let pCandEq : KProof := mkEqTrans tyPureTree (KTm.case vLeaf ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)) pCandCase pBeta
  let pCandNorm : KProof := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pRefl : KProof := (mkSubReflOfTy tyN1 ktmLeaf.norm).getD .topI
  let pCandLe : KProof :=
    .eqE (KFm.sub tyN1 tyN1 (.var 0) ktmLeaf.norm)
      (mkEqSym tyN1 cand.norm pCandNorm)
      pRefl
  let pI1 : KProof := .ax (.i1 fPureTree tyPureTree vLeaf prStep ktmLeaf)
  mkEqTrans tyPureTree cand (.impE pI1 pCandLe) pCandEq

private def prLeafEntry : KThmEntry := {
  ctx := [],
  goal := .eq tyPureTree (prune_right ktmLeaf) ktmLeaf,
  budget := some Footprint.muIPV,
  proof := prLeafProof
}

theorem prune_right_leaf : NDPrv Footprint.muIPV [] [] (.eq tyPureTree (prune_right ktmLeaf) ktmLeaf) :=
  checkSingle_sound prLeafEntry Footprint.muIPV rfl rfl
