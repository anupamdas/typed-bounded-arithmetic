import MuPVLean
open MuPVLean

def prune_right (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    (.norm t)

def prune_right_alt (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    t

def left_depth (t : KTm) : KTm :=
  .iter fPureTree tyN1 t
    (.case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0))))
    (.norm t)

set_option match.maxCounterExamples 100 in
private def _mAx (a : KAxiom) : Nat :=
  match a with
  | .i1 _ _ _ _ _ => 0

set_option match.maxCounterExamples 100 in
private def _mPr (p : KProof) : Nat :=
  match p with
  | .topI => 0

private def _pNDAx : Unit := @NDPrv.ax
private def _pNDEqE : Unit := @NDPrv.eqE
private def _pMV (es : List KThmEntry) (h : ModuleValid es) : Unit := by
  unfold ModuleValid at h
  exact h

private example : checkModule [{
  ctx := [tyPureTree],
  goal := .eq tyPureTree (prune_right (.var 0)) (prune_right (.var 0)),
  budget := some Footprint.muIPV,
  proof := .eqI (prune_right (.var 0))
}] = true := rfl

private example : checkModule [{
  ctx := [tyPureTree],
  goal := .eq tyPureTree (prune_right_alt (.var 0)) (prune_right_alt (.var 0)),
  budget := some Footprint.muIPV,
  proof := .eqI (prune_right_alt (.var 0))
}] = true := rfl

private example : checkModule [{
  ctx := [tyPureTree],
  goal := .eq tyN1 (left_depth (.var 0)) (left_depth (.var 0)),
  budget := some Footprint.muIPV,
  proof := .eqI (left_depth (.var 0))
}] = true := rfl
