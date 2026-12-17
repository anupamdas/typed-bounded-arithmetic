import MuPVLean
open MuPVLean

def prune_right (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    (.norm t)

def left_depth (t : KTm) : KTm :=
  .iter fPureTree tyN1 t
    (.case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0))))
    (.norm t)

private def _ev (e : KThmEntry) (b : Footprint) (h : EntryValid e b) : Unit := by
  unfold EntryValid at h
  exact h

private def _fpt : fPureTree = .zero := rfl
private def _fn1 : fN1 = .zero := rfl
private def _klf : ktmLeaf = .unit := rfl
private def _knd : ktmNode (.var 0) (.var 1) = .unit := rfl
private def _kzn : ktmZeroN1 = .unit := rfl
private def _ksc : ktmSucc (.var 0) = .unit := rfl

private def _d5v : Unit := KAxiom.d5Var
private def _d5o : Unit := KAxiom.d5One
private def _d5p : Unit := KAxiom.d5Prod
private def _d5sl : Unit := KAxiom.d5SumL
private def _d5sr : Unit := KAxiom.d5SumR
private def _d5m : Unit := KAxiom.d5Mu
private def _s1 : Unit := KAxiom.s1
private def _s2 : Unit := KAxiom.s2
private def _n1az : Unit := KAxiom.n1AddZero
private def _n1as : Unit := KAxiom.n1AddSucc

private example : checkKAxiom [] (.i1 fPureTree tyPureTree ktmLeaf (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)) (.norm ktmLeaf)) = none := rfl
private example : checkKAxiom [tyPureTree] (.i1 fPureTree tyPureTree (.var 0) (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)) (.var 0)) = none := rfl
private example : checkKAxiom [tyPureTree, tyPureTree] (.i1 fPureTree tyPureTree (ktmNode (.var 0) (.var 1)) (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf)) (.norm (ktmNode (.var 0) (.var 1)))) = none := rfl
private example : checkKAxiom [] (.n2Unit) = none := rfl
private example : checkKAxiom [tyPureTree, tyPureTree] (.n2Pair (.var 0) (.var 1)) = none := rfl
private example : checkKAxiom [] (.n2Inl (.prod tyPureTree tyPureTree) .unit) = none := rfl
private example : checkKAxiom [tyPureTree, tyPureTree] (.n2Inr .one (.pair (.var 0) (.var 1))) = none := rfl
private example : checkKAxiom [] (.n2In fPureTree (.inl .one (.prod tyPureTree tyPureTree) .unit)) = none := rfl
private example : checkKAxiom [tyPureTree, tyPureTree] (.s3L tyPureTree (.var 0) (.var 1)) = none := rfl
private example : checkKAxiom [tyPureTree, tyPureTree] (.s4 fPureTree (.inl .one (.prod tyPureTree tyPureTree) .unit) ktmLeaf) = none := rfl
private example : checkKAxiom [tyN1, tyN1] (.s5NormMono (.var 0) (.var 1)) = none := rfl
