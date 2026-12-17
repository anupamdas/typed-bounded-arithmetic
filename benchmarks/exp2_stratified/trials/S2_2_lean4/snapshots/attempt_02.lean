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

private def _mAx (a : KAxiom) : Nat :=
  match a with
  | .i1 _ _ _ _ _ => 0

private def _mPr (p : KProof) : Nat :=
  match p with
  | .topI => 0

private def _mPrAx (p : KProof) : Nat :=
  match p with
  | .ax _ => 0

private def _a1 : Unit := KAxiom.d1One
private def _a2 : Unit := KAxiom.d2Fst
private def _a3 : Unit := KAxiom.d2Snd
private def _a4 : Unit := KAxiom.d3BetaL
private def _a5 : Unit := KAxiom.d3BetaR
private def _a6 : Unit := KAxiom.d4Beta
private def _a7 : Unit := KAxiom.s3L
private def _a8 : Unit := KAxiom.s3R
private def _a9 : Unit := KAxiom.s4
private def _a10 : Unit := KAxiom.s5Trans
private def _a11 : Unit := KAxiom.s5NormMono
private def _a12 : Unit := KAxiom.n2Unit
private def _a13 : Unit := KAxiom.n2Pair
private def _a14 : Unit := KAxiom.n2Inl
private def _a15 : Unit := KAxiom.n2Inr
private def _a16 : Unit := KAxiom.n2In
private def _a17 : Unit := KAxiom.subInd

private def _k1 : Unit := KProof.ax
private def _k2 : Unit := KProof.hyp
private def _k3 : Unit := KProof.eqI
private def _k4 : Unit := KProof.eqE
private def _k5 : Unit := KProof.impI
private def _k6 : Unit := KProof.impE
private def _k7 : Unit := KProof.forallI
private def _k8 : Unit := KProof.forallE
private def _k9 : Unit := KProof.weak
private def _k10 : Unit := KProof.weakHyp
private def _k11 : Unit := KProof.lemma

private def _t1 : Bool := checkKTm [tyPureTree] tyPureTree (prune_right (.var 0))
private def _t2 : Bool := checkKTm [tyPureTree] tyN1 (left_depth (.var 0))
private def _t3 : Unit := fPureTree
private def _t4 : Unit := ktmLeaf
private def _t5 : Unit := ktmNode
private def _t6 : Unit := ktmZeroN1
private def _t7 : Unit := ktmSucc
