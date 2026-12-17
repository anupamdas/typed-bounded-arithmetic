import MuPVLean
open MuPVLean

private def spineStep : KTm :=
  KTm.case (KTm.var 0) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0)))

private def spine_len_at (t b : KTm) : KTm :=
  KTm.iter fPureTree tyN1 t spineStep b

def spine_len (t : KTm) : KTm :=
  spine_len_at t t.norm

private def orFail (o : Option KProof) : KProof :=
  o.getD KProof.topI

private def rwSubL (c : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift c)) pEq pSub

private def rwSubR (a : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (ktmShift a) (KTm.var 0)) pEq pSub

private def n1SubTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  (KProof.ax (KAxiom.s5Trans a b c)).impE (p1.andI p2)

private def subRInNode (l r : KTm) : KProof :=
  let prodPt := tyPureTree.prod tyPureTree
  let rRefl := orFail (mkSubReflOfTy tyPureTree r)
  let rSubPair := (KProof.ax (KAxiom.s2 r l r)).andE2.impE
    (KProof.orI2 (KFm.bot.or (KFm.sub tyPureTree tyPureTree r l)) rRefl)
  let rSubInr := (KProof.ax (KAxiom.s3R Ty.one r (l.pair r))).andE2.impE (KProof.orI2 KFm.bot rSubPair)
  (KProof.ax (KAxiom.s4 fPureTree r (KTm.inr Ty.one prodPt (l.pair r)))).andE2.impE
    (KProof.orI2 (KFm.eq tyPureTree r (ktmNode l r)) rSubInr)

private def n1SuccNormEq (x : KTm) : KProof :=
  let e1 := KProof.ax (KAxiom.n2Inr Ty.one x)
  let e2 := KProof.ax (KAxiom.n2In fN1 (KTm.inr Ty.one tyN1 x))
  let e3 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inr Ty.one tyN1 x).norm e1
  mkEqTrans tyN1 (ktmSucc x).norm e2 e3

private def leafNormEqZeroNorm : KProof :=
  let prodPt := tyPureTree.prod tyPureTree
  let l1 := KProof.ax (KAxiom.n2In fPureTree (KTm.inl Ty.one prodPt KTm.unit))
  let l2 := KProof.ax (KAxiom.n2Inl prodPt KTm.unit)
  let l3 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inl Ty.one prodPt KTm.unit).norm l2
  let eqL := mkEqTrans tyN1 ktmLeaf.norm l1 l3
  let z1 := KProof.ax (KAxiom.n2In fN1 (KTm.inl Ty.one tyN1 KTm.unit))
  let z2 := KProof.ax (KAxiom.n2Inl tyN1 KTm.unit)
  let z3 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inl Ty.one tyN1 KTm.unit).norm z2
  let eqZ := mkEqTrans tyN1 ktmZeroN1.norm z1 z3
  mkEqTrans tyN1 ktmLeaf.norm eqL (mkEqSym tyN1 ktmZeroN1.norm eqZ)

private def leafNormEq3 : KProof :=
  let prodPt := tyPureTree.prod tyPureTree
  let l1 := KProof.ax (KAxiom.n2In fPureTree (KTm.inl Ty.one prodPt KTm.unit))
  let l2 := KProof.ax (KAxiom.n2Inl prodPt KTm.unit)
  let u := KProof.ax KAxiom.n2Unit
  let c2 := mkCong tyN1 (ktmSucc (KTm.var 0)) KTm.unit.norm u
  let eqInl := mkEqTrans tyN1 (KTm.inl Ty.one prodPt KTm.unit).norm l2 c2
  let c1 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inl Ty.one prodPt KTm.unit).norm eqInl
  mkEqTrans tyN1 ktmLeaf.norm l1 c1

private def nodeNormEq (l r : KTm) : KProof :=
  let prodPt := tyPureTree.prod tyPureTree
  let eIn := KProof.ax (KAxiom.n2In fPureTree (KTm.inr Ty.one prodPt (l.pair r)))
  let eInr := KProof.ax (KAxiom.n2Inr Ty.one (l.pair r))
  let ePair := KProof.ax (KAxiom.n2Pair l r)
  let c2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (l.pair r).norm ePair
  let eqInr := mkEqTrans tyN1 (KTm.inr Ty.one prodPt (l.pair r)).norm eInr c2
  let c1 := mkCong tyN1 (ktmSucc (KTm.var 0)) (KTm.inr Ty.one prodPt (l.pair r)).norm eqInr
  mkEqTrans tyN1 (ktmNode l r).norm eIn c1

private def candLeafEqZero (b : KTm) : KProof :=
  let prodPt := tyPureTree.prod tyPureTree
  let iterBr := KTm.iter fPureTree tyN1 (KTm.var 0) (ktmRen (upRen Nat.succ) spineStep) (ktmShift b)
  let v := KTm.inl Ty.one prodPt KTm.unit
  let cand := iterStepCand fPureTree tyN1 v spineStep b
  let mapped := KTm.map fPureTree [tyPureTree] v [iterBr]
  let dSum := KProof.ax (KAxiom.d5SumL Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBr] KTm.unit)
  let dOne := KProof.ax (KAxiom.d5One [tyPureTree] [iterBr])
  let sumTy := Ty.one.sum (tyN1.prod tyN1)
  let cInl := mkCong sumTy (KTm.inl Ty.one (tyN1.prod tyN1) (KTm.var 0)) (KTm.map Ty.one [tyPureTree] KTm.unit [iterBr]) dOne
  let eqMap := mkEqTrans sumTy mapped dSum cInl
  let eqCase := mkCong tyN1 (KTm.case (KTm.var 0) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0)))) mapped eqMap
  let beta := KProof.ax (KAxiom.d3BetaL (tyN1.prod tyN1) KTm.unit ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0))))
  mkEqTrans tyN1 cand eqCase beta

private def candNodeEqSucc (l r b : KTm) : KProof :=
  let prodPt := tyPureTree.prod tyPureTree
  let iterBr := KTm.iter fPureTree tyN1 (KTm.var 0) (ktmRen (upRen Nat.succ) spineStep) (ktmShift b)
  let v := KTm.inr Ty.one prodPt (l.pair r)
  let cand := iterStepCand fPureTree tyN1 v spineStep b
  let mapped := KTm.map fPureTree [tyPureTree] v [iterBr]
  let dSum := KProof.ax (KAxiom.d5SumR Ty.one ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] [iterBr] (l.pair r))
  let dProd := KProof.ax (KAxiom.d5Prod (Ty.var 0) (Ty.var 0) [tyPureTree] [iterBr] l r)
  let dVarL := KProof.ax (KAxiom.d5Var [tyPureTree] [iterBr] 0 l)
  let dVarR := KProof.ax (KAxiom.d5Var [tyPureTree] [iterBr] 0 r)
  let prodN1 := tyN1.prod tyN1
  let sumTy := Ty.one.sum prodN1
  let ml := KTm.map (Ty.var 0) [tyPureTree] l [iterBr]
  let mr := KTm.map (Ty.var 0) [tyPureTree] r [iterBr]
  let sl := spine_len_at l b
  let sr := spine_len_at r b
  let cPairL := mkCong prodN1 ((KTm.var 0).pair (ktmShift mr)) ml dVarL
  let cPairR := mkCong prodN1 ((ktmShift sl).pair (KTm.var 0)) mr dVarR
  let eqPair := mkEqTrans prodN1 (ml.pair mr) cPairL cPairR
  let eqProd := mkEqTrans prodN1 (KTm.map ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] (l.pair r) [iterBr]) dProd eqPair
  let cInr := mkCong sumTy (KTm.inr Ty.one prodN1 (KTm.var 0)) (KTm.map ((Ty.var 0).prod (Ty.var 0)) [tyPureTree] (l.pair r) [iterBr]) eqProd
  let eqMap := mkEqTrans sumTy mapped dSum cInr
  let eqCase := mkCong tyN1 (KTm.case (KTm.var 0) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0)))) mapped eqMap
  let beta := KProof.ax (KAxiom.d3BetaR Ty.one (sl.pair sr) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0))))
  let dSnd := KProof.ax (KAxiom.d2Snd sl sr)
  let cSucc := mkCong tyN1 (ktmSucc (KTm.var 0)) (sl.pair sr).snd dSnd
  mkEqTrans tyN1 cand eqCase
    (mkEqTrans tyN1 (KTm.case (KTm.inr Ty.one prodN1 (sl.pair sr)) ktmZeroN1 (ktmSucc (KTm.snd (KTm.var 0)))) beta cSucc)

-- Entry 0: n1_le_succ : [tyN1] |- var 0 <= succ (var 0)
private def e0 : KThmEntry :=
  let x := KTm.var 0
  let refl := orFail (mkSubReflOfTy tyN1 x)
  let hInr := (KProof.ax (KAxiom.s3R Ty.one x x)).andE2.impE (KProof.orI2 KFm.bot refl)
  let hSucc := (KProof.ax (KAxiom.s4 fN1 x (KTm.inr Ty.one tyN1 x))).andE2.impE
    (KProof.orI2 (KFm.eq tyN1 x (ktmSucc x)) hInr)
  ⟨[tyN1], KFm.sub tyN1 tyN1 x (ktmSucc x), some Footprint.muIPV, hSucc⟩

-- Entry 1: n1_succ_le_mono : [tyN1, tyN1] |- (var 0 <= var 1) -> (succ (var 0) <= succ (var 1))
private def e1 : KThmEntry :=
  let phi : KFm := (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 0)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0)))
  let baseGoal := KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc ktmZeroN1)
  let pBase :=
    let x := KTm.var 0
    let or1 := (KProof.ax (KAxiom.s4 fN1 x (KTm.inl Ty.one tyN1 KTm.unit))).andE1.impE (KProof.hyp 0)
    let brL :=
      let reflSS := orFail (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1))
      let symEq := mkEqSym tyN1 x (KProof.hyp 0)
      let congS := mkCong tyN1 (ktmSucc (KTm.var 0)) ktmZeroN1 symEq
      rwSubL (ktmSucc ktmZeroN1) congS reflSS
    let brR :=
      let or2 := (KProof.ax (KAxiom.s3L tyN1 x KTm.unit)).andE1.impE (KProof.hyp 0)
      let b1 := KProof.botE baseGoal (KProof.hyp 0)
      let b2 := KProof.botE baseGoal ((KProof.ax (KAxiom.s1 x)).andE1.impE (KProof.hyp 0))
      KProof.orE or2 b1 b2
    KProof.impI (KFm.sub tyN1 tyN1 x ktmZeroN1) (KProof.orE or1 brL brR)
  let pStep :=
    let k := KTm.var 0
    let x := KTm.var 1
    let stepGoal := KFm.sub tyN1 tyN1 (ktmSucc x) (ktmSucc (ktmSucc k))
    let or1 := (KProof.ax (KAxiom.s4 fN1 x (KTm.inr Ty.one tyN1 k))).andE1.impE (KProof.hyp 0)
    let brL :=
      let reflSS := orFail (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc k)))
      let symEq := mkEqSym tyN1 x (KProof.hyp 0)
      let congS := mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmSucc k) symEq
      rwSubL (ktmSucc (ktmSucc k)) congS reflSS
    let brR :=
      let or2 := (KProof.ax (KAxiom.s3R Ty.one x k)).andE1.impE (KProof.hyp 0)
      let b1 := KProof.botE stepGoal (KProof.hyp 0)
      let b2 :=
        let hSuccX := (KProof.hyp 3).impE (KProof.hyp 0)
        let hStep := KProof.lemma 0 [ktmSucc k]
        n1SubTrans (ktmSucc x) (ktmSucc k) (ktmSucc (ktmSucc k)) hSuccX hStep
      KProof.orE or2 b1 b2
    KProof.impI (KFm.sub tyN1 tyN1 x (ktmSucc k)) (KProof.orE or1 brL brR)
  let prf := orFail (mkN1Ind (KTm.var 1) phi pBase pStep)
  ⟨[tyN1, tyN1], (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1))), some Footprint.muIPV, prf⟩

-- Entry 2: n1_le_zero : [tyN1] |- ktmZeroN1 <= var 0
private def e2 : KThmEntry :=
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0)
  let pBase := orFail (mkSubReflOfTy tyN1 ktmZeroN1)
  let pStep :=
    let k := KTm.var 0
    n1SubTrans ktmZeroN1 k (ktmSucc k) (KProof.hyp 0) (KProof.lemma 0 [k])
  ⟨[tyN1], phi, some Footprint.muIPV, orFail (mkN1Ind (KTm.var 0) phi pBase pStep)⟩

-- Entry 3: n1_le_norm : [tyN1] |- var 0 <= (var 0).norm
private def e3 : KThmEntry :=
  let phi := KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 0).norm
  let pBase := KProof.lemma 2 [ktmZeroN1.norm]
  let pStep :=
    let k := KTm.var 0
    let h1 := (KProof.lemma 1 [k, k.norm]).impE (KProof.hyp 0)
    let h2 := KProof.lemma 0 [ktmSucc k.norm]
    let h12 := n1SubTrans (ktmSucc k) (ktmSucc k.norm) (ktmSucc (ktmSucc k.norm)) h1 h2
    let eNorm := n1SuccNormEq k
    rwSubR (ktmSucc k) (mkEqSym tyN1 (ktmSucc k).norm eNorm) h12
  ⟨[tyN1], phi, some Footprint.muIPV, orFail (mkN1Ind (KTm.var 0) phi pBase pStep)⟩

-- Entry 4: n1_le_add_r : [tyN1, tyN1] |- var 1 <= var 0 + var 1
private def e4 : KThmEntry :=
  let phi := KFm.sub tyN1 tyN1 (KTm.var 2) ((KTm.var 0).add (KTm.var 2))
  let pBase :=
    let b := KTm.var 1
    let hZero := KProof.ax (KAxiom.n1AddZero b)
    let reflB := orFail (mkSubReflOfTy tyN1 b)
    rwSubR b (mkEqSym tyN1 (ktmZeroN1.add b) hZero) reflB
  let pStep :=
    let k := KTm.var 0
    let b := KTm.var 2
    let hStep := KProof.lemma 0 [k.add b]
    let h1 := n1SubTrans b (k.add b) (ktmSucc (k.add b)) (KProof.hyp 0) hStep
    let hEq := KProof.ax (KAxiom.n1AddSucc k b)
    rwSubR b (mkEqSym tyN1 ((ktmSucc k).add b) hEq) h1
  ⟨[tyN1, tyN1], KFm.sub tyN1 tyN1 (KTm.var 1) ((KTm.var 0).add (KTm.var 1)), some Footprint.muIPV, orFail (mkN1Ind (KTm.var 0) phi pBase pStep)⟩

-- Entry 5: n1_add_succ_r : [tyN1, tyN1] |- var 0 + succ (var 1) = succ (var 0 + var 1)
private def e5 : KThmEntry :=
  let phi := KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 2))) (ktmSucc ((KTm.var 0).add (KTm.var 2)))
  let pBase :=
    let b := KTm.var 1
    let e1 := KProof.ax (KAxiom.n1AddZero (ktmSucc b))
    let e2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmZeroN1.add b) (KProof.ax (KAxiom.n1AddZero b))
    mkEqTrans tyN1 (ktmZeroN1.add (ktmSucc b)) e1 (mkEqSym tyN1 (ktmSucc (ktmZeroN1.add b)) e2)
  let pStep :=
    let k := KTm.var 0
    let b := KTm.var 2
    let e1 := KProof.ax (KAxiom.n1AddSucc k (ktmSucc b))
    let e2 := mkCong tyN1 (ktmSucc (KTm.var 0)) (k.add (ktmSucc b)) (KProof.hyp 0)
    let e3 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((ktmSucc k).add b) (KProof.ax (KAxiom.n1AddSucc k b))
    mkEqTrans tyN1 ((ktmSucc k).add (ktmSucc b))
      (mkEqTrans tyN1 ((ktmSucc k).add (ktmSucc b)) e1 e2)
      (mkEqSym tyN1 (ktmSucc ((ktmSucc k).add b)) e3)
  ⟨[tyN1, tyN1], KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 1))) (ktmSucc ((KTm.var 0).add (KTm.var 1))), some Footprint.muIPV, orFail (mkN1Ind (KTm.var 0) phi pBase pStep)⟩

-- Entry 6: spine_unfold_leaf
private def e6 : KThmEntry :=
  let b := KTm.var 0
  let prodPt := tyPureTree.prod tyPureTree
  let v := KTm.inl Ty.one prodPt KTm.unit
  let cand := iterStepCand fPureTree tyN1 v spineStep b
  let prf :=
    let eqCand := candLeafEqZero b
    let hZeroSub := rwSubL b.norm leafNormEqZeroNorm (KProof.hyp 0)
    let cNorm := mkCong tyN1 (KTm.var 0).norm ktmZeroN1 (mkEqSym tyN1 cand eqCand)
    let hCandSub := rwSubL b.norm cNorm hZeroSub
    let hI1 := (KProof.ax (KAxiom.i1 fPureTree tyN1 v spineStep b)).impE hCandSub
    mkEqTrans tyN1 (spine_len_at ktmLeaf b) hI1 eqCand
  ⟨[tyN1], (KFm.sub tyN1 tyN1 ktmLeaf.norm b.norm).imp (KFm.eq tyN1 (spine_len_at ktmLeaf b) ktmZeroN1), some Footprint.muIPV, KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm b.norm) prf⟩

-- Entry 7: spine_norm_le
private def e7 : KThmEntry :=
  let phi := (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2).norm).imp (KFm.sub tyN1 tyN1 (spine_len_at (KTm.var 0) (KTm.var 2)).norm (KTm.var 0).norm)
  let pLeaf :=
    let b := KTm.var 1
    let eqSp := (KProof.lemma 6 [b]).impE (KProof.hyp 0)
    let cNorm := mkCong tyN1 (KTm.var 0).norm (spine_len_at ktmLeaf b) eqSp
    let eqLeaf := mkEqTrans tyN1 (spine_len_at ktmLeaf b).norm cNorm (mkEqSym tyN1 ktmLeaf.norm leafNormEqZeroNorm)
    let refl := orFail (mkSubReflOfTy tyN1 ktmLeaf.norm)
    KProof.impI (KFm.sub tyN1 tyN1 ktmLeaf.norm b.norm) (rwSubL ktmLeaf.norm (mkEqSym tyN1 (spine_len_at ktmLeaf b).norm eqLeaf) refl)
  let pNode :=
    let l := KTm.var 1
    let r := KTm.var 0
    let b := KTm.var 3
    let prodPt := tyPureTree.prod tyPureTree
    let v := KTm.inr Ty.one prodPt (l.pair r)
    let cand := iterStepCand fPureTree tyN1 v spineStep b
    let prf :=
      let rSubNode := subRInNode l r
      let rNormSubNode := (KProof.ax (KAxiom.s5NormMono r (ktmNode l r))).impE rSubNode
      let rNormSubB := n1SubTrans r.norm (ktmNode l r).norm b.norm rNormSubNode (KProof.hyp 0)
      let ihR := (KProof.hyp 1).impE rNormSubB
      let eqCand := candNodeEqSucc l r b
      let sr := spine_len_at r b
      let hAdd := KProof.lemma 4 [l.norm, r.norm]
      let hSrAdd := n1SubTrans sr.norm r.norm (l.norm.add r.norm) ihR hAdd
      let hS1 := (KProof.lemma 1 [sr.norm, l.norm.add r.norm]).impE hSrAdd
      let hS2 := (KProof.lemma 1 [ktmSucc sr.norm, ktmSucc (l.norm.add r.norm)]).impE hS1
      let hS3 := n1SubTrans (ktmSucc (ktmSucc sr.norm)) (ktmSucc (ktmSucc (l.norm.add r.norm))) (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) hS2 (KProof.lemma 0 [ktmSucc (ktmSucc (l.norm.add r.norm))])
      let eqCandNorm := mkEqTrans tyN1 cand.norm (mkCong tyN1 (KTm.var 0).norm cand eqCand) (n1SuccNormEq sr)
      let eqNodeNorm := nodeNormEq l r
      let hCandLeNode0 := rwSubL (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) (mkEqSym tyN1 cand.norm eqCandNorm) hS3
      let hCandLeNode := rwSubR cand.norm (mkEqSym tyN1 (ktmNode l r).norm eqNodeNorm) hCandLeNode0
      let hCandLeB := n1SubTrans cand.norm (ktmNode l r).norm b.norm hCandLeNode (KProof.hyp 0)
      let hI1 := (KProof.ax (KAxiom.i1 fPureTree tyN1 v spineStep b)).impE hCandLeB
      let cSpNorm := mkCong tyN1 (KTm.var 0).norm (spine_len_at (ktmNode l r) b) hI1
      rwSubL (ktmNode l r).norm (mkEqSym tyN1 (spine_len_at (ktmNode l r) b).norm cSpNorm) hCandLeNode
    KProof.impI (KFm.sub tyN1 tyN1 (ktmNode l r).norm b.norm) prf
  ⟨[tyPureTree, tyN1], (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1).norm).imp (KFm.sub tyN1 tyN1 (spine_len_at (KTm.var 0) (KTm.var 1)).norm (KTm.var 0).norm), some Footprint.muIPV, orFail (mkPureTreeInd (KTm.var 0) phi pLeaf pNode)⟩

-- Entry 8: spine_unfold_node
private def e8 : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b := KTm.var 2
  let prodPt := tyPureTree.prod tyPureTree
  let v := KTm.inr Ty.one prodPt (l.pair r)
  let cand := iterStepCand fPureTree tyN1 v spineStep b
  let prf :=
    let rSubNode := subRInNode l r
    let rNormSubNode := (KProof.ax (KAxiom.s5NormMono r (ktmNode l r))).impE rSubNode
    let rNormSubB := n1SubTrans r.norm (ktmNode l r).norm b.norm rNormSubNode (KProof.hyp 0)
    let ihR := (KProof.lemma 7 [r, b]).impE rNormSubB
    let eqCand := candNodeEqSucc l r b
    let sr := spine_len_at r b
    let hAdd := KProof.lemma 4 [l.norm, r.norm]
    let hSrAdd := n1SubTrans sr.norm r.norm (l.norm.add r.norm) ihR hAdd
    let hS1 := (KProof.lemma 1 [sr.norm, l.norm.add r.norm]).impE hSrAdd
    let hS2 := (KProof.lemma 1 [ktmSucc sr.norm, ktmSucc (l.norm.add r.norm)]).impE hS1
    let hS3 := n1SubTrans (ktmSucc (ktmSucc sr.norm)) (ktmSucc (ktmSucc (l.norm.add r.norm))) (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) hS2 (KProof.lemma 0 [ktmSucc (ktmSucc (l.norm.add r.norm))])
    let eqCandNorm := mkEqTrans tyN1 cand.norm (mkCong tyN1 (KTm.var 0).norm cand eqCand) (n1SuccNormEq sr)
    let eqNodeNorm := nodeNormEq l r
    let hCandLeNode0 := rwSubL (ktmSucc (ktmSucc (ktmSucc (l.norm.add r.norm)))) (mkEqSym tyN1 cand.norm eqCandNorm) hS3
    let hCandLeNode := rwSubR cand.norm (mkEqSym tyN1 (ktmNode l r).norm eqNodeNorm) hCandLeNode0
    let hCandLeB := n1SubTrans cand.norm (ktmNode l r).norm b.norm hCandLeNode (KProof.hyp 0)
    let hI1 := (KProof.ax (KAxiom.i1 fPureTree tyN1 v spineStep b)).impE hCandLeB
    mkEqTrans tyN1 (spine_len_at (ktmNode l r) b) hI1 eqCand
  ⟨[tyPureTree, tyPureTree, tyN1], (KFm.sub tyN1 tyN1 (ktmNode l r).norm b.norm).imp (KFm.eq tyN1 (spine_len_at (ktmNode l r) b) (ktmSucc (spine_len_at r b))), some Footprint.muIPV, KProof.impI (KFm.sub tyN1 tyN1 (ktmNode l r).norm b.norm) prf⟩

-- Entry 9: spine_bound_irrel
private def e9 : KThmEntry :=
  let phi := ((KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2).norm).and (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 3).norm)).imp (KFm.eq tyN1 (spine_len_at (KTm.var 0) (KTm.var 2)) (spine_len_at (KTm.var 0) (KTm.var 3)))
  let pLeaf :=
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    let e1 := (KProof.lemma 6 [b1]).impE (KProof.andE1 (KProof.hyp 0))
    let e2 := (KProof.lemma 6 [b2]).impE (KProof.andE2 (KProof.hyp 0))
    KProof.impI ((KFm.sub tyN1 tyN1 ktmLeaf.norm b1.norm).and (KFm.sub tyN1 tyN1 ktmLeaf.norm b2.norm))
      (mkEqTrans tyN1 (spine_len_at ktmLeaf b1) e1 (mkEqSym tyN1 (spine_len_at ktmLeaf b2) e2))
  let pNode :=
    let l := KTm.var 1
    let r := KTm.var 0
    let b1 := KTm.var 3
    let b2 := KTm.var 4
    let prf :=
      let h1 := KProof.andE1 (KProof.hyp 0)
      let h2 := KProof.andE2 (KProof.hyp 0)
      let rNormSubNode := (KProof.ax (KAxiom.s5NormMono r (ktmNode l r))).impE (subRInNode l r)
      let rB1 := n1SubTrans r.norm (ktmNode l r).norm b1.norm rNormSubNode h1
      let rB2 := n1SubTrans r.norm (ktmNode l r).norm b2.norm rNormSubNode h2
      let ihR := (KProof.hyp 1).impE (rB1.andI rB2)
      let cIh := mkCong tyN1 (ktmSucc (KTm.var 0)) (spine_len_at r b1) ihR
      let u1 := (KProof.lemma 8 [l, r, b1]).impE h1
      let u2 := (KProof.lemma 8 [l, r, b2]).impE h2
      mkEqTrans tyN1 (spine_len_at (ktmNode l r) b1) u1
        (mkEqTrans tyN1 (ktmSucc (spine_len_at r b1)) cIh (mkEqSym tyN1 (spine_len_at (ktmNode l r) b2) u2))
    KProof.impI ((KFm.sub tyN1 tyN1 (ktmNode l r).norm b1.norm).and (KFm.sub tyN1 tyN1 (ktmNode l r).norm b2.norm)) prf
  ⟨[tyPureTree, tyN1, tyN1], ((KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 1).norm).and (KFm.sub tyN1 tyN1 (KTm.var 0).norm (KTm.var 2).norm)).imp (KFm.eq tyN1 (spine_len_at (KTm.var 0) (KTm.var 1)) (spine_len_at (KTm.var 0) (KTm.var 2))), some Footprint.muIPV, orFail (mkPureTreeInd (KTm.var 0) phi pLeaf pNode)⟩

-- Entry 10: spine_len_leaf
private def e10 : KThmEntry :=
  let prf := (KProof.lemma 6 [ktmLeaf.norm]).impE (KProof.lemma 3 [ktmLeaf.norm])
  ⟨[], KFm.eq tyN1 (spine_len ktmLeaf) ktmZeroN1, some Footprint.muIPV, prf⟩

-- Entry 11: spine_len_node
private def e11 : KThmEntry :=
  let l := KTm.var 0
  let r := KTm.var 1
  let b1 := (ktmNode l r).norm
  let b2 := r.norm
  let prf :=
    let hB1 := KProof.lemma 3 [b1]
    let u1 := (KProof.lemma 8 [l, r, b1]).impE hB1
    let rNormSubB1 := (KProof.ax (KAxiom.s5NormMono r (ktmNode l r))).impE (subRInNode l r)
    let rNormSubB1N := n1SubTrans r.norm b1 b1.norm rNormSubB1 hB1
    let rNormSubB2N := KProof.lemma 3 [b2]
    let eqIrrel := (KProof.lemma 9 [r, b1, b2]).impE (rNormSubB1N.andI rNormSubB2N)
    let cSucc := mkCong tyN1 (ktmSucc (KTm.var 0)) (spine_len_at r b1) eqIrrel
    mkEqTrans tyN1 (spine_len (ktmNode l r)) u1 cSucc
  ⟨[tyPureTree, tyPureTree], KFm.eq tyN1 (spine_len (ktmNode l r)) (ktmSucc (spine_len r)), some Footprint.muIPV, prf⟩

-- Entry 12: tree_with_spine_exists
private def sN : Nat → KTm → KTm
  | 0, x => x
  | n + 1, x => ktmSucc (sN n x)

private def monoN : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, p => p
  | n + 1, a, b, p => (KProof.lemma 1 [sN n a, sN n b]).impE (monoN n a b p)

private def e12 : KThmEntry :=
  let phi := kfmBExistsPrec tyPureTree (KTm.add (KTm.add (KTm.var 0) (KTm.var 0)) (KTm.var 0)) (KFm.eq tyN1 (spine_len (KTm.var 0)) (KTm.var 1))
  let bodyOf (bndTerm nTerm : KTm) : KFm := (kfmPrec (KTm.var 0) (ktmShift bndTerm)).and (KFm.eq tyN1 (spine_len (KTm.var 0)) (ktmShift nTerm))
  let pBase :=
    let z3 := KTm.add (KTm.add ktmZeroN1 ktmZeroN1) ktmZeroN1
    let e00 := KProof.ax (KAxiom.n1AddZero ktmZeroN1)
    let e000 := mkEqTrans tyN1 z3 (mkCong tyN1 ((KTm.var 0).add ktmZeroN1) (ktmZeroN1.add ktmZeroN1) e00) e00
    let eZNorm := mkCong tyN1 (KTm.var 0).norm z3 e000
    let eqLeafZ3Norm := mkEqTrans tyN1 ktmLeaf.norm leafNormEqZeroNorm (mkEqSym tyN1 z3.norm eZNorm)
    let reflLeaf := orFail (mkSubReflOfTy tyN1 ktmLeaf.norm)
    let hPrec := rwSubR ktmLeaf.norm eqLeafZ3Norm reflLeaf
    let hEq := KProof.lemma 10 []
    KProof.existsI tyPureTree (bodyOf z3 ktmZeroN1) ktmLeaf (hPrec.andI hEq)
  let pStep :=
    let k := KTm.var 0
    let sk := ktmSucc k
    let sk3 := KTm.add (KTm.add sk sk) sk
    let psiInStep := kfmBExistsPrec tyPureTree sk3 (KFm.eq tyN1 (spine_len (KTm.var 0)) (ktmShift sk))
    let body :=
      let t := KTm.var 0
      let k' := KTm.var 1
      let sk' := ktmSucc k'
      let k3' := KTm.add (KTm.add k' k') k'
      let sk3' := KTm.add (KTm.add sk' sk') sk'
      let w := ktmNode ktmLeaf t
      let hPrecT := KProof.andE1 (KProof.hyp 0)
      let hEqT := KProof.andE2 (KProof.hyp 0)
      let hMono6 := monoN 6 t.norm k3'.norm hPrecT
      let eqWNorm : KProof :=
        let eqNode := nodeNormEq ktmLeaf t
        let cLeaf := mkCong tyN1 ((KTm.var 0).add (ktmShift t.norm)) ktmLeaf.norm leafNormEq3
        let add0 := KProof.ax (KAxiom.n1AddZero t.norm)
        let add1 := KProof.ax (KAxiom.n1AddSucc ktmZeroN1 t.norm)
        let add2 := KProof.ax (KAxiom.n1AddSucc (sN 1 ktmZeroN1) t.norm)
        let add3 := KProof.ax (KAxiom.n1AddSucc (sN 2 ktmZeroN1) t.norm)
        let eq3Add := mkEqTrans tyN1 ((sN 3 ktmZeroN1).add t.norm) add3
          (mkCong tyN1 (ktmSucc (KTm.var 0)) ((sN 2 ktmZeroN1).add t.norm)
            (mkEqTrans tyN1 ((sN 2 ktmZeroN1).add t.norm) add2
              (mkCong tyN1 (ktmSucc (KTm.var 0)) ((sN 1 ktmZeroN1).add t.norm)
                (mkEqTrans tyN1 ((sN 1 ktmZeroN1).add t.norm) add1
                  (mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmZeroN1.add t.norm) add0)))))
        let eqSum := mkEqTrans tyN1 (ktmLeaf.norm.add t.norm) cLeaf eq3Add
        let cS3 := mkCong tyN1 (sN 3 (KTm.var 0)) (ktmLeaf.norm.add t.norm) eqSum
        mkEqTrans tyN1 w.norm eqNode cS3
      let eqSk3Norm : KProof :=
        let eSkSk := mkEqTrans tyN1 (sk'.add sk') (KProof.ax (KAxiom.n1AddSucc k' sk'))
          (mkCong tyN1 (ktmSucc (KTm.var 0)) (k'.add sk') (KProof.lemma 5 [k', k']))
        let eSkSkSk0 := mkCong tyN1 ((KTm.var 0).add (ktmShift sk')) (sk'.add sk') eSkSk
        let e1 := KProof.ax (KAxiom.n1AddSucc (ktmSucc (k'.add k')) sk')
        let e2 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((ktmSucc (k'.add k')).add sk') (KProof.ax (KAxiom.n1AddSucc (k'.add k') sk'))
        let e3 := mkCong tyN1 (sN 2 (KTm.var 0)) ((k'.add k').add sk') (KProof.lemma 5 [k'.add k', k'])
        let eqSk3 := mkEqTrans tyN1 sk3' eSkSkSk0
          (mkEqTrans tyN1 ((sN 2 (k'.add k')).add sk') e1
            (mkEqTrans tyN1 (ktmSucc ((ktmSucc (k'.add k')).add sk')) e2 e3))
        let cNorm := mkCong tyN1 (KTm.var 0).norm sk3' eqSk3
        let sn1 := n1SuccNormEq (sN 2 k3')
        let sn2 := mkCong tyN1 (sN 2 (KTm.var 0)) (sN 2 k3').norm (n1SuccNormEq (sN 1 k3'))
        let sn3 := mkCong tyN1 (sN 4 (KTm.var 0)) (sN 1 k3').norm (n1SuccNormEq k3')
        mkEqTrans tyN1 sk3'.norm cNorm
          (mkEqTrans tyN1 (sN 3 k3').norm sn1 (mkEqTrans tyN1 (sN 2 (sN 2 k3').norm) sn2 sn3))
      let hPrecW0 := rwSubL (sN 6 k3'.norm) (mkEqSym tyN1 w.norm eqWNorm) hMono6
      let hPrecW := rwSubR w.norm (mkEqSym tyN1 sk3'.norm eqSk3Norm) hPrecW0
      let hSpNode := KProof.lemma 11 [ktmLeaf, t]
      let hSpSucc := mkCong tyN1 (ktmSucc (KTm.var 0)) (spine_len t) hEqT
      let hSpW := mkEqTrans tyN1 (spine_len w) hSpNode hSpSucc
      KProof.existsI tyPureTree (bodyOf sk3' sk') w (hPrecW.andI hSpW)
    KProof.existsE psiInStep (KProof.hyp 0) body
  ⟨[tyN1], phi, some (Footprint.muISi2 1), orFail (mkN1Ind (KTm.var 0) phi pBase pStep)⟩

private def ppTy : Ty → String
  | .zero => "0" | .one => "1" | .var n => s!"X{n}"
  | .sum a b => s!"({ppTy a}+{ppTy b})"
  | .prod a b => s!"({ppTy a}*{ppTy b})"
  | .mu f => s!"mu({ppTy f})"

private def ppTm : KTm → String
  | .var n => s!"v{n}" | .absurd _ r => s!"abs({ppTm r})" | .unit => "()"
  | .pair a b => s!"({ppTm a},{ppTm b})" | .fst r => s!"fst({ppTm r})" | .snd r => s!"snd({ppTm r})"
  | .inl _ _ r => s!"inl({ppTm r})" | .inr _ _ r => s!"inr({ppTm r})"
  | .case r u v => s!"case({ppTm r},{ppTm u},{ppTm v})"
  | .in_ _ r => s!"in({ppTm r})" | .out r => s!"out({ppTm r})"
  | .map _ _ v _ => s!"map({ppTm v})" | .norm r => s!"norm({ppTm r})"
  | .add a b => s!"({ppTm a}+{ppTm b})" | .mul a b => s!"({ppTm a}*{ppTm b})"
  | .iter _ _ s _ b => s!"iter({ppTm s},{ppTm b})"

private def ppFm : KFm → String
  | .bot => "bot" | .top => "top"
  | .eq _ s t => s!"({ppTm s} = {ppTm t})" | .sub _ _ s t => s!"({ppTm s} <= {ppTm t})"
  | .and a b => s!"({ppFm a} /\\ {ppFm b})" | .or a b => s!"({ppFm a} \\/ {ppFm b})"
  | .imp a b => s!"({ppFm a} -> {ppFm b})" | .forall_ _ b => s!"forall({ppFm b})" | .exists_ _ b => s!"exists({ppFm b})"

private def buildEnv : List KThmEntry → List EnvEntry → List EnvEntry
  | [], env => env
  | e :: es, env => match checkEntry env e with | some item => buildEnv es (env ++ [item]) | none => env

private def dbgP (env : List EnvEntry) (G : Ctx) (D : List KFm) (lbl : String) (p : KProof) : String :=
  match synthProof env G D p with
  | some (f, _) => s!"{lbl}: OK => {ppFm f}"
  | none => s!"{lbl}: NONE"

private def diagE12 : List String :=
  let env11 := buildEnv [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] []
  let phi := kfmBExistsPrec tyPureTree (KTm.add (KTm.add (KTm.var 0) (KTm.var 0)) (KTm.var 0)) (KFm.eq tyN1 (spine_len (KTm.var 0)) (KTm.var 1))
  let bodyOf (bndTerm nTerm : KTm) : KFm := (kfmPrec (KTm.var 0) (ktmShift bndTerm)).and (KFm.eq tyN1 (spine_len (KTm.var 0)) (ktmShift nTerm))
  let z3 := KTm.add (KTm.add ktmZeroN1 ktmZeroN1) ktmZeroN1
  let e00 := KProof.ax (KAxiom.n1AddZero ktmZeroN1)
  let e000 := mkEqTrans tyN1 z3 (mkCong tyN1 ((KTm.var 0).add ktmZeroN1) (ktmZeroN1.add ktmZeroN1) e00) e00
  let eZNorm := mkCong tyN1 (KTm.var 0).norm z3 e000
  let eqLeafZ3Norm := mkEqTrans tyN1 ktmLeaf.norm leafNormEqZeroNorm (mkEqSym tyN1 z3.norm eZNorm)
  let reflLeaf := orFail (mkSubReflOfTy tyN1 ktmLeaf.norm)
  let hPrec := rwSubR ktmLeaf.norm eqLeafZ3Norm reflLeaf
  let hEq := KProof.lemma 10 []
  let pBase := KProof.existsI tyPureTree (bodyOf z3 ktmZeroN1) ktmLeaf (hPrec.andI hEq)
  let k := KTm.var 0
  let sk := ktmSucc k
  let sk3 := KTm.add (KTm.add sk sk) sk
  let psiInStep := kfmBExistsPrec tyPureTree sk3 (KFm.eq tyN1 (spine_len (KTm.var 0)) (ktmShift sk))
  let t := KTm.var 0
  let k' := KTm.var 1
  let sk' := ktmSucc k'
  let k3' := KTm.add (KTm.add k' k') k'
  let sk3' := KTm.add (KTm.add sk' sk') sk'
  let w := ktmNode ktmLeaf t
  let hyp0Step := (kfmPrec (KTm.var 0) (ktmShift k3')).and (KFm.eq tyN1 (spine_len (KTm.var 0)) (KTm.var 1))
  let Dbody := [hyp0Step]
  let Gbody := [tyPureTree, tyN1, tyN1]
  let hPrecT := KProof.andE1 (KProof.hyp 0)
  let hEqT := KProof.andE2 (KProof.hyp 0)
  let hMono6 := monoN 6 t.norm k3'.norm hPrecT
  let eqNode := nodeNormEq ktmLeaf t
  let cLeaf := mkCong tyN1 ((KTm.var 0).add (ktmShift t.norm)) ktmLeaf.norm leafNormEq3
  let add0 := KProof.ax (KAxiom.n1AddZero t.norm)
  let add1 := KProof.ax (KAxiom.n1AddSucc ktmZeroN1 t.norm)
  let add2 := KProof.ax (KAxiom.n1AddSucc (sN 1 ktmZeroN1) t.norm)
  let add3 := KProof.ax (KAxiom.n1AddSucc (sN 2 ktmZeroN1) t.norm)
  let eq3Add := mkEqTrans tyN1 ((sN 3 ktmZeroN1).add t.norm) add3
    (mkCong tyN1 (ktmSucc (KTm.var 0)) ((sN 2 ktmZeroN1).add t.norm)
      (mkEqTrans tyN1 ((sN 2 ktmZeroN1).add t.norm) add2
        (mkCong tyN1 (ktmSucc (KTm.var 0)) ((sN 1 ktmZeroN1).add t.norm)
          (mkEqTrans tyN1 ((sN 1 ktmZeroN1).add t.norm) add1
            (mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmZeroN1.add t.norm) add0)))))
  let eqSum := mkEqTrans tyN1 (ktmLeaf.norm.add t.norm) cLeaf eq3Add
  let cS3 := mkCong tyN1 (sN 3 (KTm.var 0)) (ktmLeaf.norm.add t.norm) eqSum
  let eqWNorm := mkEqTrans tyN1 w.norm eqNode cS3
  let eSkSk := mkEqTrans tyN1 (sk'.add sk') (KProof.ax (KAxiom.n1AddSucc k' sk'))
    (mkCong tyN1 (ktmSucc (KTm.var 0)) (k'.add sk') (KProof.lemma 5 [k', k']))
  let eSkSkSk0 := mkCong tyN1 ((KTm.var 0).add (ktmShift sk')) (sk'.add sk') eSkSk
  let e1 := KProof.ax (KAxiom.n1AddSucc (ktmSucc (k'.add k')) sk')
  let e2 := mkCong tyN1 (ktmSucc (KTm.var 0)) ((ktmSucc (k'.add k')).add sk') (KProof.ax (KAxiom.n1AddSucc (k'.add k') sk'))
  let e3 := mkCong tyN1 (sN 2 (KTm.var 0)) ((k'.add k').add sk') (KProof.lemma 5 [k'.add k', k'])
  let eqSk3 := mkEqTrans tyN1 sk3' eSkSkSk0
    (mkEqTrans tyN1 ((sN 2 (k'.add k')).add sk') e1
      (mkEqTrans tyN1 (ktmSucc ((ktmSucc (k'.add k')).add sk')) e2 e3))
  let cNorm := mkCong tyN1 (KTm.var 0).norm sk3' eqSk3
  let sn1 := n1SuccNormEq (sN 2 k3')
  let sn2 := mkCong tyN1 (sN 2 (KTm.var 0)) (sN 2 k3').norm (n1SuccNormEq (sN 1 k3'))
  let sn3 := mkCong tyN1 (sN 4 (KTm.var 0)) (sN 1 k3').norm (n1SuccNormEq k3')
  let eqSk3Norm := mkEqTrans tyN1 sk3'.norm cNorm
    (mkEqTrans tyN1 (sN 3 k3').norm sn1 (mkEqTrans tyN1 (sN 2 (sN 2 k3').norm) sn2 sn3))
  let hPrecW0 := rwSubL (sN 6 k3'.norm) (mkEqSym tyN1 w.norm eqWNorm) hMono6
  let hPrecW := rwSubR w.norm (mkEqSym tyN1 sk3'.norm eqSk3Norm) hPrecW0
  let hSpNode := KProof.lemma 11 [ktmLeaf, t]
  let hSpSucc := mkCong tyN1 (ktmSucc (KTm.var 0)) (spine_len t) hEqT
  let hSpW := mkEqTrans tyN1 (spine_len w) hSpNode hSpSucc
  let body := KProof.existsI tyPureTree (bodyOf sk3' sk') w (hPrecW.andI hSpW)
  let pStep := KProof.existsE psiInStep (KProof.hyp 0) body
  [ s!"env11.len={env11.length}",
    s!"sel={(selectConstructiveIndAx tyN1 (KTm.var 0) phi).isSome}",
    s!"mkInd={(mkN1Ind (KTm.var 0) phi pBase pStep).isSome}",
    dbgP env11 [tyN1] [] "pBase" pBase,
    dbgP env11 Gbody Dbody "hMono6" hMono6,
    dbgP env11 Gbody Dbody "eqWNorm" eqWNorm,
    dbgP env11 Gbody Dbody "eqSk3Norm" eqSk3Norm,
    dbgP env11 Gbody Dbody "hPrecW" hPrecW,
    dbgP env11 Gbody Dbody "hSpW" hSpW,
    dbgP env11 Gbody Dbody "body" body,
    dbgP env11 [tyN1, tyN1] [phi] "pStep" pStep,
    dbgP env11 [tyN1] [] "e12" (orFail (mkN1Ind (KTm.var 0) phi pBase pStep)),
    s!"chk12={(checkEntry env11 e12).isSome}" ]

#eval String.intercalate "\n" diagE12

def _probe : Nat := "err"

