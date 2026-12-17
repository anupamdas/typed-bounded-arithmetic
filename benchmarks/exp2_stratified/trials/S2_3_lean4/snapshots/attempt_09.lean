import MuPVLean
open MuPVLean

private def rep_add_step (c : KTm) : KTm :=
  .case (.var 0) ktmZeroN1 (.add (.var 0) (ktmShift (ktmShift c)))

def rep_add (c n : KTm) : KTm :=
  .iter fN1 tyN1 n (rep_add_step c) (.mul n c)

private def unwrapP : Option KProof → KProof
  | some p => p
  | none => .topI

private def congSucc (a : KTm) (p : KProof) : KProof :=
  mkCong tyN1 (ktmSucc (.var 0)) a p

private def congAddL (a c : KTm) (p : KProof) : KProof :=
  mkCong tyN1 (.add (.var 0) (ktmShift c)) a p

private def congAddR (a b : KTm) (p : KProof) : KProof :=
  mkCong tyN1 (.add (ktmShift a) (.var 0)) b p

private def congMulL (a c : KTm) (p : KProof) : KProof :=
  mkCong tyN1 (.mul (.var 0) (ktmShift c)) a p

private def congSumInl (ty1 ty2 : Ty) (a : KTm) (p : KProof) : KProof :=
  mkCong (ty1.sum ty2) (.inl ty1 ty2 (.var 0)) a p

private def congSumInr (ty1 ty2 : Ty) (a : KTm) (p : KProof) : KProof :=
  mkCong (ty1.sum ty2) (.inr ty1 ty2 (.var 0)) a p

private def eqTrans3 (sig : Ty) (s1 t1 t2 : KTm) (p1 p2 p3 : KProof) : KProof :=
  mkEqTrans sig s1 p1 (mkEqTrans sig t1 p2 (let _ := t2; p3))

private def eqTrans4 (sig : Ty) (s1 t1 t2 t3 : KTm) (p1 p2 p3 p4 : KProof) : KProof :=
  mkEqTrans sig s1 p1 (eqTrans3 sig t1 t2 t3 p2 p3 p4)

private def eqTrans5 (sig : Ty) (s1 t1 t2 t3 t4 : KTm) (p1 p2 p3 p4 p5 : KProof) : KProof :=
  mkEqTrans sig s1 p1 (eqTrans4 sig t1 t2 t3 t4 p2 p3 p4 p5)

-- Entry 0: x + 0 = x
private def eAddZeroR : KThmEntry :=
  let goal := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let pBase := KProof.ax (.n1AddZero ktmZeroN1)
  let p1 := KProof.ax (.n1AddSucc (.var 0) ktmZeroN1)
  let p2 := congSucc (.add (.var 0) ktmZeroN1) (.hyp 0)
  let pSucc := mkEqTrans tyN1 (.add (ktmSucc (.var 0)) ktmZeroN1) p1 p2
  ⟨[tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 1: x + S y = S (x + y)
private def eAddSuccR : KThmEntry :=
  let goal := KFm.eq tyN1 (.add (.var 0) (ktmSucc (.var 1))) (ktmSucc (.add (.var 0) (.var 1)))
  let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc (.var 2))) (ktmSucc (.add (.var 0) (.var 2)))
  let pBase :=
    let p1 := KProof.ax (.n1AddZero (ktmSucc (.var 1)))
    let p2 := mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (KProof.ax (.n1AddZero (.var 1)))
    let p3 := congSucc (.var 1) p2
    mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc (.var 1))) p1 p3
  let pSucc :=
    let p1 := KProof.ax (.n1AddSucc (.var 0) (ktmSucc (.var 2)))
    let p2 := congSucc (.add (.var 0) (ktmSucc (.var 2))) (.hyp 0)
    let p3 := congSucc (ktmSucc (.add (.var 0) (.var 2))) (mkEqSym tyN1 (.add (ktmSucc (.var 0)) (.var 2)) (KProof.ax (.n1AddSucc (.var 0) (.var 2))))
    eqTrans3 tyN1 (.add (ktmSucc (.var 0)) (ktmSucc (.var 2))) (ktmSucc (.add (.var 0) (ktmSucc (.var 2)))) (ktmSucc (ktmSucc (.add (.var 0) (.var 2)))) p1 p2 p3
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 2: x + y = y + x
private def eAddComm : KThmEntry :=
  let goal := KFm.eq tyN1 (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))
  let phi := KFm.eq tyN1 (.add (.var 0) (.var 2)) (.add (.var 2) (.var 0))
  let pBase :=
    let p1 := KProof.ax (.n1AddZero (.var 1))
    let p2 := mkEqSym tyN1 (.add (.var 1) ktmZeroN1) (.lemma 0 [.var 1])
    mkEqTrans tyN1 (.add ktmZeroN1 (.var 1)) p1 p2
  let pSucc :=
    let p1 := KProof.ax (.n1AddSucc (.var 0) (.var 2))
    let p2 := congSucc (.add (.var 0) (.var 2)) (.hyp 0)
    let p3 := mkEqSym tyN1 (.add (.var 2) (ktmSucc (.var 0))) (.lemma 1 [.var 2, .var 0])
    eqTrans3 tyN1 (.add (ktmSucc (.var 0)) (.var 2)) (ktmSucc (.add (.var 0) (.var 2))) (ktmSucc (.add (.var 2) (.var 0))) p1 p2 p3
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 3: (x + y) + z = x + (y + z)
private def eAddAssoc : KThmEntry :=
  let goal := KFm.eq tyN1 (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))
  let phi := KFm.eq tyN1 (.add (.add (.var 0) (.var 2)) (.var 3)) (.add (.var 0) (.add (.var 2) (.var 3)))
  let pBase :=
    let p1 := congAddL (.add ktmZeroN1 (.var 1)) (.var 2) (KProof.ax (.n1AddZero (.var 1)))
    let p2 := mkEqSym tyN1 (.add ktmZeroN1 (.add (.var 1) (.var 2))) (KProof.ax (.n1AddZero (.add (.var 1) (.var 2))))
    mkEqTrans tyN1 (.add (.add ktmZeroN1 (.var 1)) (.var 2)) p1 p2
  let pSucc :=
    let p1 := congAddL (.add (ktmSucc (.var 0)) (.var 2)) (.var 3) (KProof.ax (.n1AddSucc (.var 0) (.var 2)))
    let p2 := KProof.ax (.n1AddSucc (.add (.var 0) (.var 2)) (.var 3))
    let p3 := congSucc (.add (.add (.var 0) (.var 2)) (.var 3)) (.hyp 0)
    let p4 := mkEqSym tyN1 (.add (ktmSucc (.var 0)) (.add (.var 2) (.var 3))) (KProof.ax (.n1AddSucc (.var 0) (.add (.var 2) (.var 3))))
    eqTrans4 tyN1
      (.add (.add (ktmSucc (.var 0)) (.var 2)) (.var 3))
      (.add (ktmSucc (.add (.var 0) (.var 2))) (.var 3))
      (ktmSucc (.add (.add (.var 0) (.var 2)) (.var 3)))
      (ktmSucc (.add (.var 0) (.add (.var 2) (.var 3))))
      p1 p2 p3 p4
  ⟨[tyN1, tyN1, tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 4: (a + b) * c = a * c + b * c
private def eMulDistribR : KThmEntry :=
  let goal := KFm.eq tyN1 (.mul (.add (.var 0) (.var 1)) (.var 2)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
  let phi := KFm.eq tyN1 (.mul (.add (.var 0) (.var 2)) (.var 3)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 3)))
  let pBase :=
    let p1 := congMulL (.add ktmZeroN1 (.var 1)) (.var 2) (KProof.ax (.n1AddZero (.var 1)))
    let p2 := mkEqSym tyN1 (.add ktmZeroN1 (.mul (.var 1) (.var 2))) (KProof.ax (.n1AddZero (.mul (.var 1) (.var 2))))
    let p3 := congAddL ktmZeroN1 (.mul (.var 1) (.var 2)) (mkEqSym tyN1 (.mul ktmZeroN1 (.var 2)) (KProof.ax (.n1MulZero (.var 2))))
    eqTrans3 tyN1 (.mul (.add ktmZeroN1 (.var 1)) (.var 2)) (.mul (.var 1) (.var 2)) (.add ktmZeroN1 (.mul (.var 1) (.var 2))) p1 p2 p3
  let pSucc :=
    let p1 := congMulL (.add (ktmSucc (.var 0)) (.var 2)) (.var 3) (KProof.ax (.n1AddSucc (.var 0) (.var 2)))
    let p2 := KProof.ax (.n1MulSucc (.add (.var 0) (.var 2)) (.var 3))
    let p3 := congAddR (.var 3) (.mul (.add (.var 0) (.var 2)) (.var 3)) (.hyp 0)
    let p4 := mkEqSym tyN1 (.add (.add (.var 3) (.mul (.var 0) (.var 3))) (.mul (.var 2) (.var 3)))
      (.lemma 3 [.var 3, .mul (.var 0) (.var 3), .mul (.var 2) (.var 3)])
    let p5 := congAddL (.add (.var 3) (.mul (.var 0) (.var 3))) (.mul (.var 2) (.var 3))
      (mkEqSym tyN1 (.mul (ktmSucc (.var 0)) (.var 3)) (KProof.ax (.n1MulSucc (.var 0) (.var 3))))
    eqTrans5 tyN1
      (.mul (.add (ktmSucc (.var 0)) (.var 2)) (.var 3))
      (.mul (ktmSucc (.add (.var 0) (.var 2))) (.var 3))
      (.add (.var 3) (.mul (.add (.var 0) (.var 2)) (.var 3)))
      (.add (.var 3) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 3))))
      (.add (.add (.var 3) (.mul (.var 0) (.var 3))) (.mul (.var 2) (.var 3)))
      p1 p2 p3 p4 p5
  ⟨[tyN1, tyN1, tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 5: x ≤ S x
private def eLeSucc : KThmEntry :=
  let goal := KFm.sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0))
  let xSubRefl := unwrapP (mkSubReflOfTy tyN1 (.var 0))
  let s3r := KProof.ax (.s3R .one (.var 0) (.var 0))
  let xSubInr := s3r.andE2.impE (KProof.orI2 .bot xSubRefl)
  let s4 := KProof.ax (.s4 fN1 (.var 0) (.inr .one tyN1 (.var 0)))
  let prf := s4.andE2.impE (KProof.orI2 (KFm.eq tyN1 (.var 0) (ktmSucc (.var 0))) xSubInr)
  ⟨[tyN1], goal, some Footprint.muIPV, prf⟩

-- Entry 6: 0 ≤ x
private def eLeZero : KThmEntry :=
  let goal := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := unwrapP (mkSubReflOfTy tyN1 ktmZeroN1)
  let pSucc :=
    let leS := KProof.lemma 5 [.var 0]
    (KProof.ax (.s5Trans ktmZeroN1 (.var 0) (ktmSucc (.var 0)))).impE (KProof.andI (.hyp 0) leS)
  ⟨[tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 7: x ≤ y + x
private def eLeAddL : KThmEntry :=
  let goal := KFm.sub tyN1 tyN1 (.var 1) (.add (.var 0) (.var 1))
  let phi := KFm.sub tyN1 tyN1 (.var 2) (.add (.var 0) (.var 2))
  let pBase :=
    let subRefl := unwrapP (mkSubReflOfTy tyN1 (.var 1))
    let eq := mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (KProof.ax (.n1AddZero (.var 1)))
    KProof.eqE (KFm.sub tyN1 tyN1 (.var 2) (.var 0)) eq subRefl
  let pSucc :=
    let leS := KProof.lemma 5 [.add (.var 0) (.var 2)]
    let xLeSkx := (KProof.ax (.s5Trans (.var 2) (.add (.var 0) (.var 2)) (ktmSucc (.add (.var 0) (.var 2))))).impE (KProof.andI (.hyp 0) leS)
    let eq := mkEqSym tyN1 (.add (ktmSucc (.var 0)) (.var 2)) (KProof.ax (.n1AddSucc (.var 0) (.var 2)))
    KProof.eqE (KFm.sub tyN1 tyN1 (.var 3) (.var 0)) eq xLeSkx
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 0) phi pBase pSucc)⟩

-- Entry 8: k * c ≤ b → iter fN1 tyN1 k (rep_add_step c) b = k * c
-- ctx = [tyN1 (c=v0), tyN1 (b=v1), tyN1 (k=v2)]
private def eIterEqMul : KThmEntry :=
  let it0 := KTm.iter fN1 tyN1 (.var 2) (rep_add_step (.var 0)) (.var 1)
  let goal := KFm.imp (.sub tyN1 tyN1 (.mul (.var 2) (.var 0)) (.var 1)) (.eq tyN1 it0 (.mul (.var 2) (.var 0)))
  let phi :=
    let itJ := KTm.iter fN1 tyN1 (.var 0) (rep_add_step (.var 1)) (.var 2)
    KFm.imp (.sub tyN1 tyN1 (.mul (.var 0) (.var 1)) (.var 2)) (.eq tyN1 itJ (.mul (.var 0) (.var 1)))
  let pBase :=
    let u0 := KTm.inl .one tyN1 .unit
    let step0 := rep_add_step (.var 0)
    let br0 := KTm.iter fN1 tyN1 (.var 0) (rep_add_step (.var 1)) (.var 2)
    let m0 := KTm.map fN1 [tyN1] u0 [br0]
    let rhs0 := KTm.case m0 ktmZeroN1 (.add (.var 0) (.var 1))
    let pMapL := KProof.ax (.d5SumL .one (.var 0) [tyN1] [br0] .unit)
    let pOne := congSumInl .one tyN1 (.map .one [tyN1] .unit [br0]) (KProof.ax (.d5One [tyN1] [br0]))
    let pM0Eq := mkEqTrans (Ty.sum .one tyN1) m0 pMapL pOne
    let pRhsCase := mkCong tyN1 (.case (.var 0) ktmZeroN1 (.add (.var 0) (.var 2))) m0 pM0Eq
    let pBeta := KProof.ax (.d3BetaL tyN1 .unit ktmZeroN1 (.add (.var 0) (.var 1)))
    let pRhs0 := mkEqTrans tyN1 rhs0 pRhsCase pBeta
    let pNorm0 := (KProof.ax (.s5NormMono ktmZeroN1 (.var 1))).impE (KProof.lemma 6 [.var 1])
    let pNormRhs := KProof.eqE (KFm.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 2))) (mkEqSym tyN1 rhs0 pRhs0) pNorm0
    let pI1 := (KProof.ax (.i1 fN1 tyN1 u0 step0 (.var 1))).impE pNormRhs
    let pMul0 := mkEqSym tyN1 (.mul ktmZeroN1 (.var 0)) (KProof.ax (.n1MulZero (.var 0)))
    let itZero := KTm.iter fN1 tyN1 ktmZeroN1 step0 (.var 1)
    let body := eqTrans3 tyN1 itZero rhs0 ktmZeroN1 pI1 pRhs0 pMul0
    KProof.impI (.sub tyN1 tyN1 (.mul ktmZeroN1 (.var 0)) (.var 1)) body
  let pSucc :=
    -- ctx = [tyN1 (j=v0), tyN1 (c=v1), tyN1 (b=v2), tyN1 (k=v3)]
    -- Hyp 0 (after impI): (S j) * c ≤ b
    -- Hyp 1 (after impI): (j * c ≤ b) → (it j = j * c)
    let itJ := KTm.iter fN1 tyN1 (.var 0) (rep_add_step (.var 1)) (.var 2)
    let pMulSucc := KProof.ax (.n1MulSucc (.var 0) (.var 1))
    let pJcLeSum := KProof.lemma 7 [.var 1, .mul (.var 0) (.var 1)]
    let pJcLeSjc := KProof.eqE (KFm.sub tyN1 tyN1 (.mul (.var 1) (.var 2)) (.var 0))
      (mkEqSym tyN1 (.mul (ktmSucc (.var 0)) (.var 1)) pMulSucc) pJcLeSum
    let pJcLeB := (KProof.ax (.s5Trans (.mul (.var 0) (.var 1)) (.mul (ktmSucc (.var 0)) (.var 1)) (.var 2))).impE
      (KProof.andI pJcLeSjc (KProof.hyp 0))
    let pIH := (KProof.hyp 1).impE pJcLeB
    let uS := KTm.inr .one tyN1 (.var 0)
    let stepS := rep_add_step (.var 1)
    let brS := KTm.iter fN1 tyN1 (.var 0) (rep_add_step (.var 2)) (.var 3)
    let mS := KTm.map fN1 [tyN1] uS [brS]
    let rhsS := KTm.case mS ktmZeroN1 (.add (.var 0) (.var 2))
    let pMapR := KProof.ax (.d5SumR .one (.var 0) [tyN1] [brS] (.var 0))
    let pVar := congSumInr .one tyN1 (.map (.var 0) [tyN1] (.var 0) [brS]) (KProof.ax (.d5Var [tyN1] [brS] 0 (.var 0)))
    let pMSEq := mkEqTrans (Ty.sum .one tyN1) mS pMapR pVar
    let pRhsCase := mkCong tyN1 (.case (.var 0) ktmZeroN1 (.add (.var 0) (.var 3))) mS pMSEq
    let pBeta := KProof.ax (.d3BetaR .one itJ ktmZeroN1 (.add (.var 0) (.var 2)))
    let pAddL := congAddL itJ (.var 1) pIH
    let pComm := KProof.lemma 2 [.mul (.var 0) (.var 1), .var 1]
    let pMulS := mkEqSym tyN1 (.mul (ktmSucc (.var 0)) (.var 1)) pMulSucc
    let pRhsS := eqTrans5 tyN1
      rhsS
      (.case (.inr .one tyN1 itJ) ktmZeroN1 (.add (.var 0) (.var 2)))
      (.add itJ (.var 1))
      (.add (.mul (.var 0) (.var 1)) (.var 1))
      (.add (.var 1) (.mul (.var 0) (.var 1)))
      pRhsCase pBeta pAddL pComm pMulS
    let pNormSjc := (KProof.ax (.s5NormMono (.mul (ktmSucc (.var 0)) (.var 1)) (.var 2))).impE (KProof.hyp 0)
    let pNormRhs := KProof.eqE (KFm.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 3))) (mkEqSym tyN1 rhsS pRhsS) pNormSjc
    let pI1 := (KProof.ax (.i1 fN1 tyN1 uS stepS (.var 2))).impE pNormRhs
    let itS := KTm.iter fN1 tyN1 (ktmSucc (.var 0)) stepS (.var 2)
    let body := mkEqTrans tyN1 itS pI1 pRhsS
    KProof.impI (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (.var 1)) (.var 2)) body
  ⟨[tyN1, tyN1, tyN1], goal, some Footprint.muIPV, unwrapP (mkN1Ind (.var 2) phi pBase pSucc)⟩

-- Entry 9: rep_add c n = n * c
private def eRepAddEqMul : KThmEntry :=
  let goal := KFm.eq tyN1 (rep_add (.var 0) (.var 1)) (.mul (.var 1) (.var 0))
  let subRefl := unwrapP (mkSubReflOfTy tyN1 (.mul (.var 1) (.var 0)))
  let prf := (KProof.lemma 8 [.var 0, .mul (.var 1) (.var 0), .var 1]).impE subRefl
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, prf⟩

-- Entry 10: rep_add c 0 = 0
private def eRepAddZero : KThmEntry :=
  let goal := KFm.eq tyN1 (rep_add (.var 0) ktmZeroN1) ktmZeroN1
  let p1 := KProof.lemma 9 [.var 0, ktmZeroN1]
  let p2 := KProof.ax (.n1MulZero (.var 0))
  ⟨[tyN1], goal, some Footprint.muIPV, mkEqTrans tyN1 (rep_add (.var 0) ktmZeroN1) p1 p2⟩

-- Entry 11: rep_add c (S n) = rep_add c n + c
private def eRepAddSucc : KThmEntry :=
  let goal := KFm.eq tyN1 (rep_add (.var 0) (ktmSucc (.var 1))) (.add (rep_add (.var 0) (.var 1)) (.var 0))
  let p1 := KProof.lemma 9 [.var 0, ktmSucc (.var 1)]
  let p2 := KProof.ax (.n1MulSucc (.var 1) (.var 0))
  let p3 := KProof.lemma 2 [.var 0, .mul (.var 1) (.var 0)]
  let p4 := congAddL (.mul (.var 1) (.var 0)) (.var 0) (mkEqSym tyN1 (rep_add (.var 0) (.var 1)) (KProof.lemma 9 [.var 0, .var 1]))
  let prf := eqTrans4 tyN1
    (rep_add (.var 0) (ktmSucc (.var 1)))
    (.mul (ktmSucc (.var 1)) (.var 0))
    (.add (.var 0) (.mul (.var 1) (.var 0)))
    (.add (.mul (.var 1) (.var 0)) (.var 0))
    p1 p2 p3 p4
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, prf⟩

-- Entry 12: rep_add c (a + b) = rep_add c a + rep_add c b
private def eRepAddHom : KThmEntry :=
  let goal := KFm.eq tyN1 (rep_add (.var 0) (.add (.var 1) (.var 2))) (.add (rep_add (.var 0) (.var 1)) (rep_add (.var 0) (.var 2)))
  let p1 := KProof.lemma 9 [.var 0, .add (.var 1) (.var 2)]
  let p2 := KProof.lemma 4 [.var 1, .var 2, .var 0]
  let p3 := congAddL (.mul (.var 1) (.var 0)) (.mul (.var 2) (.var 0))
    (mkEqSym tyN1 (rep_add (.var 0) (.var 1)) (KProof.lemma 9 [.var 0, .var 1]))
  let p4 := congAddR (rep_add (.var 0) (.var 1)) (.mul (.var 2) (.var 0))
    (mkEqSym tyN1 (rep_add (.var 0) (.var 2)) (KProof.lemma 9 [.var 0, .var 2]))
  let prf := eqTrans4 tyN1
    (rep_add (.var 0) (.add (.var 1) (.var 2)))
    (.mul (.add (.var 1) (.var 2)) (.var 0))
    (.add (.mul (.var 1) (.var 0)) (.mul (.var 2) (.var 0)))
    (.add (rep_add (.var 0) (.var 1)) (.mul (.var 2) (.var 0)))
    p1 p2 p3 p4
  ⟨[tyN1, tyN1, tyN1], goal, some Footprint.muIPV, prf⟩

private def repAddModule : List KThmEntry :=
  [ eAddZeroR, eAddSuccR, eAddComm, eAddAssoc, eMulDistribR
  , eLeSucc, eLeZero, eLeAddL, eIterEqMul
  , eRepAddEqMul, eRepAddZero, eRepAddSucc, eRepAddHom ]

private theorem repAddModuleValid : ModuleValid repAddModule :=
  checkModule_sound repAddModule (by rfl)

theorem rep_add_eq_mul :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1 (rep_add (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) :=
  repAddModuleValid.2.2.2.2.2.2.2.2.2.1.2.2

theorem rep_add_zero :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (rep_add (.var 0) ktmZeroN1) ktmZeroN1) :=
  repAddModuleValid.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem rep_add_succ :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1 (rep_add (.var 0) (ktmSucc (.var 1))) (.add (rep_add (.var 0) (.var 1)) (.var 0))) :=
  repAddModuleValid.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem rep_add_hom :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.eq tyN1 (rep_add (.var 0) (.add (.var 1) (.var 2))) (.add (rep_add (.var 0) (.var 1)) (rep_add (.var 0) (.var 2)))) :=
  repAddModuleValid.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
