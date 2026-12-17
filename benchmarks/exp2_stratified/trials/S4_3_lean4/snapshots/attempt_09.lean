import MuPVLean
open MuPVLean

private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))

theorem zero_sq_le : NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0)) :=
  let e : KThmEntry :=
    { ctx := [tyN1]
    , goal := (KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)).imp (KFm.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0))
    , budget := some Footprint.muIPV
    , proof := KProof.impI (KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0))
        (KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (.var 1))
          (mkEqSym tyN1 (.mul ktmZeroN1 ktmZeroN1) (KProof.ax (.n1MulZero ktmZeroN1)))
          (KProof.hyp 0)) }
  NDPrv.impE (checkSingle_sound e Footprint.muIPV rfl (by rfl)) n1_le_zero rfl

private def prfLeSucc (t : KTm) : KProof :=
  let s3rAx := KProof.ax (KAxiom.s3R Ty.one t t)
  let reflT := (mkSubReflOfTy tyN1 t).getD KProof.topI
  let tSubInr := s3rAx.andE2.impE (KProof.orI2 KFm.bot reflT)
  let s4Ax := KProof.ax (KAxiom.s4 fN1 t (KTm.inr Ty.one tyN1 t))
  s4Ax.andE2.impE (KProof.orI2 (KFm.eq tyN1 t (ktmSucc t)) tSubInr)

private def rwSubL (s t rhs : KTm) (heq : KProof) (hp : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift rhs)) heq hp

private def rwSubR (lhs s t : KTm) (heq : KProof) (hp : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (ktmShift lhs) (KTm.var 0)) heq hp

private def close1 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 phi) :=
  NDPrv.forallI (by rfl) p

private def close2 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1, tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 (KFm.forall_ tyN1 phi)) :=
  NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) p)

private def close3 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1, tyN1, tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 phi))) :=
  NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) p))

private def close4 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1, tyN1, tyN1, tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 phi)))) :=
  NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) p)))

private def weak1 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1] [] phi :=
  NDPrv.erasedEq heq (NDPrv.weak (by rfl) h)

private def weak2 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq1 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq2 : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1, tyN1] [] phi :=
  NDPrv.erasedEq heq2 (NDPrv.weak (by rfl) (weak1 h heq1))

private def weak3 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq1 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq2 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq3 : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] phi :=
  NDPrv.erasedEq heq3 (NDPrv.weak (by rfl) (weak2 h heq1 heq2))

private def weak4 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq1 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq2 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq3 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq4 : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1, tyN1] [] phi :=
  NDPrv.erasedEq heq4 (NDPrv.weak (by rfl) (weak3 h heq1 heq2 heq3))

-- Basic closed facts from MuPVLean.Basic
private def fmLeZero : KFm := KFm.forall_ tyN1 (KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0))
private def ndLeZero : NDPrv Footprint.muIPV [] [] fmLeZero := close1 n1_le_zero

private def fmSuccLeMono : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    ((KFm.sub tyN1 tyN1 (.var 0) (.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))))
private def ndSuccLeMono : NDPrv Footprint.muIPV [] [] fmSuccLeMono := close2 n1_succ_le_mono

private def fmAddZeroR : KFm := KFm.forall_ tyN1 (KFm.eq tyN1 ((.var 0).add ktmZeroN1) (.var 0))
private def ndAddZeroR : NDPrv Footprint.muIPV [] [] fmAddZeroR := close1 n1_add_zero_r

private def fmAddSuccR : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    (KFm.eq tyN1 ((.var 0).add (ktmSucc (.var 1))) (ktmSucc ((.var 0).add (.var 1)))))
private def ndAddSuccR : NDPrv Footprint.muIPV [] [] fmAddSuccR := close2 n1_add_succ_r

private def fmAddComm : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.eq tyN1 ((.var 0).add (.var 1)) ((.var 1).add (.var 0))))
private def ndAddComm : NDPrv Footprint.muIPV [] [] fmAddComm := close2 n1_add_comm

private def fmBasicPack : KFm :=
  fmLeZero.and (fmSuccLeMono.and (fmAddZeroR.and (fmAddSuccR.and fmAddComm)))

private def ndBasicPack : NDPrv Footprint.muIPV [] [] fmBasicPack :=
  NDPrv.andI ndLeZero (NDPrv.andI ndSuccLeMono (NDPrv.andI ndAddZeroR (NDPrv.andI ndAddSuccR ndAddComm)))

private def pLeZero (h : KProof) : KProof := h.andE1
private def pSuccLeMono (h : KProof) : KProof := h.andE2.andE1
private def pAddZeroR (h : KProof) : KProof := h.andE2.andE2.andE1
private def pAddSuccR (h : KProof) : KProof := h.andE2.andE2.andE2.andE1
private def pAddComm (h : KProof) : KProof := h.andE2.andE2.andE2.andE2

-- Lemma 1: not_succ_le_zero
private def fmNotSuccLeZeroBody : KFm := kfmNot (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) ktmZeroN1)
private def fmNotSuccLeZero : KFm := KFm.forall_ tyN1 fmNotSuccLeZeroBody

private def notSuccLeZeroEntry : KThmEntry :=
  let a := KTm.var 0
  let unf := unfoldMu fN1
  let outEq := mkCong unf (KTm.out (.var 0)) (ktmSucc a) (KProof.hyp 0)
  let bSa := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 a))
  let bZ := KProof.ax (KAxiom.d4Beta fN1 (KTm.inl Ty.one tyN1 KTm.unit))
  let inlEq0Out := mkEqSym unf ktmZeroN1.out bZ
  let zOutEqSaOut := mkEqSym unf (ktmSucc a).out outEq
  let inlEqInr := mkEqTrans unf (KTm.inl Ty.one tyN1 KTm.unit) inlEq0Out (mkEqTrans unf ktmZeroN1.out zOutEqSaOut bSa)
  let brEq := (KProof.ax (KAxiom.d3Disj KTm.unit a)).impE inlEqInr
  let s3l := KProof.ax (KAxiom.s3L tyN1 (ktmSucc a) KTm.unit)
  let brSub := KProof.orE (s3l.andE1.impE (KProof.hyp 0)) (KProof.hyp 0)
    ((KProof.ax (KAxiom.s1 (ktmSucc a))).andE1.impE (KProof.hyp 0))
  let s4 := KProof.ax (KAxiom.s4 fN1 (ktmSucc a) (KTm.inl Ty.one tyN1 KTm.unit))
  { ctx := [tyN1]
  , goal := fmNotSuccLeZeroBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI (KFm.sub tyN1 tyN1 (ktmSucc a) ktmZeroN1)
      (KProof.orE (s4.andE1.impE (KProof.hyp 0)) brEq brSub) }

private def ndNotSuccLeZero : NDPrv Footprint.muIPV [] [] fmNotSuccLeZero :=
  close1 (checkSingle_sound notSuccLeZeroEntry Footprint.muIPV rfl (by rfl))

-- Lemma 2: succ_le_inv
private def fmSuccLeInvBody : KFm :=
  (KFm.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))).imp (KFm.sub tyN1 tyN1 (.var 0) (.var 1))
private def fmSuccLeInv : KFm := KFm.forall_ tyN1 (KFm.forall_ tyN1 fmSuccLeInvBody)

private def succLeInvEntry : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let unf := unfoldMu fN1
  let outEq := mkCong unf (KTm.out (.var 0)) (ktmSucc a) (KProof.hyp 0)
  let bSa := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 a))
  let bSb := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 b))
  let inrA := KTm.inr Ty.one tyN1 a
  let inrB := KTm.inr Ty.one tyN1 b
  let inrEq := mkEqTrans unf inrA (mkEqSym unf (ktmSucc a).out bSa) (mkEqTrans unf (ktmSucc a).out outEq bSb)
  let caseEq := mkCong tyN1 (KTm.case (.var 0) ktmZeroN1 (.var 0)) inrA inrEq
  let betaA := KProof.ax (KAxiom.d3BetaR Ty.one a ktmZeroN1 (.var 0))
  let betaB := KProof.ax (KAxiom.d3BetaR Ty.one b ktmZeroN1 (.var 0))
  let aEqB := mkEqTrans tyN1 a (mkEqSym tyN1 (inrA.case ktmZeroN1 (.var 0)) betaA)
    (mkEqTrans tyN1 (inrA.case ktmZeroN1 (.var 0)) caseEq betaB)
  let reflA := (mkSubReflOfTy tyN1 a).getD KProof.topI
  let brEq := rwSubR a a b aEqB reflA
  let s3r := KProof.ax (KAxiom.s3R Ty.one (ktmSucc a) b)
  let brSub := KProof.orE (s3r.andE1.impE (KProof.hyp 0))
    (KProof.botE (KFm.sub tyN1 tyN1 a b) (KProof.hyp 0))
    ((KProof.ax (KAxiom.s5Trans a (ktmSucc a) b)).impE (KProof.andI (prfLeSucc a) (KProof.hyp 0)))
  let s4 := KProof.ax (KAxiom.s4 fN1 (ktmSucc a) inrB)
  { ctx := [tyN1, tyN1]
  , goal := fmSuccLeInvBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI (KFm.sub tyN1 tyN1 (ktmSucc a) (ktmSucc b))
      (KProof.orE (s4.andE1.impE (KProof.hyp 0)) brEq brSub) }

private def ndSuccLeInv : NDPrv Footprint.muIPV [] [] fmSuccLeInv :=
  close2 (checkSingle_sound succLeInvEntry Footprint.muIPV rfl (by rfl))

-- Lemma 3: le_add_r
private def fmLeAddRBody : KFm := KFm.sub tyN1 tyN1 (.var 0) ((.var 0).add (.var 1))
private def fmLeAddR : KFm := KFm.forall_ tyN1 (KFm.forall_ tyN1 fmLeAddRBody)

private def leAddREntry : KThmEntry :=
  let a0 := KTm.var 0
  let reflA0 := (mkSubReflOfTy tyN1 a0).getD KProof.topI
  let addZ := (pAddZeroR (KProof.hyp 0)).forallE a0
  let pBase := rwSubR a0 a0 (a0.add ktmZeroN1) (mkEqSym tyN1 (a0.add ktmZeroN1) addZ) reflA0
  let m := KTm.var 0
  let a1 := KTm.var 1
  let succ := prfLeSucc (a1.add m)
  let leSm := (KProof.ax (KAxiom.s5Trans a1 (a1.add m) (ktmSucc (a1.add m)))).impE (KProof.andI (KProof.hyp 0) succ)
  let addS := ((pAddSuccR (KProof.hyp 1)).forallE m).forallE a1
  let pStep := rwSubR a1 (ktmSucc (a1.add m)) (a1.add (ktmSucc m)) (mkEqSym tyN1 (a1.add (ktmSucc m)) addS) leSm
  let phi := KFm.sub tyN1 tyN1 (.var 1) ((.var 1).add (.var 0))
  let indPrf := (mkN1Ind (.var 1) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1, tyN1]
  , goal := fmBasicPack.imp fmLeAddRBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmBasicPack indPrf }

private def ndLeAddR : NDPrv Footprint.muIPV [] [] fmLeAddR :=
  close2 (NDPrv.impE (checkSingle_sound leAddREntry Footprint.muIPV rfl (by rfl)) (weak2 ndBasicPack) rfl)

-- Lemma 4: self_le_sq
private def fmSelfLeSqBody : KFm := KFm.sub tyN1 tyN1 (.var 0) ((.var 0).mul (.var 0))
private def fmSelfLeSq : KFm := KFm.forall_ tyN1 fmSelfLeSqBody

private def selfLeSqEntry : KThmEntry :=
  let refl0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD KProof.topI
  let mul0 := KProof.ax (KAxiom.n1MulZero ktmZeroN1)
  let pBase := rwSubR ktmZeroN1 ktmZeroN1 (ktmZeroN1.mul ktmZeroN1) (mkEqSym tyN1 (ktmZeroN1.mul ktmZeroN1) mul0) refl0
  let m := KTm.var 0
  let sm := ktmSucc m
  let leAdd := ((KProof.hyp 1).forallE (m.mul sm)).forallE sm
  let mulS := KProof.ax (KAxiom.n1MulSucc m sm)
  let pStep := rwSubR sm (sm.add (m.mul sm)) (sm.mul sm) (mkEqSym tyN1 (sm.mul sm) mulS) leAdd
  let phi := KFm.sub tyN1 tyN1 (.var 0) ((.var 0).mul (.var 0))
  let indPrf := (mkN1Ind (.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1]
  , goal := fmLeAddR.imp fmSelfLeSqBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmLeAddR indPrf }

private def ndSelfLeSq : NDPrv Footprint.muIPV [] [] fmSelfLeSq :=
  close1 (NDPrv.impE (checkSingle_sound selfLeSqEntry Footprint.muIPV rfl (by rfl)) (weak1 ndLeAddR) rfl)

-- Lemma 5: add_le_mono_r
private def fmAddLeMonoRBody : KFm :=
  (KFm.sub tyN1 tyN1 (.var 1) (.var 2)).imp (KFm.sub tyN1 tyN1 ((.var 0).add (.var 1)) ((.var 0).add (.var 2)))
private def fmAddLeMonoR : KFm := KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 fmAddLeMonoRBody))

private def addLeMonoREntry : KThmEntry :=
  let b0 := KTm.var 1
  let c0 := KTm.var 2
  let zAddB := KProof.ax (KAxiom.n1AddZero b0)
  let zAddC := KProof.ax (KAxiom.n1AddZero c0)
  let pBase := KProof.impI (KFm.sub tyN1 tyN1 b0 c0)
    (rwSubR (ktmZeroN1.add b0) c0 (ktmZeroN1.add c0) (mkEqSym tyN1 (ktmZeroN1.add c0) zAddC)
      (rwSubL b0 (ktmZeroN1.add b0) c0 (mkEqSym tyN1 (ktmZeroN1.add b0) zAddB) (KProof.hyp 0)))
  let m := KTm.var 0
  let b1 := KTm.var 2
  let c1 := KTm.var 3
  let ih := (KProof.hyp 1).impE (KProof.hyp 0)
  let mono := (((pSuccLeMono (KProof.hyp 2)).forallE (m.add c1)).forallE (m.add b1)).impE ih
  let addL := KProof.ax (KAxiom.n1AddSucc m b1)
  let addR := KProof.ax (KAxiom.n1AddSucc m c1)
  let pStep := KProof.impI (KFm.sub tyN1 tyN1 b1 c1)
    (rwSubR ((ktmSucc m).add b1) (ktmSucc (m.add c1)) ((ktmSucc m).add c1) (mkEqSym tyN1 ((ktmSucc m).add c1) addR)
      (rwSubL (ktmSucc (m.add b1)) ((ktmSucc m).add b1) (ktmSucc (m.add c1)) (mkEqSym tyN1 ((ktmSucc m).add b1) addL) mono))
  let phi := (KFm.sub tyN1 tyN1 (.var 2) (.var 3)).imp (KFm.sub tyN1 tyN1 ((.var 0).add (.var 2)) ((.var 0).add (.var 3)))
  let indPrf := (mkN1Ind (.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1, tyN1, tyN1]
  , goal := fmBasicPack.imp fmAddLeMonoRBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmBasicPack indPrf }

private def ndAddLeMonoR : NDPrv Footprint.muIPV [] [] fmAddLeMonoR :=
  close3 (NDPrv.impE (checkSingle_sound addLeMonoREntry Footprint.muIPV rfl (by rfl)) (weak3 ndBasicPack) rfl)

-- Lemma 6: add_le_mono
private def fmAddLeMonoBody : KFm :=
  ((KFm.sub tyN1 tyN1 (.var 0) (.var 1)).and (KFm.sub tyN1 tyN1 (.var 2) (.var 3))).imp
    (KFm.sub tyN1 tyN1 ((.var 0).add (.var 2)) ((.var 1).add (.var 3)))
private def fmAddLeMono : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 fmAddLeMonoBody)))

private def addLeMonoEntry : KThmEntry :=
  let a1 := KTm.var 0
  let a2 := KTm.var 1
  let b1 := KTm.var 2
  let b2 := KTm.var 3
  let hBasic := (KProof.hyp 1).andE1
  let hMonoR := (KProof.hyp 1).andE2
  let hA := (KProof.hyp 0).andE1
  let hB := (KProof.hyp 0).andE2
  let b1A1LeB1A2 := (((hMonoR.forallE a2).forallE a1).forallE b1).impE hA
  let comm1 := ((pAddComm hBasic).forallE a1).forallE b1
  let comm2 := ((pAddComm hBasic).forallE a2).forallE b1
  let a1B1LeA2B1 := rwSubR (a1.add b1) (b1.add a2) (a2.add b1) comm2
    (rwSubL (b1.add a1) (a1.add b1) (b1.add a2) comm1 b1A1LeB1A2)
  let a2B1LeA2B2 := (((hMonoR.forallE b2).forallE b1).forallE a2).impE hB
  let res := (KProof.ax (KAxiom.s5Trans (a1.add b1) (a2.add b1) (a2.add b2))).impE (KProof.andI a1B1LeA2B1 a2B1LeA2B2)
  { ctx := [tyN1, tyN1, tyN1, tyN1]
  , goal := (fmBasicPack.and fmAddLeMonoR).imp fmAddLeMonoBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI (fmBasicPack.and fmAddLeMonoR)
      (KProof.impI ((KFm.sub tyN1 tyN1 a1 a2).and (KFm.sub tyN1 tyN1 b1 b2)) res) }

private def ndAddLeMono : NDPrv Footprint.muIPV [] [] fmAddLeMono :=
  close4 (NDPrv.impE (checkSingle_sound addLeMonoEntry Footprint.muIPV rfl (by rfl))
    (NDPrv.andI (weak4 ndBasicPack) (weak4 ndAddLeMonoR)) rfl)

-- Lemma 7: mul_le_succ_r
private def fmMulLeSuccRBody : KFm :=
  KFm.sub tyN1 tyN1 ((.var 0).mul (.var 1)) ((.var 0).mul (ktmSucc (.var 1)))
private def fmMulLeSuccR : KFm := KFm.forall_ tyN1 (KFm.forall_ tyN1 fmMulLeSuccRBody)

private def mulLeSuccREntry : KThmEntry :=
  let b0 := KTm.var 1
  let m0b := KProof.ax (KAxiom.n1MulZero b0)
  let m0sb := KProof.ax (KAxiom.n1MulZero (ktmSucc b0))
  let refl0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD KProof.topI
  let pBase := rwSubR (ktmZeroN1.mul b0) ktmZeroN1 (ktmZeroN1.mul (ktmSucc b0)) (mkEqSym tyN1 (ktmZeroN1.mul (ktmSucc b0)) m0sb)
    (rwSubL ktmZeroN1 (ktmZeroN1.mul b0) ktmZeroN1 (mkEqSym tyN1 (ktmZeroN1.mul b0) m0b) refl0)
  let m := KTm.var 0
  let b1 := KTm.var 2
  let bLeSb := prfLeSucc b1
  let sumLe := (((((KProof.hyp 1).forallE (m.mul (ktmSucc b1))).forallE (m.mul b1)).forallE (ktmSucc b1)).forallE b1).impE
    (KProof.andI bLeSb (KProof.hyp 0))
  let mulL := KProof.ax (KAxiom.n1MulSucc m b1)
  let mulR := KProof.ax (KAxiom.n1MulSucc m (ktmSucc b1))
  let pStep := rwSubR ((ktmSucc m).mul b1) ((ktmSucc b1).add (m.mul (ktmSucc b1))) ((ktmSucc m).mul (ktmSucc b1))
    (mkEqSym tyN1 ((ktmSucc m).mul (ktmSucc b1)) mulR)
    (rwSubL (b1.add (m.mul b1)) ((ktmSucc m).mul b1) ((ktmSucc b1).add (m.mul (ktmSucc b1)))
      (mkEqSym tyN1 ((ktmSucc m).mul b1) mulL) sumLe)
  let phi := KFm.sub tyN1 tyN1 ((.var 0).mul (.var 2)) ((.var 0).mul (ktmSucc (.var 2)))
  let indPrf := (mkN1Ind (.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1, tyN1]
  , goal := fmAddLeMono.imp fmMulLeSuccRBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmAddLeMono indPrf }

private def ndMulLeSuccR : NDPrv Footprint.muIPV [] [] fmMulLeSuccR :=
  close2 (NDPrv.impE (checkSingle_sound mulLeSuccREntry Footprint.muIPV rfl (by rfl)) (weak2 ndAddLeMono) rfl)

-- Lemma 8: succ_sq_lower
private def fmSuccSqLowerBody : KFm :=
  KFm.sub tyN1 tyN1 (ktmSucc ((.var 0).mul (.var 0))) ((ktmSucc (.var 0)).mul (ktmSucc (.var 0)))
private def fmSuccSqLower : KFm := KFm.forall_ tyN1 fmSuccSqLowerBody

private def succSqLowerEntry : KThmEntry :=
  let y := KTm.var 0
  let hBasic := (KProof.hyp 0).andE1
  let hAddMono := (KProof.hyp 0).andE2.andE1
  let hMulSucc := (KProof.hyp 0).andE2.andE2
  let zeroLeY := (pLeZero hBasic).forallE y
  let oneLeSy := (((pSuccLeMono hBasic).forallE y).forallE ktmZeroN1).impE zeroLeY
  let yyLeYSy := (hMulSucc.forallE y).forallE y
  let sumLe := ((((hAddMono.forallE (y.mul (ktmSucc y))).forallE (y.mul y)).forallE (ktmSucc y)).forallE (ktmSucc ktmZeroN1)).impE
    (KProof.andI oneLeSy yyLeYSy)
  let addSucc0 := KProof.ax (KAxiom.n1AddSucc ktmZeroN1 (y.mul y))
  let add0 := KProof.ax (KAxiom.n1AddZero (y.mul y))
  let congSucc := mkCong tyN1 (ktmSucc (.var 0)) (ktmZeroN1.add (y.mul y)) add0
  let lhsEq := mkEqTrans tyN1 ((ktmSucc ktmZeroN1).add (y.mul y)) addSucc0 congSucc
  let rhsEq := mkEqSym tyN1 ((ktmSucc y).mul (ktmSucc y)) (KProof.ax (KAxiom.n1MulSucc y (ktmSucc y)))
  let res := rwSubR (ktmSucc (y.mul y)) ((ktmSucc y).add (y.mul (ktmSucc y))) ((ktmSucc y).mul (ktmSucc y)) rhsEq
    (rwSubL ((ktmSucc ktmZeroN1).add (y.mul y)) (ktmSucc (y.mul y)) ((ktmSucc y).add (y.mul (ktmSucc y))) lhsEq sumLe)
  { ctx := [tyN1]
  , goal := (fmBasicPack.and (fmAddLeMono.and fmMulLeSuccR)).imp fmSuccSqLowerBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI (fmBasicPack.and (fmAddLeMono.and fmMulLeSuccR)) res }

private def ndSuccSqLower : NDPrv Footprint.muIPV [] [] fmSuccSqLower :=
  close1 (NDPrv.impE (checkSingle_sound succSqLowerEntry Footprint.muIPV rfl (by rfl))
    (NDPrv.andI (weak1 ndBasicPack) (NDPrv.andI (weak1 ndAddLeMono) (weak1 ndMulLeSuccR))) rfl)

-- Main theorem: isqrt_exists
private def fmStepPack : KFm :=
  fmNotSuccLeZero.and (fmSuccLeInv.and (fmSelfLeSq.and fmSuccSqLower))

private def ndStepPack : NDPrv Footprint.muIPV [] [] fmStepPack :=
  NDPrv.andI ndNotSuccLeZero (NDPrv.andI ndSuccLeInv (NDPrv.andI ndSelfLeSq ndSuccSqLower))

private def isqrtBody (m : KTm) : KFm :=
  (KFm.sub tyN1 tyN1 ((.var 0).mul (.var 0)) m).and
    (kfmNot (KFm.sub tyN1 tyN1 ((ktmSucc (.var 0)).mul (ktmSucc (.var 0))) m))

private def isqrtAt (m : KTm) : KFm :=
  kfmBExistsPrec tyN1 m (isqrtBody (ktmShift m))

private def isqrtEntry : KThmEntry :=
  -- Base: m = 0 (in [tyN1], Delta = [fmStepPack])
  let hPrec0 := (mkSubReflOfTy tyN1 ktmZeroN1.norm).getD KProof.topI
  let refl0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD KProof.topI
  let hSq0 := rwSubL ktmZeroN1 (ktmZeroN1.mul ktmZeroN1) ktmZeroN1
    (mkEqSym tyN1 (ktmZeroN1.mul ktmZeroN1) (KProof.ax (KAxiom.n1MulZero ktmZeroN1))) refl0
  let s0 := ktmSucc ktmZeroN1
  let mulS0 := KProof.ax (KAxiom.n1MulSucc ktmZeroN1 s0)
  let addS0 := KProof.ax (KAxiom.n1AddSucc ktmZeroN1 (ktmZeroN1.mul s0))
  let s0SqEq := mkEqTrans tyN1 (s0.mul s0) mulS0 addS0
  let notLe0 := ((KProof.hyp 0).andE1).forallE (ktmZeroN1.add (ktmZeroN1.mul s0))
  let hNot0 := KProof.impI (KFm.sub tyN1 tyN1 (s0.mul s0) ktmZeroN1)
    (notLe0.impE (rwSubL (s0.mul s0) (ktmSucc (ktmZeroN1.add (ktmZeroN1.mul s0))) ktmZeroN1 s0SqEq (KProof.hyp 0)))
  let body0 := (kfmPrec (.var 0) ktmZeroN1).and (isqrtBody ktmZeroN1)
  let pBase := KProof.existsI tyN1 body0 ktmZeroN1 (KProof.andI hPrec0 (KProof.andI hSq0 hNot0))

  -- Step body: in [tyN1, tyN1], k = .var 0, Delta = [isqrtAt k, fmStepPack]
  let k1 := KTm.var 0
  let goalStep := isqrtAt (ktmSucc k1)
  -- Inside existsE: [tyN1, tyN1, tyN1], x = .var 0, k = .var 1
  let x := KTm.var 0
  let k := KTm.var 1
  let sx := ktmSucc x
  let sk := ktmSucc k
  let cond := KFm.sub tyN1 tyN1 (sx.mul sx) sk
  let bodySk := (kfmPrec (.var 0) (ktmShift sk)).and (isqrtBody (ktmShift sk))
  -- Branch 1: cond holds (hyp 0 = cond, hyp 1 = ihTuple, hyp 2 = phi[k], hyp 3 = fmStepPack)
  let sxLeSq := ((KProof.hyp 3).andE2.andE2.andE1).forallE sx
  let sxLeSk := (KProof.ax (KAxiom.s5Trans sx (sx.mul sx) sk)).impE (KProof.andI sxLeSq (KProof.hyp 0))
  let hPrec1 := (KProof.ax (KAxiom.s5NormMono sx sk)).impE sxLeSk
  let hSq1 := KProof.hyp 0
  -- Inside impI for ~(S(sx)*S(sx) <= sk): hyp 0 = S(sx)*S(sx) <= sk, hyp 2 = ihTuple, hyp 4 = fmStepPack
  let low := ((KProof.hyp 4).andE2.andE2.andE2).forallE sx
  let succSqLeSk := (KProof.ax (KAxiom.s5Trans (ktmSucc (sx.mul sx)) ((ktmSucc sx).mul (ktmSucc sx)) sk)).impE
    (KProof.andI low (KProof.hyp 0))
  let sxSqLeK := (((KProof.hyp 4).andE2.andE1).forallE k).forallE (sx.mul sx) |>.impE succSqLeSk
  let hNot1 := KProof.impI (KFm.sub tyN1 tyN1 ((ktmSucc sx).mul (ktmSucc sx)) sk)
    (((KProof.hyp 2).andE2.andE2).impE sxSqLeK)
  let br1 := KProof.existsI tyN1 bodySk sx (KProof.andI hPrec1 (KProof.andI hSq1 hNot1))
  -- Branch 2: ~cond holds (hyp 0 = ~cond, hyp 1 = ihTuple, hyp 2 = phi[k], hyp 3 = fmStepPack)
  let kNormLeSkNorm := (KProof.ax (KAxiom.s5NormMono k sk)).impE (prfLeSucc k)
  let hPrec2 := (KProof.ax (KAxiom.s5Trans x.norm k.norm sk.norm)).impE
    (KProof.andI ((KProof.hyp 1).andE1) kNormLeSkNorm)
  let hSq2 := (KProof.ax (KAxiom.s5Trans (x.mul x) k sk)).impE
    (KProof.andI ((KProof.hyp 1).andE2.andE1) (prfLeSucc k))
  let hNot2 := KProof.hyp 0
  let br2 := KProof.existsI tyN1 bodySk x (KProof.andI hPrec2 (KProof.andI hSq2 hNot2))
  let exBody := KProof.orE (KProof.lem cond) br1 br2
  let pStep := KProof.existsE goalStep (KProof.hyp 0) exBody
  let phi := isqrtAt (.var 0)
  let indPrf := (mkN1Ind (.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1]
  , goal := fmStepPack.imp (isqrtAt (.var 0))
  , budget := some (Footprint.muSi2 1)
  , proof := KProof.impI fmStepPack indPrf }

theorem isqrt_exists : NDPrv (Footprint.muSi2 1) [tyN1] []
    (kfmBExistsPrec tyN1 (.var 0) (.and (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.var 1)) (kfmNot (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (ktmSucc (.var 0))) (.var 1))))) :=
  let h1 := checkSingle_sound isqrtEntry (Footprint.muSi2 1) rfl (by rfl)
  let h2 := NDPrv.fpMono (by rfl) (weak1 ndStepPack)
  NDPrv.impE h1 h2 rfl
