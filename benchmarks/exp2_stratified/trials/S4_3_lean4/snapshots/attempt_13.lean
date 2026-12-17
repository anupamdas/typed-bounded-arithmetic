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

private def rwSubL (_s _t rhs : KTm) (heq : KProof) (hp : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift rhs)) heq hp

private def rwSubR (lhs _s _t : KTm) (heq : KProof) (hp : KProof) : KProof :=
  KProof.eqE (KFm.sub tyN1 tyN1 (ktmShift lhs) (KTm.var 0)) heq hp

private theorem close1 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 phi) :=
  NDPrv.forallI (by rfl) p

private theorem close2 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1, tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 (KFm.forall_ tyN1 phi)) :=
  NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) p)

private theorem close3 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1, tyN1, tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 phi))) :=
  NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) p))

private theorem close4 {fp : Footprint} {phi : KFm} (p : NDPrv fp [tyN1, tyN1, tyN1, tyN1] [] phi) :
    NDPrv fp [] [] (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.forall_ tyN1 phi)))) :=
  NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) (NDPrv.forallI (by rfl) p)))

private theorem weak1 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1] [] phi :=
  NDPrv.erasedEq heq (NDPrv.weak (by rfl) h)

private theorem weak2 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq1 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq2 : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1, tyN1] [] phi :=
  NDPrv.erasedEq heq2 (NDPrv.weak (by rfl) (weak1 h heq1))

private theorem weak3 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq1 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq2 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq3 : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] phi :=
  NDPrv.erasedEq heq3 (NDPrv.weak (by rfl) (weak2 h heq1 heq2))

private theorem weak4 {phi : KFm} (h : NDPrv Footprint.muIPV [] [] phi)
    (heq1 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq2 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq3 : kfmEqErased (kfmShift phi) phi = true := by rfl)
    (heq4 : kfmEqErased (kfmShift phi) phi = true := by rfl) :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1, tyN1] [] phi :=
  NDPrv.erasedEq heq4 (NDPrv.weak (by rfl) (weak3 h heq1 heq2 heq3))

private def fmLeZero : KFm := KFm.forall_ tyN1 (KFm.sub tyN1 tyN1 ktmZeroN1 (KTm.var 0))
private theorem ndLeZero : NDPrv Footprint.muIPV [] [] fmLeZero := close1 n1_le_zero

private def fmSuccLeMono : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    ((KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).imp (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1)))))
private theorem ndSuccLeMono : NDPrv Footprint.muIPV [] [] fmSuccLeMono := close2 n1_succ_le_mono

private def fmAddZeroR : KFm := KFm.forall_ tyN1 (KFm.eq tyN1 ((KTm.var 0).add ktmZeroN1) (KTm.var 0))
private theorem ndAddZeroR : NDPrv Footprint.muIPV [] [] fmAddZeroR := close1 n1_add_zero_r

private def fmAddSuccR : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1
    (KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 1))) (ktmSucc ((KTm.var 0).add (KTm.var 1)))))
private theorem ndAddSuccR : NDPrv Footprint.muIPV [] [] fmAddSuccR := close2 n1_add_succ_r

private def fmAddComm : KFm :=
  KFm.forall_ tyN1 (KFm.forall_ tyN1 (KFm.eq tyN1 ((KTm.var 0).add (KTm.var 1)) ((KTm.var 1).add (KTm.var 0))))
private theorem ndAddComm : NDPrv Footprint.muIPV [] [] fmAddComm := close2 n1_add_comm

private def fmBasicPack : KFm :=
  fmLeZero.and (fmSuccLeMono.and (fmAddZeroR.and (fmAddSuccR.and fmAddComm)))

private theorem ndBasicPack : NDPrv Footprint.muIPV [] [] fmBasicPack :=
  NDPrv.andI ndLeZero (NDPrv.andI ndSuccLeMono (NDPrv.andI ndAddZeroR (NDPrv.andI ndAddSuccR ndAddComm)))

private def pLeZero (h : KProof) : KProof := h.andE1
private def pSuccLeMono (h : KProof) : KProof := h.andE2.andE1
private def pAddZeroR (h : KProof) : KProof := h.andE2.andE2.andE1
private def pAddSuccR (h : KProof) : KProof := h.andE2.andE2.andE2.andE1
private def pAddComm (h : KProof) : KProof := h.andE2.andE2.andE2.andE2

private def fmNotSuccLeZeroBody : KFm := kfmNot (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) ktmZeroN1)
private def fmNotSuccLeZero : KFm := KFm.forall_ tyN1 fmNotSuccLeZeroBody

private def notSuccLeZeroEntry : KThmEntry :=
  let a := KTm.var 0
  let unf := unfoldMu fN1
  let outEq := mkCong unf (KTm.out (KTm.var 0)) (ktmSucc a) (KProof.hyp 0)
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

private theorem ndNotSuccLeZero : NDPrv Footprint.muIPV [] [] fmNotSuccLeZero :=
  close1 (checkSingle_sound notSuccLeZeroEntry Footprint.muIPV rfl (by rfl))

private def fmSuccLeInvBody : KFm :=
  (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 0)) (ktmSucc (KTm.var 1))).imp (KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1))
private def fmSuccLeInv : KFm := KFm.forall_ tyN1 (KFm.forall_ tyN1 fmSuccLeInvBody)

private def succLeInvEntry : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let unf := unfoldMu fN1
  let outEq := mkCong unf (KTm.out (KTm.var 0)) (ktmSucc a) (KProof.hyp 0)
  let bSa := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 a))
  let bSb := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 b))
  let inrA := KTm.inr Ty.one tyN1 a
  let inrB := KTm.inr Ty.one tyN1 b
  let inrEq := mkEqTrans unf inrA (mkEqSym unf (ktmSucc a).out bSa) (mkEqTrans unf (ktmSucc a).out outEq bSb)
  let caseEq := mkCong tyN1 (KTm.case (KTm.var 0) ktmZeroN1 (KTm.var 0)) inrA inrEq
  let betaA := KProof.ax (KAxiom.d3BetaR Ty.one a ktmZeroN1 (KTm.var 0))
  let betaB := KProof.ax (KAxiom.d3BetaR Ty.one b ktmZeroN1 (KTm.var 0))
  let aEqB := mkEqTrans tyN1 a (mkEqSym tyN1 (inrA.case ktmZeroN1 (KTm.var 0)) betaA)
    (mkEqTrans tyN1 (inrA.case ktmZeroN1 (KTm.var 0)) caseEq betaB)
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

private theorem ndSuccLeInv : NDPrv Footprint.muIPV [] [] fmSuccLeInv :=
  close2 (checkSingle_sound succLeInvEntry Footprint.muIPV rfl (by rfl))

private def fmLeAddRBody : KFm := KFm.sub tyN1 tyN1 (KTm.var 0) ((KTm.var 0).add (KTm.var 1))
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
  let phi := KFm.sub tyN1 tyN1 (KTm.var 1) ((KTm.var 1).add (KTm.var 0))
  let indPrf := (mkN1Ind (KTm.var 1) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1, tyN1]
  , goal := fmBasicPack.imp fmLeAddRBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmBasicPack indPrf }

private theorem ndLeAddR : NDPrv Footprint.muIPV [] [] fmLeAddR :=
  close2 (NDPrv.impE (checkSingle_sound leAddREntry Footprint.muIPV rfl (by rfl)) (weak2 ndBasicPack) rfl)

private def fmSelfLeSqBody : KFm := KFm.sub tyN1 tyN1 (KTm.var 0) ((KTm.var 0).mul (KTm.var 0))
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
  let phi := KFm.sub tyN1 tyN1 (KTm.var 0) ((KTm.var 0).mul (KTm.var 0))
  let indPrf := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1]
  , goal := fmLeAddR.imp fmSelfLeSqBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmLeAddR indPrf }

private theorem ndSelfLeSq : NDPrv Footprint.muIPV [] [] fmSelfLeSq :=
  close1 (NDPrv.impE (checkSingle_sound selfLeSqEntry Footprint.muIPV rfl (by rfl)) (weak1 ndLeAddR) rfl)

private def fmAddLeMonoRBody : KFm :=
  (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 2)).imp (KFm.sub tyN1 tyN1 ((KTm.var 0).add (KTm.var 1)) ((KTm.var 0).add (KTm.var 2)))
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
  let phi := (KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.var 3)).imp (KFm.sub tyN1 tyN1 ((KTm.var 0).add (KTm.var 2)) ((KTm.var 0).add (KTm.var 3)))
  let indPrf := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1, tyN1, tyN1]
  , goal := fmBasicPack.imp fmAddLeMonoRBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmBasicPack indPrf }

private theorem ndAddLeMonoR : NDPrv Footprint.muIPV [] [] fmAddLeMonoR :=
  close3 (NDPrv.impE (checkSingle_sound addLeMonoREntry Footprint.muIPV rfl (by rfl)) (weak3 ndBasicPack) rfl)

private def fmAddLeMonoBody : KFm :=
  ((KFm.sub tyN1 tyN1 (KTm.var 0) (KTm.var 1)).and (KFm.sub tyN1 tyN1 (KTm.var 2) (KTm.var 3))).imp
    (KFm.sub tyN1 tyN1 ((KTm.var 0).add (KTm.var 2)) ((KTm.var 1).add (KTm.var 3)))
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

private theorem ndAddLeMono : NDPrv Footprint.muIPV [] [] fmAddLeMono :=
  close4 (NDPrv.impE (checkSingle_sound addLeMonoEntry Footprint.muIPV rfl (by rfl))
    (NDPrv.andI (weak4 ndBasicPack) (weak4 ndAddLeMonoR)) rfl)

private def fmMulLeSuccRBody : KFm :=
  KFm.sub tyN1 tyN1 ((KTm.var 0).mul (KTm.var 1)) ((KTm.var 0).mul (ktmSucc (KTm.var 1)))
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
  let phi := KFm.sub tyN1 tyN1 ((KTm.var 0).mul (KTm.var 2)) ((KTm.var 0).mul (ktmSucc (KTm.var 2)))
  let indPrf := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1, tyN1]
  , goal := fmAddLeMono.imp fmMulLeSuccRBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI fmAddLeMono indPrf }

private theorem ndMulLeSuccR : NDPrv Footprint.muIPV [] [] fmMulLeSuccR :=
  close2 (NDPrv.impE (checkSingle_sound mulLeSuccREntry Footprint.muIPV rfl (by rfl)) (weak2 ndAddLeMono) rfl)

private def fmSuccSqLowerBody : KFm :=
  KFm.sub tyN1 tyN1 (ktmSucc ((KTm.var 0).mul (KTm.var 0))) ((ktmSucc (KTm.var 0)).mul (ktmSucc (KTm.var 0)))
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
  let congSucc := mkCong tyN1 (ktmSucc (KTm.var 0)) (ktmZeroN1.add (y.mul y)) add0
  let lhsEq := mkEqTrans tyN1 ((ktmSucc ktmZeroN1).add (y.mul y)) addSucc0 congSucc
  let rhsEq := mkEqSym tyN1 ((ktmSucc y).mul (ktmSucc y)) (KProof.ax (KAxiom.n1MulSucc y (ktmSucc y)))
  let res := rwSubR (ktmSucc (y.mul y)) ((ktmSucc y).add (y.mul (ktmSucc y))) ((ktmSucc y).mul (ktmSucc y)) rhsEq
    (rwSubL ((ktmSucc ktmZeroN1).add (y.mul y)) (ktmSucc (y.mul y)) ((ktmSucc y).add (y.mul (ktmSucc y))) lhsEq sumLe)
  { ctx := [tyN1]
  , goal := (fmBasicPack.and (fmAddLeMono.and fmMulLeSuccR)).imp fmSuccSqLowerBody
  , budget := some Footprint.muIPV
  , proof := KProof.impI (fmBasicPack.and (fmAddLeMono.and fmMulLeSuccR)) res }

private theorem ndSuccSqLower : NDPrv Footprint.muIPV [] [] fmSuccSqLower :=
  close1 (NDPrv.impE (checkSingle_sound succSqLowerEntry Footprint.muIPV rfl (by rfl))
    (NDPrv.andI (weak1 ndBasicPack) (NDPrv.andI (weak1 ndAddLeMono) (weak1 ndMulLeSuccR))) rfl)

private def notSuccEqSelfEntry : KThmEntry :=
  let unf := unfoldMu fN1
  let bS0 := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 ktmZeroN1))
  let bZ := KProof.ax (KAxiom.d4Beta fN1 (KTm.inl Ty.one tyN1 KTm.unit))
  let outEq0 := mkCong unf (KTm.out (KTm.var 0)) (ktmSucc ktmZeroN1) (KProof.hyp 0)
  let inlEqInr := mkEqTrans unf (KTm.inl Ty.one tyN1 KTm.unit) (mkEqSym unf ktmZeroN1.out bZ)
    (mkEqTrans unf ktmZeroN1.out (mkEqSym unf (ktmSucc ktmZeroN1).out outEq0) bS0)
  let pBase := KProof.impI (KFm.eq tyN1 (ktmSucc ktmZeroN1) ktmZeroN1)
    ((KProof.ax (KAxiom.d3Disj KTm.unit ktmZeroN1)).impE inlEqInr)
  let m := KTm.var 0
  let sm := ktmSucc m
  let ssm := ktmSucc sm
  let outEqS := mkCong unf (KTm.out (KTm.var 0)) ssm (KProof.hyp 0)
  let bSsm := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 sm))
  let bSm := KProof.ax (KAxiom.d4Beta fN1 (KTm.inr Ty.one tyN1 m))
  let inrSm := KTm.inr Ty.one tyN1 sm
  let inrEq := mkEqTrans unf inrSm (mkEqSym unf ssm.out bSsm) (mkEqTrans unf ssm.out outEqS bSm)
  let caseEq := mkCong tyN1 (KTm.case (KTm.var 0) ktmZeroN1 (KTm.var 0)) inrSm inrEq
  let betaSm := KProof.ax (KAxiom.d3BetaR Ty.one sm ktmZeroN1 (KTm.var 0))
  let betaM := KProof.ax (KAxiom.d3BetaR Ty.one m ktmZeroN1 (KTm.var 0))
  let smEqM := mkEqTrans tyN1 sm (mkEqSym tyN1 (inrSm.case ktmZeroN1 (KTm.var 0)) betaSm)
    (mkEqTrans tyN1 (inrSm.case ktmZeroN1 (KTm.var 0)) caseEq betaM)
  let pStep := KProof.impI (KFm.eq tyN1 ssm sm) ((KProof.hyp 1).impE smEqM)
  let phi := kfmNot (KFm.eq tyN1 (ktmSucc (KTm.var 0)) (KTm.var 0))
  let indPrf := (mkN1Ind (KTm.var 0) phi pBase pStep).getD KProof.topI
  { ctx := [tyN1]
  , goal := phi
  , budget := some Footprint.muIPV
  , proof := indPrf }

private theorem checkNotSuccEqSelf : checkModule [notSuccEqSelfEntry] = true := by rfl

private def notSuccEqSelfClosed : KProof :=
  KProof.forallI tyN1 notSuccEqSelfEntry.proof

private def mkN1Si2Ind (u : KTm) (phi : KFm) (pBase pStepBody : KProof) : Option KProof := do
  let indAx := KAxiom.si2Ind 1 tyN1 u phi
  have unfN1 : Ty := unfoldMu fN1
  have outX : KTm := (KTm.var 0).out
  have eqMotiveSum : KFm := (KFm.eq unfN1 (ktmShift outX) (KTm.var 0)).imp (kfmShift phi)
  have phiMotiveG2 : KFm := kfmLiftN phi 2
  have eqGuardL : KFm := KFm.eq unfN1 (KTm.var 1).out (KTm.inl Ty.one tyN1 (KTm.var 0))
  have pBaseG2 : KProof := kproofRen (fun x => x + 2) (fun x => x + 3) pBase
  have zeroEqInl : KProof :=
    mkEqSym tyN1 (KTm.in_ fN1 (KTm.inl Ty.one tyN1 (KTm.var 0)))
      (mkCong tyN1 (KTm.in_ fN1 (KTm.inl Ty.one tyN1 (KTm.var 0))) (KTm.var 0) (KProof.ax (KAxiom.d1One (KTm.var 0))))
  have inlEqOut : KProof :=
    mkCong tyN1 (KTm.in_ fN1 (KTm.var 0)) (KTm.inl Ty.one tyN1 (KTm.var 0))
      (mkEqSym unfN1 (KTm.var 1).out (KProof.hyp 0))
  have inlEqX : KProof :=
    mkEqTrans tyN1 (KTm.in_ fN1 (KTm.inl Ty.one tyN1 (KTm.var 0))) inlEqOut (KProof.ax (KAxiom.d4Eta (KTm.var 1)))
  have zeroEqX : KProof := mkEqTrans tyN1 ktmZeroN1 zeroEqInl inlEqX
  have leftBody : KProof := KProof.eqE phiMotiveG2 zeroEqX pBaseG2
  have leftBranch : KProof := KProof.impI eqGuardL leftBody
  have eqGuardR : KFm := KFm.eq unfN1 (KTm.var 1).out (KTm.inr Ty.one tyN1 (KTm.var 0))
  have yG2 : KTm := KTm.var 0
  have xG2 : KTm := KTm.var 1
  have inrY : KTm := KTm.inr Ty.one tyN1 yG2
  have inrEqOut : KProof := mkCong tyN1 (KTm.in_ fN1 (KTm.var 0)) inrY (mkEqSym unfN1 xG2.out (KProof.hyp 0))
  have succEqX : KProof := mkEqTrans tyN1 (ktmSucc yG2) inrEqOut (KProof.ax (KAxiom.d4Eta xG2))
  have yLeX : KProof := rwSubR yG2 (ktmSucc yG2) xG2 succEqX (prfLeSucc yG2)
  have succEqXShifted : KProof := kproofRen id Nat.succ succEqX
  have yNeqX : KProof := KProof.impI (KFm.eq tyN1 yG2 xG2)
    (have succEqY : KProof := mkEqTrans tyN1 (ktmSucc yG2) succEqXShifted (mkEqSym tyN1 yG2 (KProof.hyp 0))
     (notSuccEqSelfClosed.forallE yG2).impE succEqY)
  have ihInstY : KProof := ((KProof.hyp 1).forallE yG2).impE (KProof.andI yLeX yNeqX)
  have phiYG2r : KFm := kfmRen (fun i => if (i == 0) = true then 0 else i + 1) phi
  have pStepG2r : KProof :=
    kproofRen (fun i => if (i == 0) = true then 0 else i + 1) (fun h => if (h == 0) = true then 0 else h + 3) pStepBody
  have phiSuccY : KProof := (KProof.impI phiYG2r pStepG2r).impE ihInstY
  have rightBody : KProof := KProof.eqE phiMotiveG2 succEqX phiSuccY
  have rightBranch : KProof := KProof.impI eqGuardR rightBody
  have casesPrf : KProof := mkSumCases Ty.one tyN1 outX eqMotiveSum leftBranch rightBranch
  have phiInG1 : KProof := casesPrf.impE (KProof.eqI outX)
  have ihFm : KFm := indHypAnte Mode.classical tyN1 phi
  have bndFm : KFm := KFm.sub tyN1 tyN1 (KTm.var 0) (ktmShift u)
  have stepPrf : KProof := KProof.forallI tyN1 (KProof.impI bndFm (KProof.impI ihFm phiInG1))
  have allSubPhi : KProof := (KProof.ax indAx).impE stepPrf
  let subReflU ← mkSubReflOfTy tyN1 u
  some ((allSubPhi.forallE u).impE subReflU)

private def fmStepPack : KFm :=
  fmNotSuccLeZero.and (fmSuccLeInv.and (fmSelfLeSq.and fmSuccSqLower))

private theorem ndStepPack : NDPrv Footprint.muIPV [] [] fmStepPack :=
  NDPrv.andI ndNotSuccLeZero (NDPrv.andI ndSuccLeInv (NDPrv.andI ndSelfLeSq ndSuccSqLower))

private def isqrtBody (m : KTm) : KFm :=
  (KFm.sub tyN1 tyN1 ((KTm.var 0).mul (KTm.var 0)) m).and
    (kfmNot (KFm.sub tyN1 tyN1 ((ktmSucc (KTm.var 0)).mul (ktmSucc (KTm.var 0))) m))

private def isqrtAt (m : KTm) : KFm :=
  kfmBExistsPrec tyN1 m (isqrtBody (ktmShift m))

private def isqrtPBase : KProof :=
  let hPrec0 := (mkSubReflOfTy tyN1 ktmZeroN1.norm).getD KProof.topI
  let refl0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD KProof.topI
  let hSq0 := rwSubL ktmZeroN1 (ktmZeroN1.mul ktmZeroN1) ktmZeroN1
    (mkEqSym tyN1 (ktmZeroN1.mul ktmZeroN1) (KProof.ax (KAxiom.n1MulZero ktmZeroN1))) refl0
  let s0 := ktmSucc ktmZeroN1
  let mulS0 := KProof.ax (KAxiom.n1MulSucc ktmZeroN1 s0)
  let addS0 := KProof.ax (KAxiom.n1AddSucc ktmZeroN1 (ktmZeroN1.mul s0))
  let s0SqEq := mkEqTrans tyN1 (s0.mul s0) mulS0 addS0
  let notLe0 := ((KProof.hyp 1).andE1).forallE (ktmZeroN1.add (ktmZeroN1.mul s0))
  let hNot0 := KProof.impI (KFm.sub tyN1 tyN1 (s0.mul s0) ktmZeroN1)
    (notLe0.impE (rwSubL (s0.mul s0) (ktmSucc (ktmZeroN1.add (ktmZeroN1.mul s0))) ktmZeroN1 s0SqEq (KProof.hyp 0)))
  let body0 := (kfmPrec (KTm.var 0) ktmZeroN1).and (isqrtBody ktmZeroN1)
  KProof.existsI tyN1 body0 ktmZeroN1 (KProof.andI hPrec0 (KProof.andI hSq0 hNot0))

private def isqrtPStep : KProof :=
  let k1 := KTm.var 0
  let goalStep := isqrtAt (ktmSucc k1)
  let x := KTm.var 0
  let k := KTm.var 1
  let sx := ktmSucc x
  let sk := ktmSucc k
  let cond := KFm.sub tyN1 tyN1 (sx.mul sx) sk
  let bodySk := (kfmPrec (KTm.var 0) (ktmShift sk)).and (isqrtBody (ktmShift sk))
  let sxLeSq := ((KProof.hyp 3).andE2.andE2.andE1).forallE sx
  let sxLeSk := (KProof.ax (KAxiom.s5Trans sx (sx.mul sx) sk)).impE (KProof.andI sxLeSq (KProof.hyp 0))
  let hPrec1 := (KProof.ax (KAxiom.s5NormMono sx sk)).impE sxLeSk
  let hSq1 := KProof.hyp 0
  let low := ((KProof.hyp 4).andE2.andE2.andE2).forallE sx
  let succSqLeSk := (KProof.ax (KAxiom.s5Trans (ktmSucc (sx.mul sx)) ((ktmSucc sx).mul (ktmSucc sx)) sk)).impE
    (KProof.andI low (KProof.hyp 0))
  let sxSqLeK := (((KProof.hyp 4).andE2.andE1).forallE k).forallE (sx.mul sx) |>.impE succSqLeSk
  let hNot1 := KProof.impI (KFm.sub tyN1 tyN1 ((ktmSucc sx).mul (ktmSucc sx)) sk)
    (((KProof.hyp 2).andE2.andE2).impE sxSqLeK)
  let br1 := KProof.existsI tyN1 bodySk sx (KProof.andI hPrec1 (KProof.andI hSq1 hNot1))
  let kNormLeSkNorm := (KProof.ax (KAxiom.s5NormMono k sk)).impE (prfLeSucc k)
  let hPrec2 := (KProof.ax (KAxiom.s5Trans x.norm k.norm sk.norm)).impE
    (KProof.andI ((KProof.hyp 1).andE1) kNormLeSkNorm)
  let hSq2 := (KProof.ax (KAxiom.s5Trans (x.mul x) k sk)).impE
    (KProof.andI ((KProof.hyp 1).andE2.andE1) (prfLeSucc k))
  let hNot2 := KProof.hyp 0
  let br2 := KProof.existsI tyN1 bodySk x (KProof.andI hPrec2 (KProof.andI hSq2 hNot2))
  let exBody := KProof.orE (KProof.lem cond) br1 br2
  KProof.existsE goalStep (KProof.hyp 0) exBody

private theorem testBaseOk : checkModule
  [ { ctx := [tyN1]
    , goal := fmStepPack.imp (isqrtAt ktmZeroN1)
    , budget := some (Footprint.muSi2 1)
    , proof := KProof.impI fmStepPack isqrtPBase } ] = true := by rfl

private theorem testStepOk : checkModule
  [ { ctx := [tyN1, tyN1]
    , goal := fmStepPack.imp ((isqrtAt (KTm.var 0)).imp (isqrtAt (ktmSucc (KTm.var 0))))
    , budget := some (Footprint.muSi2 1)
    , proof := KProof.impI fmStepPack (KProof.impI (isqrtAt (KTm.var 0)) isqrtPStep) } ] = true := by rfl

private def isqrtEntry : KThmEntry :=
  let phi := isqrtAt (KTm.var 0)
  let indPrf := (mkN1Si2Ind (KTm.var 0) phi isqrtPBase isqrtPStep).getD KProof.topI
  { ctx := [tyN1]
  , goal := fmStepPack.imp (isqrtAt (KTm.var 0))
  , budget := some (Footprint.muSi2 1)
  , proof := KProof.impI fmStepPack indPrf }

theorem isqrt_exists : NDPrv (Footprint.muSi2 1) [tyN1] []
    (kfmBExistsPrec tyN1 (.var 0) (.and (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.var 1)) (kfmNot (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (ktmSucc (.var 0))) (.var 1))))) :=
  let h1 := checkSingle_sound isqrtEntry (Footprint.muSi2 1) rfl (by rfl)
  let h2 := NDPrv.fpMono (by rfl) (weak1 ndStepPack)
  NDPrv.impE h1 h2 rfl
