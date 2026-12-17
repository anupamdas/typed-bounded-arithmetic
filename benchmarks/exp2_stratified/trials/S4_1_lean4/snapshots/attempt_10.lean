import MuPVLean
open MuPVLean

def triple (q : KTm) : KTm := .add (.add q q) q

private theorem ndAx {G : Ctx} {Delta : List KFm} {fp : Footprint} {phi : KFm}
    (a : KAxiom)
    (hWf : wfCtx G = true := by rfl)
    (hAx : checkKAxiom G a = some (phi, fp) := by rfl) :
    NDPrv fp G Delta phi :=
  NDPrv.ax hWf hAx

private theorem ndEqSym {fp : Footprint} {G : Ctx} {Delta : List KFm} {sig : Ty} (a b : KTm)
    (p : NDPrv fp G Delta (.eq sig a b))
    (hWf : wfCtx G = true := by rfl)
    (hTy : inferKType G a = some sig := by rfl)
    (hChk : checkKFm (sig :: G) (.eq sig (.var 0) (ktmShift a)) = true := by rfl)
    (hEr1 : kfmEqErased (.eq sig a a) (kfmSubst0 a (.eq sig (.var 0) (ktmShift a))) = true := by rfl)
    (hEr2 : kfmEqErased (kfmSubst0 b (.eq sig (.var 0) (ktmShift a))) (.eq sig b a) = true := by rfl) :
    NDPrv (fpJoin fp Footprint.muIPV) G Delta (.eq sig b a) :=
  NDPrv.erasedEq hEr2 (NDPrv.eqE hChk p (NDPrv.eqI hWf hTy) hEr1)

private theorem ndEqTrans {fp1 fp2 : Footprint} {G : Ctx} {Delta : List KFm} {sig : Ty} (a b c : KTm)
    (p1 : NDPrv fp1 G Delta (.eq sig a b))
    (p2 : NDPrv fp2 G Delta (.eq sig b c))
    (hChk : checkKFm (sig :: G) (.eq sig (ktmShift a) (.var 0)) = true := by rfl)
    (hEr1 : kfmEqErased (.eq sig a b) (kfmSubst0 b (.eq sig (ktmShift a) (.var 0))) = true := by rfl)
    (hEr2 : kfmEqErased (kfmSubst0 c (.eq sig (ktmShift a) (.var 0))) (.eq sig a c) = true := by rfl) :
    NDPrv (fpJoin fp2 fp1) G Delta (.eq sig a c) :=
  NDPrv.erasedEq hEr2 (NDPrv.eqE hChk p2 p1 hEr1)

private theorem ndCong {fp : Footprint} {G : Ctx} {Delta : List KFm} {sig rho : Ty}
    (template a b lhs rhs : KTm)
    (p : NDPrv fp G Delta (.eq sig a b))
    (hWf : wfCtx G = true := by rfl)
    (hTy : inferKType G lhs = some rho := by rfl)
    (hChk : checkKFm (sig :: G) (.eq rho (ktmShift lhs) template) = true := by rfl)
    (hEr1 : kfmEqErased (.eq rho lhs lhs) (kfmSubst0 a (.eq rho (ktmShift lhs) template)) = true := by rfl)
    (hEr2 : kfmEqErased (kfmSubst0 b (.eq rho (ktmShift lhs) template)) (.eq rho lhs rhs) = true := by rfl) :
    NDPrv (fpJoin fp Footprint.muIPV) G Delta (.eq rho lhs rhs) :=
  NDPrv.erasedEq hEr2 (NDPrv.eqE hChk p (NDPrv.eqI hWf hTy) hEr1)

private theorem ndSuccCong {fp : Footprint} {G : Ctx} {Delta : List KFm} (a b : KTm)
    (p : NDPrv fp G Delta (.eq tyN1 a b))
    (hWf : wfCtx G = true := by rfl)
    (hTy : inferKType G (ktmSucc a) = some tyN1 := by rfl)
    (hChk : checkKFm (tyN1 :: G) (.eq tyN1 (ktmShift (ktmSucc a)) (ktmSucc (.var 0))) = true := by rfl)
    (hEr1 : kfmEqErased (.eq tyN1 (ktmSucc a) (ktmSucc a))
      (kfmSubst0 a (.eq tyN1 (ktmShift (ktmSucc a)) (ktmSucc (.var 0)))) = true := by rfl)
    (hEr2 : kfmEqErased (kfmSubst0 b (.eq tyN1 (ktmShift (ktmSucc a)) (ktmSucc (.var 0))))
      (.eq tyN1 (ktmSucc a) (ktmSucc b)) = true := by rfl) :
    NDPrv (fpJoin fp Footprint.muIPV) G Delta (.eq tyN1 (ktmSucc a) (ktmSucc b)) :=
  NDPrv.erasedEq hEr2 (NDPrv.eqE hChk p (NDPrv.eqI hWf hTy) hEr1)

private theorem ndRewriteEq {fp1 fp2 : Footprint} {G : Ctx} {Delta : List KFm} {sig : Ty}
    {subFm : KFm} (s t : KTm) (phi goal : KFm)
    (pEq : NDPrv fp1 G Delta (.eq sig s t))
    (pSub : NDPrv fp2 G Delta subFm)
    (hChk : checkKFm (sig :: G) phi = true := by rfl)
    (hEr1 : kfmEqErased subFm (kfmSubst0 s phi) = true := by rfl)
    (hEr2 : kfmEqErased (kfmSubst0 t phi) goal = true := by rfl) :
    NDPrv (fpJoin fp1 fp2) G Delta goal :=
  NDPrv.erasedEq hEr2 (NDPrv.eqE hChk pEq pSub hEr1)

theorem triple_succ :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (triple (ktmSucc (.var 0))) (ktmSucc (ktmSucc (ktmSucc (triple (.var 0)))))) := by
  let x : KTm := .var 0
  let sx : KTm := ktmSucc x
  have p1 : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (.add sx sx) (ktmSucc (.add sx x))) :=
    NDPrv.erasedEq (by rfl)
      (ndInstArgs [sx, x] (by rfl) (by rfl) n1_add_succ_r (by rfl) (by rfl))
  have p2 : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (.add sx x) (ktmSucc (.add x x))) :=
    ndAx (.n1AddSucc x x)
  have p3 : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (ktmSucc (.add sx x)) (ktmSucc (ktmSucc (.add x x)))) :=
    ndSuccCong (.add sx x) (ktmSucc (.add x x)) p2
  have p4 : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (.add sx sx) (ktmSucc (ktmSucc (.add x x)))) :=
    ndEqTrans _ _ _ p1 p3
  have p5 : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (.add (.add sx sx) sx) (.add (ktmSucc (ktmSucc (.add x x))) sx)) :=
    ndCong (.add (.var 0) (ktmSucc (.var 1))) (.add sx sx) (ktmSucc (ktmSucc (.add x x)))
      (.add (.add sx sx) sx) (.add (ktmSucc (ktmSucc (.add x x))) sx) p4
  have p6 : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (.add (ktmSucc (ktmSucc (.add x x))) sx) (ktmSucc (.add (ktmSucc (.add x x)) sx))) :=
    ndAx (.n1AddSucc (ktmSucc (.add x x)) sx)
  have p7 : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (.add (ktmSucc (.add x x)) sx) (ktmSucc (.add (.add x x) sx))) :=
    ndAx (.n1AddSucc (.add x x) sx)
  have p7s : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (ktmSucc (.add (ktmSucc (.add x x)) sx)) (ktmSucc (ktmSucc (.add (.add x x) sx)))) :=
    ndSuccCong _ _ p7
  have p8 : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (.add (.add x x) sx) (ktmSucc (.add (.add x x) x))) :=
    NDPrv.erasedEq (by rfl)
      (ndInstArgs [.add x x, x] (by rfl) (by rfl) n1_add_succ_r (by rfl) (by rfl))
  have p8ss : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (ktmSucc (ktmSucc (.add (.add x x) sx))) (ktmSucc (ktmSucc (ktmSucc (.add (.add x x) x))))) :=
    ndSuccCong _ _ (ndSuccCong _ _ p8)
  exact ndEqTrans _ _ _ p5 (ndEqTrans _ _ _ p6 (ndEqTrans _ _ _ p7s p8ss))

private def div3Body (n q : KTm) : KFm :=
  .or (.eq tyN1 n (triple q))
    (.or (.eq tyN1 n (ktmSucc (triple q)))
      (.eq tyN1 n (ktmSucc (ktmSucc (triple q)))))

private def div3Phi : KFm :=
  kfmBExistsPrec tyN1 (.var 0) (div3Body (.var 1) (.var 0))

private def subReflN1Entry : KThmEntry :=
  KThmEntry.mk [tyN1] (.sub tyN1 tyN1 (.var 0) (.var 0)) (some Footprint.muIPV)
    ((mkSubReflOfTy tyN1 (.var 0)).getD KProof.topI)

private theorem subReflN1 : NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 (.var 0) (.var 0)) :=
  checkSingle_sound subReflN1Entry Footprint.muIPV rfl (by rfl)

private def n1CasesEntry : KThmEntry :=
  let outX := KTm.out (.var 0)
  let targetGoal := KFm.or (.eq tyN1 (.var 0) ktmZeroN1)
    (.exists_ tyN1 (.eq tyN1 (.var 1) (ktmSucc (.var 0))))
  let motive := KFm.imp (.eq (Ty.sum .one tyN1) (.out (.var 1)) (.var 0)) (kfmShift targetGoal)
  let hZUnit := KProof.ax (.d1One (.var 0))
  let hInl := mkCong (Ty.sum .one tyN1) (.inl .one tyN1 (.var 0)) (.var 0) hZUnit
  let hOutInl := mkEqTrans (Ty.sum .one tyN1) (.out (.var 1)) (KProof.hyp 0) hInl
  let hInOutZero := mkCong tyN1 (.in_ fN1 (.var 0)) (.out (.var 1)) hOutInl
  let hXInOut := mkEqSym tyN1 (.in_ fN1 (.out (.var 1))) (KProof.ax (.d4Eta (.var 1)))
  let hXZero := mkEqTrans tyN1 (.var 1) hXInOut hInOutZero
  let leftBranch := KProof.impI
    (.eq (Ty.sum .one tyN1) (.out (.var 1)) (.inl .one tyN1 (.var 0)))
    (KProof.orI1 hXZero (.exists_ tyN1 (.eq tyN1 (.var 2) (ktmSucc (.var 0)))))
  let hInOutSucc := mkCong tyN1 (.in_ fN1 (.var 0)) (.out (.var 1)) (KProof.hyp 0)
  let hXSucc := mkEqTrans tyN1 (.var 1) hXInOut hInOutSucc
  let hEx := KProof.existsI tyN1 (.eq tyN1 (.var 2) (ktmSucc (.var 0))) (.var 0) hXSucc
  let rightBranch := KProof.impI
    (.eq (Ty.sum .one tyN1) (.out (.var 1)) (.inr .one tyN1 (.var 0)))
    (KProof.orI2 (.eq tyN1 (.var 1) ktmZeroN1) hEx)
  let casesPrf := mkSumCases .one tyN1 outX motive leftBranch rightBranch
  KThmEntry.mk [tyN1] targetGoal (some Footprint.muIPV) (casesPrf.impE (KProof.eqI outX))

private theorem n1Cases :
    NDPrv Footprint.muIPV [tyN1] []
      (.or (.eq tyN1 (.var 0) ktmZeroN1) (.exists_ tyN1 (.eq tyN1 (.var 1) (ktmSucc (.var 0))))) :=
  checkSingle_sound n1CasesEntry Footprint.muIPV rfl (by rfl)

private def div3ZeroEntry : KThmEntry :=
  let hSub0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD KProof.topI
  let hPrec0 := (KProof.ax (.s5NormMono ktmZeroN1 ktmZeroN1)).impE hSub0
  let hAdd0 := KProof.ax (.n1AddZero ktmZeroN1)
  let hTripleL := mkCong tyN1 (.add (.var 0) ktmZeroN1) (.add ktmZeroN1 ktmZeroN1) hAdd0
  let hZeroEqTriple := mkEqSym tyN1 (triple ktmZeroN1) (mkEqTrans tyN1 (triple ktmZeroN1) hTripleL hAdd0)
  let hBody := KProof.orI1 hZeroEqTriple
    (.or (.eq tyN1 ktmZeroN1 (ktmSucc (triple ktmZeroN1)))
      (.eq tyN1 ktmZeroN1 (ktmSucc (ktmSucc (triple ktmZeroN1)))))
  let prf := KProof.existsI tyN1
    ((kfmPrec (.var 0) ktmZeroN1).and (div3Body ktmZeroN1 (.var 0)))
    ktmZeroN1 (KProof.andI hPrec0 hBody)
  KThmEntry.mk [] (kfmSubst0 ktmZeroN1 div3Phi) (some Footprint.muIPV) prf

private theorem div3ZeroClosed :
    NDPrv Footprint.muIPV [] [] (kfmSubst0 ktmZeroN1 div3Phi) :=
  checkSingle_sound div3ZeroEntry Footprint.muIPV rfl (by rfl)

private def succNormEntry : KThmEntry :=
  let x := KTm.var 0
  let h1 := KProof.ax (.n2In fN1 (KTm.inr .one tyN1 x))
  let h2 := KProof.ax (.n2Inr .one x)
  let h2s := mkCong tyN1 (ktmSucc (.var 0)) (KTm.inr .one tyN1 x).norm h2
  KThmEntry.mk [tyN1] (.eq tyN1 (ktmSucc x).norm (ktmSucc (ktmSucc x.norm))) (some Footprint.muIPV)
    (mkEqTrans tyN1 (ktmSucc x).norm h1 h2s)

private theorem succNormClosed :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (ktmSucc (KTm.var 0)).norm (ktmSucc (ktmSucc (KTm.var 0).norm))) :=
  checkSingle_sound succNormEntry Footprint.muIPV rfl (by rfl)

private def div3StepPhiYEntry : KThmEntry :=
  let y := KTm.var 0
  let x := KTm.var 1
  let ihFm := KFm.forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 2))) div3Phi)
  let hIhY := (KProof.hyp 1).forallE y
  let hYRefl := (mkSubReflOfTy tyN1 y).getD KProof.topI
  let hYInr := (KProof.ax (.s3R .one y y)).andE2.impE (KProof.orI2 .bot hYRefl)
  let hOutXOutSy := mkCong (.sum .one tyN1) (.out (.var 0)) x (KProof.hyp 0)
  let hOutSyInr := KProof.ax (.d4Beta fN1 (.inr .one tyN1 y))
  let hInrOutX := mkEqSym (.sum .one tyN1) (.out x)
    (mkEqTrans (.sum .one tyN1) (.out x) hOutXOutSy hOutSyInr)
  let hYOutX := KProof.eqE (.sub tyN1 (.sum .one tyN1) (.var 1) (.var 0)) hInrOutX hYInr
  let prf := KProof.impI ihFm (KProof.impI (.eq tyN1 x (ktmSucc y)) (hIhY.impE hYOutX))
  KThmEntry.mk [tyN1, tyN1] (.imp ihFm (.imp (.eq tyN1 x (ktmSucc y)) div3Phi))
    (some Footprint.muIPV) prf

private theorem div3StepPhiY :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp (.forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 2))) div3Phi))
        (.imp (.eq tyN1 (.var 1) (ktmSucc (.var 0))) div3Phi)) :=
  checkSingle_sound div3StepPhiYEntry Footprint.muIPV rfl (by rfl)

private def div3StepCase12Entry : KThmEntry :=
  let q := KTm.var 0
  let y := KTm.var 1
  let sy := ktmSucc y
  let hyRefl := (mkSubReflOfTy tyN1 y).getD KProof.topI
  let hyInr := (KProof.ax (.s3R .one y y)).andE2.impE (KProof.orI2 .bot hyRefl)
  let hyLeSy := (KProof.ax (.s4 fN1 y (.inr .one tyN1 y))).andE2.impE
    (KProof.orI2 (.eq tyN1 y sy) hyInr)
  let hyNormLe := (KProof.ax (.s5NormMono y sy)).impE hyLeSy
  let hqLeSy := (KProof.ax (.s5Trans q.norm y.norm sy.norm)).impE
    (KProof.andI (KProof.hyp 2) hyNormLe)
  let exBody := (kfmPrec (.var 0) (ktmShift sy)).and (div3Body (ktmShift sy) (.var 0))
  let hEq1 := mkCong tyN1 (ktmSucc (.var 0)) y (KProof.hyp 0)
  let hBody1 := KProof.orI2 (.eq tyN1 sy (triple q))
    (KProof.orI1 hEq1 (.eq tyN1 sy (ktmSucc (ktmSucc (triple q)))))
  let br1 := KProof.existsI tyN1 exBody q (KProof.andI hqLeSy hBody1)
  let hEq2 := mkCong tyN1 (ktmSucc (.var 0)) y (KProof.hyp 0)
  let hBody2 := KProof.orI2 (.eq tyN1 sy (triple q))
    (KProof.orI2 (.eq tyN1 sy (ktmSucc (triple q))) hEq2)
  let br2 := KProof.existsI tyN1 exBody q (KProof.andI hqLeSy hBody2)
  let orFm := KFm.or (.eq tyN1 y (triple q)) (.eq tyN1 y (ktmSucc (triple q)))
  let prf := KProof.impI (kfmPrec q y) (KProof.impI orFm (KProof.orE (KProof.hyp 0) br1 br2))
  KThmEntry.mk [tyN1, tyN1] (.imp (kfmPrec q y) (.imp orFm (kfmSubst0 sy div3Phi)))
    (some Footprint.muIPV) prf

private theorem div3StepCase12 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp (kfmPrec (.var 0) (.var 1))
        (.imp (.or (.eq tyN1 (.var 1) (triple (.var 0))) (.eq tyN1 (.var 1) (ktmSucc (triple (.var 0)))))
          (kfmSubst0 (ktmSucc (.var 1)) div3Phi))) :=
  checkSingle_sound div3StepCase12Entry Footprint.muIPV rfl (by rfl)

private theorem div3Case3 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp (kfmPrec (.var 0) (.var 1))
        (.imp (.eq tyN1 (.var 1) (ktmSucc (ktmSucc (triple (.var 0)))))
          (kfmSubst0 (ktmSucc (.var 1)) div3Phi))) := by
  let G : Ctx := [tyN1, tyN1]
  let q : KTm := .var 0
  let y : KTm := .var 1
  let sy : KTm := ktmSucc y
  let D : List KFm := [.eq tyN1 y (ktmSucc (ktmSucc (triple q))), kfmPrec q y]
  have hqLeY : NDPrv Footprint.muIPV G D (kfmPrec q y) := NDPrv.hyp (idx := 1) (by rfl) (by rfl)
  have hMono1Imp : NDPrv Footprint.muIPV G D
      (.imp (kfmPrec q y) (.sub tyN1 tyN1 (ktmSucc q.norm) (ktmSucc y.norm))) :=
    ndFromNil D (NDPrv.erasedEq (by rfl)
      (ndInstArgs [q.norm, y.norm] (by rfl) (by rfl) n1_succ_le_mono (by rfl) (by rfl)))
  have hMono1 : NDPrv Footprint.muIPV G D (.sub tyN1 tyN1 (ktmSucc q.norm) (ktmSucc y.norm)) :=
    NDPrv.impE hMono1Imp hqLeY (by rfl)
  have hMono2Imp : NDPrv Footprint.muIPV G D
      (.imp (.sub tyN1 tyN1 (ktmSucc q.norm) (ktmSucc y.norm))
        (.sub tyN1 tyN1 (ktmSucc (ktmSucc q.norm)) (ktmSucc (ktmSucc y.norm)))) :=
    ndFromNil D (NDPrv.erasedEq (by rfl)
      (ndInstArgs [ktmSucc q.norm, ktmSucc y.norm] (by rfl) (by rfl) n1_succ_le_mono (by rfl) (by rfl)))
  have hMono2 : NDPrv Footprint.muIPV G D
      (.sub tyN1 tyN1 (ktmSucc (ktmSucc q.norm)) (ktmSucc (ktmSucc y.norm))) :=
    NDPrv.impE hMono2Imp hMono1 (by rfl)
  have hSqNorm : NDPrv Footprint.muIPV G D
      (.eq tyN1 (ktmSucc q).norm (ktmSucc (ktmSucc q.norm))) :=
    ndFromNil D (NDPrv.erasedEq (by rfl)
      (ndInstArgs [q] (by rfl) (by rfl) succNormClosed (by rfl) (by rfl)))
  have hSyNorm : NDPrv Footprint.muIPV G D
      (.eq tyN1 sy.norm (ktmSucc (ktmSucc y.norm))) :=
    ndFromNil D (NDPrv.erasedEq (by rfl)
      (ndInstArgs [y] (by rfl) (by rfl) succNormClosed (by rfl) (by rfl)))
  have hSqSym : NDPrv Footprint.muIPV G D (.eq tyN1 (ktmSucc (ktmSucc q.norm)) (ktmSucc q).norm) :=
    ndEqSym _ _ hSqNorm
  have hSySym : NDPrv Footprint.muIPV G D (.eq tyN1 (ktmSucc (ktmSucc y.norm)) sy.norm) :=
    ndEqSym _ _ hSyNorm
  have hSqLe1 : NDPrv Footprint.muIPV G D (.sub tyN1 tyN1 (ktmSucc q).norm (ktmSucc (ktmSucc y.norm))) :=
    ndRewriteEq (ktmSucc (ktmSucc q.norm)) (ktmSucc q).norm
      (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (ktmSucc y.norm))))
      (.sub tyN1 tyN1 (ktmSucc q).norm (ktmSucc (ktmSucc y.norm)))
      hSqSym hMono2
  have hSqLeSy : NDPrv Footprint.muIPV G D (kfmPrec (ktmSucc q) sy) :=
    ndRewriteEq (ktmSucc (ktmSucc y.norm)) sy.norm
      (.sub tyN1 tyN1 (ktmShift (ktmSucc q).norm) (.var 0))
      (kfmPrec (ktmSucc q) sy)
      hSySym hSqLe1
  have hEq1 : NDPrv Footprint.muIPV G D (.eq tyN1 sy (ktmSucc (ktmSucc (ktmSucc (triple q))))) :=
    ndSuccCong y (ktmSucc (ktmSucc (triple q))) (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
  have hTripSucc : NDPrv Footprint.muIPV G D
      (.eq tyN1 (triple (ktmSucc q)) (ktmSucc (ktmSucc (ktmSucc (triple q))))) :=
    ndFromNil D (NDPrv.erasedEq (by rfl)
      (ndInstArgs [q] (by rfl) (by rfl) triple_succ (by rfl) (by rfl)))
  have hTripSym : NDPrv Footprint.muIPV G D
      (.eq tyN1 (ktmSucc (ktmSucc (ktmSucc (triple q)))) (triple (ktmSucc q))) :=
    ndEqSym _ _ hTripSucc
  have hEq : NDPrv Footprint.muIPV G D (.eq tyN1 sy (triple (ktmSucc q))) :=
    ndEqTrans _ _ _ hEq1 hTripSym
  have hBody : NDPrv Footprint.muIPV G D (div3Body sy (ktmSucc q)) :=
    NDPrv.orI1 (by rfl) hEq
  have hGoal : NDPrv Footprint.muIPV G D (kfmSubst0 sy div3Phi) :=
    NDPrv.existsI (t := ktmSucc q) (by rfl) (by rfl) (by rfl) (NDPrv.andI hSqLeSy hBody) (by rfl)
  exact NDPrv.impI (by rfl) (NDPrv.impI (by rfl) hGoal)

private theorem div3IndStep :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp (.forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 2))) div3Phi))
        (.imp (.eq tyN1 (.var 1) (ktmSucc (.var 0))) (kfmSubst0 (.var 1) div3Phi))) := by
  let G2 : Ctx := [tyN1, tyN1]
  let G3 : Ctx := [tyN1, tyN1, tyN1]
  let ihFm : KFm := .forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 2))) div3Phi)
  let D2 : List KFm := [.eq tyN1 (.var 1) (ktmSucc (.var 0)), ihFm]
  have hPhiY : NDPrv Footprint.muIPV G2 D2 div3Phi :=
    NDPrv.impE
      (NDPrv.impE (ndFromNil D2 div3StepPhiY) (NDPrv.hyp (idx := 1) (by rfl) (by rfl)) (by rfl))
      (NDPrv.hyp (idx := 0) (by rfl) (by rfl)) (by rfl)
  let q := KTm.var 0
  let y := KTm.var 1
  let x := KTm.var 2
  let sy := ktmSucc y
  let D3 : List KFm := .and (kfmPrec q y) (div3Body y q) :: List.map kfmShift D2
  have hqLeY : NDPrv Footprint.muIPV G3 D3 (kfmPrec q y) :=
    NDPrv.andE1 (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
  have hqDisj : NDPrv Footprint.muIPV G3 D3 (div3Body y q) :=
    NDPrv.andE2 (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
  have hC12Imp : NDPrv Footprint.muIPV G3 D3
      (.imp (kfmPrec q y)
        (.imp (.or (.eq tyN1 y (triple q)) (.eq tyN1 y (ktmSucc (triple q)))) (kfmSubst0 sy div3Phi))) :=
    ndFromNil D3 (NDPrv.erasedEq (by rfl)
      (ndInstArgs [q, y] (by rfl) (by rfl) div3StepCase12 (by rfl) (by rfl)))
  have hC12 : NDPrv Footprint.muIPV G3 D3
      (.imp (.or (.eq tyN1 y (triple q)) (.eq tyN1 y (ktmSucc (triple q)))) (kfmSubst0 sy div3Phi)) :=
    NDPrv.impE hC12Imp hqLeY (by rfl)
  have hC3Imp : NDPrv Footprint.muIPV G3 D3
      (.imp (kfmPrec q y)
        (.imp (.eq tyN1 y (ktmSucc (ktmSucc (triple q)))) (kfmSubst0 sy div3Phi))) :=
    ndFromNil D3 (NDPrv.erasedEq (by rfl)
      (ndInstArgs [q, y] (by rfl) (by rfl) div3Case3 (by rfl) (by rfl)))
  have hC3 : NDPrv Footprint.muIPV G3 D3
      (.imp (.eq tyN1 y (ktmSucc (ktmSucc (triple q)))) (kfmSubst0 sy div3Phi)) :=
    NDPrv.impE hC3Imp hqLeY (by rfl)
  let br1 : NDPrv Footprint.muIPV G3 (.eq tyN1 y (triple q) :: D3) (kfmSubst0 sy div3Phi) :=
    NDPrv.impE (NDPrv.weakHyp (fun _ h => List.mem_cons_of_mem _ h) hC12)
      (NDPrv.orI1 (psi := .eq tyN1 y (ktmSucc (triple q))) (by rfl)
        (NDPrv.hyp (idx := 0) (by rfl) (by rfl)))
      (by rfl)
  let D3_23 := .or (.eq tyN1 y (ktmSucc (triple q))) (.eq tyN1 y (ktmSucc (ktmSucc (triple q)))) :: D3
  let br2 : NDPrv Footprint.muIPV G3 (.eq tyN1 y (ktmSucc (triple q)) :: D3_23) (kfmSubst0 sy div3Phi) :=
    NDPrv.impE (NDPrv.weakHyp (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hC12)
      (NDPrv.orI2 (phi := .eq tyN1 y (triple q)) (by rfl)
        (NDPrv.hyp (idx := 0) (by rfl) (by rfl)))
      (by rfl)
  let br3 : NDPrv Footprint.muIPV G3 (.eq tyN1 y (ktmSucc (ktmSucc (triple q))) :: D3_23) (kfmSubst0 sy div3Phi) :=
    NDPrv.impE (NDPrv.weakHyp (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hC3)
      (NDPrv.hyp (idx := 0) (by rfl) (by rfl)) (by rfl)
  have hBr23 : NDPrv Footprint.muIPV G3 D3_23 (kfmSubst0 sy div3Phi) :=
    NDPrv.fpMono (by rfl)
      (NDPrv.orE (fp1 := Footprint.muIPV) (fp2 := Footprint.muIPV)
        (NDPrv.hyp (idx := 0) (by rfl) (by rfl)) br2 br3 (by rfl))
  have hPhiSy : NDPrv Footprint.muIPV G3 D3 (kfmSubst0 sy div3Phi) :=
    NDPrv.fpMono (by rfl)
      (NDPrv.orE (fp1 := Footprint.muIPV) (fp2 := Footprint.muIPV) hqDisj br1 hBr23 (by rfl))
  have hSyX : NDPrv Footprint.muIPV G3 D3 (.eq tyN1 sy x) :=
    ndEqSym x sy (NDPrv.hyp (idx := 1) (by rfl) (by rfl))
  have hPhiX3 : NDPrv Footprint.muIPV G3 D3 (kfmSubst0 x div3Phi) :=
    ndRewriteEq sy x div3Phi (kfmSubst0 x div3Phi) hSyX hPhiSy
  have hPhiX2 : NDPrv Footprint.muIPV G2 D2 (kfmSubst0 (.var 1) div3Phi) :=
    NDPrv.existsE (psi := kfmSubst0 (.var 1) div3Phi) (by rfl) (by rfl) hPhiY hPhiX3 (by rfl)
  exact NDPrv.impI (by rfl) (NDPrv.impI (by rfl) hPhiX2)

theorem div3_exists :
    NDPrv (Footprint.muISi2 1) [tyN1] [] div3Phi := by
  let G1 : Ctx := [tyN1, tyN1]
  let G2 : Ctx := [tyN1, tyN1, tyN1]
  let ihTy1 : KFm :=
    .forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 1))) div3Phi)
  let Delta1 : List KFm := [ihTy1, .sub tyN1 tyN1 (.var 0) (.var 1)]
  let DeltaB1 : List KFm := .eq tyN1 (.var 0) ktmZeroN1 :: Delta1
  have b1Prf : NDPrv Footprint.muIPV G1 DeltaB1 div3Phi :=
    let h0x := ndEqSym (.var 0) ktmZeroN1 (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
    let hZ : NDPrv Footprint.muIPV G1 DeltaB1 (kfmSubst0 ktmZeroN1 div3Phi) :=
      ndFromNil DeltaB1 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [] (by rfl) (by rfl) div3ZeroClosed (by rfl) (by rfl)))
    ndRewriteEq ktmZeroN1 (.var 0) div3Phi div3Phi h0x hZ
  let DeltaB2 : List KFm := .exists_ tyN1 (.eq tyN1 (.var 1) (ktmSucc (.var 0))) :: Delta1
  let Delta2 : List KFm := .eq tyN1 (.var 1) (ktmSucc (.var 0)) :: List.map kfmShift DeltaB2
  have b2Body : NDPrv Footprint.muIPV G2 Delta2 (kfmSubst0 (.var 1) div3Phi) :=
    let hStepImp : NDPrv Footprint.muIPV G2 Delta2
        (.imp (.forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 2))) div3Phi))
          (.imp (.eq tyN1 (.var 1) (ktmSucc (.var 0))) (kfmSubst0 (.var 1) div3Phi))) :=
      ndFromNil Delta2 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [.var 0, .var 1] (by rfl) (by rfl) div3IndStep (by rfl) (by rfl)))
    NDPrv.impE (NDPrv.impE hStepImp (NDPrv.hyp (idx := 1) (by rfl) (by rfl)) (by rfl))
      (NDPrv.hyp (idx := 0) (by rfl) (by rfl)) (by rfl)
  have b2Prf : NDPrv Footprint.muIPV G1 DeltaB2 div3Phi :=
    NDPrv.existsE (psi := div3Phi) (by rfl) (by rfl)
      (NDPrv.hyp (idx := 0) (by rfl) (by rfl)) b2Body (by rfl)
  have hCases : NDPrv Footprint.muIPV G1 Delta1
      (.or (.eq tyN1 (.var 0) ktmZeroN1) (.exists_ tyN1 (.eq tyN1 (.var 1) (ktmSucc (.var 0))))) :=
    ndFromNil Delta1 (NDPrv.erasedEq (by rfl)
      (ndInstArgs [.var 0] (by rfl) (by rfl) n1Cases (by rfl) (by rfl)))
  have hStepBody : NDPrv Footprint.muIPV G1 Delta1 div3Phi :=
    NDPrv.fpMono (by rfl)
      (NDPrv.orE (fp1 := Footprint.muIPV) (fp2 := Footprint.muIPV) hCases b1Prf b2Prf (by rfl))
  have hStep : NDPrv Footprint.muIPV [tyN1] []
      (.forall_ tyN1 (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.imp ihTy1 div3Phi))) :=
    NDPrv.forallI (by rfl) (NDPrv.impI (by rfl) (NDPrv.impI (by rfl) hStepBody))
  have hAxRaw : NDPrv (Footprint.muISi2 1) [tyN1] [] _ :=
    NDPrv.ax (a := .isi2Ind 1 tyN1 (.var 0) div3Phi) (by rfl) (by rfl)
  have hAx : NDPrv (Footprint.muISi2 1) [tyN1] []
      (.imp (.forall_ tyN1 (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.imp ihTy1 div3Phi)))
        (.forall_ tyN1 (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) div3Phi))) :=
    NDPrv.erasedEq (by rfl) hAxRaw
  have hAll : NDPrv (Footprint.muISi2 1) [tyN1] []
      (.forall_ tyN1 (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) div3Phi)) :=
    NDPrv.impE hAx hStep (by rfl)
  have hImpU : NDPrv (Footprint.muISi2 1) [tyN1] []
      (.imp (.sub tyN1 tyN1 (.var 0) (.var 0)) div3Phi) :=
    NDPrv.erasedEq (by rfl) (NDPrv.forallE (t := .var 0) (by rfl) hAll)
  exact NDPrv.fpMono (by rfl) (NDPrv.impE hImpU subReflN1 (by rfl))
