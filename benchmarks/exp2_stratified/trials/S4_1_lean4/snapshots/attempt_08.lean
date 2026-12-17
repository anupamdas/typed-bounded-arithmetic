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

private def div3Body (n q : KTm) : KFm :=
  .or (.eq tyN1 n (triple q))
    (.or (.eq tyN1 n (ktmSucc (triple q)))
      (.eq tyN1 n (ktmSucc (ktmSucc (triple q)))))

private def div3Phi : KFm :=
  kfmBExistsPrec tyN1 (.var 0) (div3Body (.var 1) (.var 0))

private theorem div3ZeroClosed :
    NDPrv Footprint.muIPV [] [] (kfmSubst0 ktmZeroN1 div3Phi) := by
  have hSub0 : NDPrv Footprint.muIPV [] [] (.sub tyN1 tyN1 ktmZeroN1 ktmZeroN1) :=
    NDPrv.erasedEq (by rfl)
      (ndInstArgs [ktmZeroN1] (by rfl) (by rfl) subReflN1 (by rfl) (by rfl))
  have hNormImp : NDPrv Footprint.muIPV [] []
      (.imp (.sub tyN1 tyN1 ktmZeroN1 ktmZeroN1) (kfmPrec ktmZeroN1 ktmZeroN1)) :=
    ndAx (.s5NormMono ktmZeroN1 ktmZeroN1)
  have hPrec0 : NDPrv Footprint.muIPV [] [] (kfmPrec ktmZeroN1 ktmZeroN1) :=
    NDPrv.impE hNormImp hSub0 (by rfl)
  have hAdd0 : NDPrv Footprint.muIPV [] [] (.eq tyN1 (.add ktmZeroN1 ktmZeroN1) ktmZeroN1) :=
    NDPrv.erasedEq (by rfl)
      (ndInstArgs [ktmZeroN1] (by rfl) (by rfl) n1_add_zero_r (by rfl) (by rfl))
  have hTripleL : NDPrv Footprint.muIPV [] []
      (.eq tyN1 (triple ktmZeroN1) (.add ktmZeroN1 ktmZeroN1)) :=
    ndCong (.add (.var 0) ktmZeroN1) (.add ktmZeroN1 ktmZeroN1) ktmZeroN1
      (triple ktmZeroN1) (.add ktmZeroN1 ktmZeroN1) hAdd0
  have hTripleEq : NDPrv Footprint.muIPV [] [] (.eq tyN1 (triple ktmZeroN1) ktmZeroN1) :=
    ndEqTrans _ _ _ hTripleL hAdd0
  have hZeroEqTriple : NDPrv Footprint.muIPV [] [] (.eq tyN1 ktmZeroN1 (triple ktmZeroN1)) :=
    ndEqSym _ _ hTripleEq
  have hBody : NDPrv Footprint.muIPV [] [] (div3Body ktmZeroN1 ktmZeroN1) :=
    NDPrv.orI1 (by rfl) hZeroEqTriple
  exact NDPrv.existsI (t := ktmZeroN1) (by rfl) (by rfl) (by rfl)
    (NDPrv.andI hPrec0 hBody) (by rfl)

private theorem succNormClosed :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (ktmSucc (KTm.var 0)).norm (ktmSucc (ktmSucc (KTm.var 0).norm))) := by
  let x : KTm := .var 0
  have h1 : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (ktmSucc x).norm (ktmSucc (KTm.inr .one tyN1 x).norm)) :=
    ndAx (.n2In fN1 (KTm.inr .one tyN1 x))
  have h2 : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (KTm.inr .one tyN1 x).norm (ktmSucc x.norm)) :=
    ndAx (.n2Inr .one x)
  have h2s : NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (ktmSucc (KTm.inr .one tyN1 x).norm) (ktmSucc (ktmSucc x.norm))) :=
    ndSuccCong _ _ h2
  exact ndEqTrans _ _ _ h1 h2s

theorem div3_exists :
    NDPrv (Footprint.muISi2 1) [tyN1] [] div3Phi := by
  let G1 : Ctx := [tyN1, tyN1]
  let G2 : Ctx := [tyN1, tyN1, tyN1]
  let G3 : Ctx := [tyN1, tyN1, tyN1, tyN1]
  let ihTy1 : KFm :=
    .forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 1))) div3Phi)
  let Delta1 : List KFm := [ihTy1, .sub tyN1 tyN1 (.var 0) (.var 1)]
  -- Branch 1 (x = 0) in G1, Delta_b1:
  let DeltaB1 : List KFm := .eq tyN1 (.var 0) ktmZeroN1 :: Delta1
  have b1Prf : NDPrv Footprint.muIPV G1 DeltaB1 div3Phi :=
    let hx0 : NDPrv Footprint.muIPV G1 DeltaB1 (.eq tyN1 (.var 0) ktmZeroN1) :=
      NDPrv.hyp (idx := 0) (by rfl) (by rfl)
    let h0x : NDPrv Footprint.muIPV G1 DeltaB1 (.eq tyN1 ktmZeroN1 (.var 0)) :=
      ndEqSym (.var 0) ktmZeroN1 hx0
    let hDiv3Zero : NDPrv Footprint.muIPV G1 DeltaB1 (kfmSubst0 ktmZeroN1 div3Phi) :=
      ndFromNil DeltaB1 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [] (by rfl) (by rfl) div3ZeroClosed (by rfl) (by rfl)))
    ndRewriteEq ktmZeroN1 (.var 0) div3Phi div3Phi h0x hDiv3Zero
  -- Branch 2 (exists y, x = S y) in G2, Delta2:
  let Delta2 : List KFm :=
    .eq tyN1 (.var 1) (ktmSucc (.var 0)) :: List.map kfmShift Delta1
  let y2 : KTm := .var 0
  let x2 : KTm := .var 1
  have hPhiY : NDPrv Footprint.muIPV G2 Delta2 div3Phi :=
    let hIh : NDPrv Footprint.muIPV G2 Delta2
        (.forall_ tyN1 (.imp (.sub tyN1 (.sum .one tyN1) (.var 0) (.out (.var 2))) div3Phi)) :=
      NDPrv.hyp (idx := 1) (by rfl) (by rfl)
    let hIhY : NDPrv Footprint.muIPV G2 Delta2
        (.imp (.sub tyN1 (.sum .one tyN1) y2 (.out x2)) div3Phi) :=
      NDPrv.erasedEq (by rfl) (NDPrv.forallE (t := y2) (by rfl) hIh)
    let hYRefl : NDPrv Footprint.muIPV G2 Delta2 (.sub tyN1 tyN1 y2 y2) :=
      ndFromNil Delta2 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [y2] (by rfl) (by rfl) subReflN1 (by rfl) (by rfl)))
    let hS3RAx : NDPrv Footprint.muIPV G2 Delta2
        (.and (.imp (.sub tyN1 (.sum .one tyN1) y2 (KTm.inr .one tyN1 y2)) (.or .bot (.sub tyN1 tyN1 y2 y2)))
              (.imp (.or .bot (.sub tyN1 tyN1 y2 y2)) (.sub tyN1 (.sum .one tyN1) y2 (KTm.inr .one tyN1 y2)))) :=
      ndAx (.s3R .one y2 y2)
    let hS3R := NDPrv.andE2 hS3RAx
    let hYOr : NDPrv Footprint.muIPV G2 Delta2 (.or .bot (.sub tyN1 tyN1 y2 y2)) :=
      NDPrv.orI2 (by rfl) hYRefl
    let hYInr : NDPrv Footprint.muIPV G2 Delta2 (.sub tyN1 (.sum .one tyN1) y2 (KTm.inr .one tyN1 y2)) :=
      NDPrv.impE hS3R hYOr (by rfl)
    let hxSy : NDPrv Footprint.muIPV G2 Delta2 (.eq tyN1 x2 (ktmSucc y2)) :=
      NDPrv.hyp (idx := 0) (by rfl) (by rfl)
    let hOutXOutSy : NDPrv Footprint.muIPV G2 Delta2 (.eq (.sum .one tyN1) (.out x2) (.out (ktmSucc y2))) :=
      ndCong (.out (.var 0)) x2 (ktmSucc y2) (.out x2) (.out (ktmSucc y2)) hxSy
    let hOutSyInr : NDPrv Footprint.muIPV G2 Delta2
        (.eq (.sum .one tyN1) (.out (ktmSucc y2)) (KTm.inr .one tyN1 y2)) :=
      ndAx (.d4Beta fN1 (KTm.inr .one tyN1 y2))
    let hOutXInr : NDPrv Footprint.muIPV G2 Delta2
        (.eq (.sum .one tyN1) (.out x2) (KTm.inr .one tyN1 y2)) :=
      ndEqTrans _ _ _ hOutXOutSy hOutSyInr
    let hInrOutX : NDPrv Footprint.muIPV G2 Delta2
        (.eq (.sum .one tyN1) (KTm.inr .one tyN1 y2) (.out x2)) :=
      ndEqSym _ _ hOutXInr
    let hYOutX : NDPrv Footprint.muIPV G2 Delta2 (.sub tyN1 (.sum .one tyN1) y2 (.out x2)) :=
      ndRewriteEq (KTm.inr .one tyN1 y2) (.out x2)
        (.sub tyN1 (.sum .one tyN1) (ktmShift y2) (.var 0))
        (.sub tyN1 (.sum .one tyN1) y2 (.out x2))
        hInrOutX hYInr
    NDPrv.impE hIhY hYOutX (by rfl)
  -- Unpack hPhiY in G3, Delta3:
  let q3 : KTm := .var 0
  let y3 : KTm := .var 1
  let x3 : KTm := .var 2
  let sy3 : KTm := ktmSucc y3
  let Delta3 : List KFm :=
    .and (kfmPrec q3 y3) (div3Body y3 q3) :: List.map kfmShift Delta2
  have hPhiSy3 : NDPrv Footprint.muIPV G3 Delta3 (kfmSubst0 sy3 div3Phi) :=
    let hqAnd : NDPrv Footprint.muIPV G3 Delta3 (.and (kfmPrec q3 y3) (div3Body y3 q3)) :=
      NDPrv.hyp (idx := 0) (by rfl) (by rfl)
    let hqLeY : NDPrv Footprint.muIPV G3 Delta3 (kfmPrec q3 y3) := NDPrv.andE1 hqAnd
    let hqDisj : NDPrv Footprint.muIPV G3 Delta3 (div3Body y3 q3) := NDPrv.andE2 hqAnd
    -- q <=prec S y
    let hyLeSy : NDPrv Footprint.muIPV G3 Delta3 (.sub tyN1 tyN1 y3 sy3) :=
      ndFromNil Delta3 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [y3] (by rfl) (by rfl) n1_le_succ (by rfl) (by rfl)))
    let hNormMonoImp : NDPrv Footprint.muIPV G3 Delta3 (.imp (.sub tyN1 tyN1 y3 sy3) (kfmPrec y3 sy3)) :=
      ndAx (.s5NormMono y3 sy3)
    let hyNormLe : NDPrv Footprint.muIPV G3 Delta3 (kfmPrec y3 sy3) :=
      NDPrv.impE hNormMonoImp hyLeSy (by rfl)
    let hTransImp : NDPrv Footprint.muIPV G3 Delta3
        (.imp (.and (kfmPrec q3 y3) (kfmPrec y3 sy3)) (kfmPrec q3 sy3)) :=
      ndAx (.s5Trans q3.norm y3.norm sy3.norm)
    let hqLeSy : NDPrv Footprint.muIPV G3 Delta3 (kfmPrec q3 sy3) :=
      NDPrv.impE hTransImp (NDPrv.andI hqLeY hyNormLe) (by rfl)
    -- S q <=prec S y
    let hMonoImp1 : NDPrv Footprint.muIPV G3 Delta3
        (.imp (kfmPrec q3 y3) (.sub tyN1 tyN1 (ktmSucc q3.norm) (ktmSucc y3.norm))) :=
      ndFromNil Delta3 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [q3.norm, y3.norm] (by rfl) (by rfl) n1_succ_le_mono (by rfl) (by rfl)))
    let hSuccMono1 : NDPrv Footprint.muIPV G3 Delta3 (.sub tyN1 tyN1 (ktmSucc q3.norm) (ktmSucc y3.norm)) :=
      NDPrv.impE hMonoImp1 hqLeY (by rfl)
    let hMonoImp2 : NDPrv Footprint.muIPV G3 Delta3
        (.imp (.sub tyN1 tyN1 (ktmSucc q3.norm) (ktmSucc y3.norm))
              (.sub tyN1 tyN1 (ktmSucc (ktmSucc q3.norm)) (ktmSucc (ktmSucc y3.norm)))) :=
      ndFromNil Delta3 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [ktmSucc q3.norm, ktmSucc y3.norm] (by rfl) (by rfl) n1_succ_le_mono (by rfl) (by rfl)))
    let hSuccMono2 : NDPrv Footprint.muIPV G3 Delta3
        (.sub tyN1 tyN1 (ktmSucc (ktmSucc q3.norm)) (ktmSucc (ktmSucc y3.norm))) :=
      NDPrv.impE hMonoImp2 hSuccMono1 (by rfl)
    let hSqNorm : NDPrv Footprint.muIPV G3 Delta3 (.eq tyN1 (ktmSucc q3).norm (ktmSucc (ktmSucc q3.norm))) :=
      ndFromNil Delta3 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [q3] (by rfl) (by rfl) succNormClosed (by rfl) (by rfl)))
    let hSyNorm : NDPrv Footprint.muIPV G3 Delta3 (.eq tyN1 sy3.norm (ktmSucc (ktmSucc y3.norm))) :=
      ndFromNil Delta3 (NDPrv.erasedEq (by rfl)
        (ndInstArgs [y3] (by rfl) (by rfl) succNormClosed (by rfl) (by rfl)))
    let hSqNormSym : NDPrv Footprint.muIPV G3 Delta3 (.eq tyN1 (ktmSucc (ktmSucc q3.norm)) (ktmSucc q3).norm) :=
      ndEqSym _ _ hSqNorm
    let hSyNormSym : NDPrv Footprint.muIPV G3 Delta3 (.eq tyN1 (ktmSucc (ktmSucc y3.norm)) sy3.norm) :=
      ndEqSym _ _ hSyNorm
    let hSqLe1 : NDPrv Footprint.muIPV G3 Delta3 (.sub tyN1 tyN1 (ktmSucc q3).norm (ktmSucc (ktmSucc y3.norm))) :=
      ndRewriteEq (ktmSucc (ktmSucc q3.norm)) (ktmSucc q3).norm
        (.sub tyN1 tyN1 (.var 0) (ktmShift (ktmSucc (ktmSucc y3.norm))))
        (.sub tyN1 tyN1 (ktmSucc q3).norm (ktmSucc (ktmSucc y3.norm)))
        hSqNormSym hSuccMono2
    let hSqLeSy : NDPrv Footprint.muIPV G3 Delta3 (kfmPrec (ktmSucc q3) sy3) :=
      ndRewriteEq (ktmSucc (ktmSucc y3.norm)) sy3.norm
        (.sub tyN1 tyN1 (ktmShift (ktmSucc q3).norm) (.var 0))
        (kfmPrec (ktmSucc q3) sy3)
        hSyNormSym hSqLe1
    -- Case 1: y = 3q
    let D3c1 := .eq tyN1 y3 (triple q3) :: Delta3
    let c1Prf : NDPrv Footprint.muIPV G3 D3c1 (kfmSubst0 sy3 div3Phi) :=
      let hEq : NDPrv Footprint.muIPV G3 D3c1 (.eq tyN1 sy3 (ktmSucc (triple q3))) :=
        ndSuccCong y3 (triple q3) (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
      let hInner : NDPrv Footprint.muIPV G3 D3c1
          (.or (.eq tyN1 sy3 (ktmSucc (triple q3))) (.eq tyN1 sy3 (ktmSucc (ktmSucc (triple q3))))) :=
        NDPrv.orI1 (by rfl) hEq
      let hBody : NDPrv Footprint.muIPV G3 D3c1 (div3Body sy3 q3) :=
        NDPrv.orI2 (by rfl) hInner
      let hLe1 : NDPrv Footprint.muIPV G3 D3c1 (kfmPrec q3 sy3) :=
        NDPrv.weakHyp (fun _ hd => List.mem_cons_of_mem _ hd) hqLeSy
      NDPrv.existsI (t := q3) (by rfl) (by rfl) (by rfl) (NDPrv.andI hLe1 hBody) (by rfl)
    -- Case 2: y = S(3q)
    let D3c2 := .eq tyN1 y3 (ktmSucc (triple q3)) :: Delta3
    let c2Prf : NDPrv Footprint.muIPV G3 D3c2 (kfmSubst0 sy3 div3Phi) :=
      let hEq : NDPrv Footprint.muIPV G3 D3c2 (.eq tyN1 sy3 (ktmSucc (ktmSucc (triple q3)))) :=
        ndSuccCong y3 (ktmSucc (triple q3)) (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
      let hInner : NDPrv Footprint.muIPV G3 D3c2
          (.or (.eq tyN1 sy3 (ktmSucc (triple q3))) (.eq tyN1 sy3 (ktmSucc (ktmSucc (triple q3))))) :=
        NDPrv.orI2 (by rfl) hEq
      let hBody : NDPrv Footprint.muIPV G3 D3c2 (div3Body sy3 q3) :=
        NDPrv.orI2 (by rfl) hInner
      let hLe2 : NDPrv Footprint.muIPV G3 D3c2 (kfmPrec q3 sy3) :=
        NDPrv.weakHyp (fun _ hd => List.mem_cons_of_mem _ hd) hqLeSy
      NDPrv.existsI (t := q3) (by rfl) (by rfl) (by rfl) (NDPrv.andI hLe2 hBody) (by rfl)
    -- Case 3: y = S(S(3q))
    let D3c3 := .eq tyN1 y3 (ktmSucc (ktmSucc (triple q3))) :: Delta3
    let c3Prf : NDPrv Footprint.muIPV G3 D3c3 (kfmSubst0 sy3 div3Phi) :=
      let hEq1 : NDPrv Footprint.muIPV G3 D3c3 (.eq tyN1 sy3 (ktmSucc (ktmSucc (ktmSucc (triple q3))))) :=
        ndSuccCong y3 (ktmSucc (ktmSucc (triple q3))) (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
      let hTripSucc : NDPrv Footprint.muIPV G3 D3c3
          (.eq tyN1 (triple (ktmSucc q3)) (ktmSucc (ktmSucc (ktmSucc (triple q3))))) :=
        ndFromNil D3c3 (NDPrv.erasedEq (by rfl)
          (ndInstArgs [q3] (by rfl) (by rfl) triple_succ (by rfl) (by rfl)))
      let hTripSym := ndEqSym _ _ hTripSucc
      let hEq : NDPrv Footprint.muIPV G3 D3c3 (.eq tyN1 sy3 (triple (ktmSucc q3))) :=
        ndEqTrans _ _ _ hEq1 hTripSym
      let hBody : NDPrv Footprint.muIPV G3 D3c3 (div3Body sy3 (ktmSucc q3)) :=
        NDPrv.orI1 (by rfl) hEq
      let hLe3 : NDPrv Footprint.muIPV G3 D3c3 (kfmPrec (ktmSucc q3) sy3) :=
        NDPrv.weakHyp (fun _ hd => List.mem_cons_of_mem _ hd) hSqLeSy
      NDPrv.existsI (t := ktmSucc q3) (by rfl) (by rfl) (by rfl) (NDPrv.andI hLe3 hBody) (by rfl)
    -- Combine 3 cases
    let c23Prf : NDPrv Footprint.muIPV G3
        (.or (.eq tyN1 y3 (ktmSucc (triple q3))) (.eq tyN1 y3 (ktmSucc (ktmSucc (triple q3)))) :: Delta3)
        (kfmSubst0 sy3 div3Phi) :=
      NDPrv.orE (NDPrv.hyp (idx := 0) (by rfl) (by rfl))
        (NDPrv.weakHyp (fun _ hd => (List.mem_cons.mp hd).elim
          (fun h => List.mem_cons.mpr (.inl h))
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) c2Prf)
        (NDPrv.weakHyp (fun _ hd => (List.mem_cons.mp hd).elim
          (fun h => List.mem_cons.mpr (.inl h))
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) c3Prf)
        (by rfl)
    NDPrv.fpMono (by rfl)
      (NDPrv.orE (fp1 := Footprint.muIPV) (fp2 := Footprint.muIPV) hqDisj c1Prf c23Prf (by rfl))
  -- Rewrite S y -> x in G3, Delta3:
  have hPhiX3 : NDPrv Footprint.muIPV G3 Delta3 (kfmSubst0 x3 div3Phi) :=
    let hxSy3 : NDPrv Footprint.muIPV G3 Delta3 (.eq tyN1 x3 sy3) :=
      NDPrv.hyp (idx := 1) (by rfl) (by rfl)
    let hSyX3 : NDPrv Footprint.muIPV G3 Delta3 (.eq tyN1 sy3 x3) :=
      ndEqSym x3 sy3 hxSy3
    ndRewriteEq sy3 x3 div3Phi (kfmSubst0 x3 div3Phi) hSyX3 hPhiSy3
  -- Close existsE for q:
  have b2Prf : NDPrv Footprint.muIPV G2 Delta2 (kfmSubst0 x2 div3Phi) :=
    NDPrv.existsE (psi := kfmSubst0 x2 div3Phi) (by rfl) (by rfl) hPhiY hPhiX3 (by rfl)
  -- Close existsE for y in G1, DeltaB2:
  let DeltaB2 : List KFm :=
    .exists_ tyN1 (.eq tyN1 (.var 1) (ktmSucc (.var 0))) :: Delta1
  have b2PrfW : NDPrv Footprint.muIPV G2
      (.eq tyN1 (.var 1) (ktmSucc (.var 0)) :: List.map kfmShift DeltaB2) (kfmSubst0 x2 div3Phi) :=
    NDPrv.weakHyp (fun _ hd => (List.mem_cons.mp hd).elim
      (fun h => List.mem_cons.mpr (.inl h))
      (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) b2Prf
  have b2Closed : NDPrv Footprint.muIPV G1 DeltaB2 div3Phi :=
    NDPrv.existsE (psi := div3Phi) (by rfl) (by rfl)
      (NDPrv.hyp (idx := 0) (by rfl) (by rfl)) b2PrfW (by rfl)
  -- Combine Branch 1 and Branch 2 via n1Cases:
  have hCases : NDPrv Footprint.muIPV G1 Delta1
      (.or (.eq tyN1 (.var 0) ktmZeroN1) (.exists_ tyN1 (.eq tyN1 (.var 1) (ktmSucc (.var 0))))) :=
    ndFromNil Delta1 (NDPrv.erasedEq (by rfl)
      (ndInstArgs [.var 0] (by rfl) (by rfl) n1Cases (by rfl) (by rfl)))
  have hStepBody : NDPrv Footprint.muIPV G1 Delta1 div3Phi :=
    NDPrv.orE hCases b1Prf b2Closed (by rfl)
  have hStep : NDPrv Footprint.muIPV [tyN1] []
      (.forall_ tyN1 (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.imp ihTy1 div3Phi))) :=
    NDPrv.forallI (by rfl) (NDPrv.impI (by rfl) (NDPrv.impI (by rfl) hStepBody))
  -- Apply isi2Ind 1 tyN1 (.var 0) div3Phi:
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
