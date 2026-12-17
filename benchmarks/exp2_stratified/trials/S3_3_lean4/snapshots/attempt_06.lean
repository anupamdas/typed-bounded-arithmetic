import MuPVLean
open MuPVLean

def poly_f (x : KTm) : KTm := .add (.mul x x) x

private theorem ndEqRefl (s : KTm)
    (hwf : checkModule [{ ctx := [], goal := .eq tyN1 s s, budget := some Footprint.muIPV, proof := .eqI s }] = true) :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 s s) :=
  checkSingle_sound
    { ctx := [], goal := .eq tyN1 s s, budget := some Footprint.muIPV, proof := .eqI s }
    Footprint.muIPV rfl hwf

private theorem ndEqTrans {s t u : KTm}
    (hwf : checkKFm [tyN1] (.eq tyN1 (ktmShift s) (.var 0)) = true)
    (heq1 : kfmEqErased (.eq tyN1 s t) (kfmSubst0 t (.eq tyN1 (ktmShift s) (.var 0))) = true)
    (heq2 : kfmEqErased (kfmSubst0 u (.eq tyN1 (ktmShift s) (.var 0))) (.eq tyN1 s u) = true)
    (h1 : NDPrv Footprint.muIPV [] [] (.eq tyN1 s t))
    (h2 : NDPrv Footprint.muIPV [] [] (.eq tyN1 t u)) :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 s u) :=
  NDPrv.fpMono (by rfl)
    (NDPrv.erasedEq heq2
      (NDPrv.eqE hwf h2 h1 heq1))

private theorem ndCong (template s t : KTm)
    (hwf : checkKFm [tyN1] (.eq tyN1 (ktmShift (ktmSubst0 s template)) template) = true)
    (hrefl : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ktmSubst0 s template) (ktmSubst0 s template)))
    (heq1 : kfmEqErased (.eq tyN1 (ktmSubst0 s template) (ktmSubst0 s template))
                        (kfmSubst0 s (.eq tyN1 (ktmShift (ktmSubst0 s template)) template)) = true)
    (heq2 : kfmEqErased (kfmSubst0 t (.eq tyN1 (ktmShift (ktmSubst0 s template)) template))
                        (.eq tyN1 (ktmSubst0 s template) (ktmSubst0 t template)) = true)
    (h : NDPrv Footprint.muIPV [] [] (.eq tyN1 s t)) :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (ktmSubst0 s template) (ktmSubst0 t template)) :=
  NDPrv.fpMono (by rfl)
    (NDPrv.erasedEq heq2
      (NDPrv.eqE hwf h hrefl heq1))

theorem poly_f_zero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f ktmZeroN1) ktmZeroN1) :=
  let h1 : NDPrv Footprint.muIPV [] [] (.eq tyN1 ((ktmZeroN1.mul ktmZeroN1).add ktmZeroN1) (ktmZeroN1.mul ktmZeroN1)) :=
    ndInstArgs [ktmZeroN1.mul ktmZeroN1] rfl rfl n1_add_zero_r rfl rfl
  let h2 : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ktmZeroN1.mul ktmZeroN1) ktmZeroN1) :=
    checkSingle_sound
      { ctx := []
        goal := .eq tyN1 (ktmZeroN1.mul ktmZeroN1) ktmZeroN1
        budget := some Footprint.muIPV
        proof := .ax (.n1MulZero ktmZeroN1) }
      Footprint.muIPV rfl (by rfl)
  ndEqTrans (by rfl) (by rfl) (by rfl) h1 h2

theorem poly_f_one :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f (ktmSucc ktmZeroN1)) (ktmSucc (ktmSucc ktmZeroN1))) :=
  let one := ktmSucc ktmZeroN1
  let two := ktmSucc one
  -- 1 * 1 = (0 * 1) + 1
  let hMulSucc : NDPrv Footprint.muIPV [] [] (.eq tyN1 (one.mul one) ((ktmZeroN1.mul one).add one)) :=
    checkSingle_sound
      { ctx := []
        goal := .eq tyN1 (one.mul one) ((ktmZeroN1.mul one).add one)
        budget := some Footprint.muIPV
        proof := .ax (.n1MulSucc ktmZeroN1 one) }
      Footprint.muIPV rfl (by rfl)
  -- 0 * 1 = 0
  let hMulZero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ktmZeroN1.mul one) ktmZeroN1) :=
    checkSingle_sound
      { ctx := []
        goal := .eq tyN1 (ktmZeroN1.mul one) ktmZeroN1
        budget := some Footprint.muIPV
        proof := .ax (.n1MulZero one) }
      Footprint.muIPV rfl (by rfl)
  -- (0 * 1) + 1 = 0 + 1
  let hStep3 : NDPrv Footprint.muIPV [] [] (.eq tyN1 ((ktmZeroN1.mul one).add one) (ktmZeroN1.add one)) :=
    ndCong ((KTm.var 0).add one) (ktmZeroN1.mul one) ktmZeroN1 (by rfl) (ndEqRefl _ (by rfl)) (by rfl) (by rfl) hMulZero
  -- 0 + 1 = 1 + 0
  let hComm : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ktmZeroN1.add one) (one.add ktmZeroN1)) :=
    ndInstArgs [ktmZeroN1, one] rfl rfl n1_add_comm rfl rfl
  -- 1 + 0 = 1
  let hAddZero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (one.add ktmZeroN1) one) :=
    ndInstArgs [one] rfl rfl n1_add_zero_r rfl rfl
  -- 1 * 1 = 1
  let hMulOne : NDPrv Footprint.muIPV [] [] (.eq tyN1 (one.mul one) one) :=
    ndEqTrans (by rfl) (by rfl) (by rfl) hMulSucc
      (ndEqTrans (by rfl) (by rfl) (by rfl) hStep3
        (ndEqTrans (by rfl) (by rfl) (by rfl) hComm hAddZero))
  -- (1 * 1) + 1 = 1 + 1
  let hAddOneL : NDPrv Footprint.muIPV [] [] (.eq tyN1 ((one.mul one).add one) (one.add one)) :=
    ndCong ((KTm.var 0).add one) (one.mul one) one (by rfl) (ndEqRefl _ (by rfl)) (by rfl) (by rfl) hMulOne
  -- 1 + 1 = S (1 + 0)
  let hAddSucc : NDPrv Footprint.muIPV [] [] (.eq tyN1 (one.add one) (ktmSucc (one.add ktmZeroN1))) :=
    ndInstArgs [one, ktmZeroN1] rfl rfl n1_add_succ_r rfl rfl
  -- S (1 + 0) = S 1 = two
  let hSuccZero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ktmSucc (one.add ktmZeroN1)) two) :=
    ndCong (ktmSucc (.var 0)) (one.add ktmZeroN1) one (by rfl) (ndEqRefl _ (by rfl)) (by rfl) (by rfl) hAddZero
  ndEqTrans (by rfl) (by rfl) (by rfl) hAddOneL
    (ndEqTrans (by rfl) (by rfl) (by rfl) hAddSucc hSuccZero)

theorem poly_root_kpt :
    NDPrv Footprint.muPV [tyN1, tyN1] []
      (.exists_ tyN1 (.forall_ tyN1 (.imp (.eq tyN1 (poly_f (.var 0)) (.var 2))
                                         (.eq tyN1 (poly_f (.var 1)) (.var 2))))) :=
  let goalBody : KFm :=
    .forall_ tyN1 (.imp (.eq tyN1 (poly_f (.var 0)) (.var 2))
                        (.eq tyN1 (poly_f (.var 1)) (.var 2)))
  let goal : KFm := .exists_ tyN1 goalBody
  let goalBodyShift : KFm :=
    match kfmShift goal with
    | .exists_ _ b => b
    | _ => goalBody
  let exRoot : KFm := .exists_ tyN1 (.eq tyN1 (poly_f (.var 0)) (.var 1))
  let pLeft : KProof :=
    .existsE goal (.hyp 0)
      (.existsI tyN1 goalBodyShift (.var 0)
        (.forallI tyN1
          (.impI (.eq tyN1 (poly_f (.var 0)) (.var 2))
            (.hyp 1))))
  let pRight : KProof :=
    .existsI tyN1 goalBody ktmZeroN1
      (.forallI tyN1
        (.impI (.eq tyN1 (poly_f (.var 0)) (.var 1))
          (.botE (.eq tyN1 (poly_f ktmZeroN1) (.var 1))
            (.impE (.hyp 1)
              (.existsI tyN1 (.eq tyN1 (poly_f (.var 0)) (.var 2)) (.var 0) (.hyp 0))))))
  checkSingle_sound
    { ctx := [tyN1, tyN1]
      goal := goal
      budget := some Footprint.muPV
      proof := .orE (.lem exRoot) pLeft pRight }
    Footprint.muPV rfl (by rfl)
