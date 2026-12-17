import MuPVLean
open MuPVLean

#print checkModule
#reduce checkKAxiom [tyN1, tyN1] (.n1AddZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, tyN1] (.n1MulZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (.n1MulSucc (.var 0) (.var 1))

def poly_f (x : KTm) : KTm := .add (.mul x x) x

def poly_root_kpt :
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
