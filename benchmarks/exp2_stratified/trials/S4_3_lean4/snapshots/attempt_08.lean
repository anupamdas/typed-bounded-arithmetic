import MuPVLean
open MuPVLean

#reduce checkKAxiom [tyN1] (.s1 (ktmSucc (.var 0)))
#reduce checkKAxiom [tyN1] (.s3L tyN1 (ktmSucc (.var 0)) .unit)
#reduce checkKAxiom [tyN1] (.s3L tyN1 (ktmZeroN1) .unit)
#reduce checkKAxiom [tyN1] (.s1 (.var 0))
#reduce fpJoin (Footprint.muISi2 1) Footprint.muPV
#reduce fpJoin (Footprint.muSi2 1) Footprint.muIPV
#reduce checkModule
  [ { ctx := [tyN1], goal := KFm.eq tyN1 (.var 0) (.var 0), budget := some Footprint.muIPV, proof := KProof.eqI (.var 0) }
  , { ctx := [tyN1], goal := KFm.eq tyN1 ktmZeroN1 ktmZeroN1, budget := some Footprint.muIPV, proof := KProof.lemma 0 [ktmZeroN1] } ]
#reduce checkModule
  [ { ctx := [tyN1], goal := KFm.eq tyN1 (.var 0) (.var 0), budget := some Footprint.muIPV, proof := KProof.eqI (.var 0) }
  , { ctx := [tyN1], goal := KFm.eq tyN1 (.var 0) (.var 0), budget := some Footprint.muIPV, proof := KProof.eqI (.var 0) }
  , { ctx := [tyN1], goal := KFm.eq tyN1 ktmZeroN1 ktmZeroN1, budget := some Footprint.muIPV, proof := KProof.lemma 0 [ktmZeroN1] } ]
#reduce checkModule
  [ { ctx := [tyN1], goal := KFm.eq tyN1 (.var 0) (.var 0), budget := some Footprint.muIPV, proof := KProof.eqI (.var 0) }
  , { ctx := [tyN1], goal := KFm.eq tyN1 (.var 0) (.var 0), budget := some Footprint.muIPV, proof := KProof.eqI (.var 0) }
  , { ctx := [tyN1], goal := KFm.eq tyN1 ktmZeroN1 ktmZeroN1, budget := some Footprint.muIPV, proof := KProof.lemma 1 [ktmZeroN1] } ]
#print KProof.eqE
#check @kfmLiftN
#check @ktmLiftN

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

def _probe_err : Nat := "probe"
