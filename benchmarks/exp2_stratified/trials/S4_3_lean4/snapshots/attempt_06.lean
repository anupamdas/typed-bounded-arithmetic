import MuPVLean
open MuPVLean

#print selectConstructiveIndAx
#print indHypAnte
#reduce checkKAxiom [tyN1] (.n1MulZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (.n1MulSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1] (.n2In fN1 (.inl .one tyN1 .unit))
#reduce checkKAxiom [tyN1] (.n2In fN1 (.inr .one tyN1 (.var 0)))
#reduce checkKAxiom [tyN1, tyN1] (.s5NormMono (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, tyN1] (.s5Trans (.var 0) (.var 1) (.var 0))
#reduce checkKAxiom [tyN1] (.si2Ind 1 tyN1 (.var 0) (kfmBExistsPrec tyN1 (.var 0) (.and (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.var 1)) (kfmNot (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (ktmSucc (.var 0))) (.var 1))))))
#reduce checkKAxiom [tyN1] (.isi2Ind 1 tyN1 (.var 0) (kfmBExistsPrec tyN1 (.var 0) (.and (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.var 1)) (kfmNot (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (ktmSucc (.var 0))) (.var 1))))))

def zero_sq_le_imp_entry : KThmEntry :=
  { ctx := [tyN1]
  , goal := (.sub tyN1 tyN1 ktmZeroN1 (.var 0)).imp (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0))
  , budget := some Footprint.muIPV
  , proof := KProof.impI (.sub tyN1 tyN1 ktmZeroN1 (.var 0))
      (KProof.eqE (.sub tyN1 tyN1 (.var 0) (.var 1))
        (mkEqSym tyN1 (.mul ktmZeroN1 ktmZeroN1) (KProof.ax (.n1MulZero ktmZeroN1)))
        (KProof.hyp 0)) }

def zero_sq_le : NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0)) :=
  NDPrv.impE (checkSingle_sound zero_sq_le_imp_entry Footprint.muIPV rfl (by rfl)) n1_le_zero rfl

def _probe_err : Nat := "probe"
