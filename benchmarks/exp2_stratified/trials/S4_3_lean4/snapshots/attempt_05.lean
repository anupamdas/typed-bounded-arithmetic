import MuPVLean
open MuPVLean

#print fN1
#print tyN1
#print mkN1Ind
#eval checkKAxiom [tyN1] (.n1AddZero (.var 0))
#eval checkKAxiom [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))
#eval checkKAxiom [tyN1] (.n1MulZero (.var 0))
#eval checkKAxiom [tyN1, tyN1] (.n1MulSucc (.var 0) (.var 1))
#eval checkKAxiom [tyN1] (.n2In fN1 (.in_ fN1 (KTm.inl .one tyN1 .unit)))
#eval checkKAxiom [tyN1] (.n2In fN1 (.inl .one tyN1 .unit))
#eval checkKAxiom [tyN1] (.n2In fN1 (.inr .one tyN1 (.var 0)))
#eval checkKAxiom [tyN1, tyN1] (.s4 fN1 (ktmSucc (.var 0)) (.inr .one tyN1 (.var 0)))
#eval checkKAxiom [tyN1, tyN1] (.s5Trans (.var 0) (.var 1) (.var 0))
#eval checkKAxiom [tyN1, tyN1] (.s5NormMono (.var 0) (.var 1))
#eval checkKAxiom [tyN1] (.subInd .intuitionistic tyN1 (.var 0) (.sub tyN1 tyN1 ktmZeroN1 (.var 0)))
#eval checkKAxiom [tyN1] (.si2Ind 1 tyN1 (.var 0) (kfmBExistsPrec tyN1 (.var 0) (.top)))
#eval checkKAxiom [tyN1] (.isi2Ind 1 tyN1 (.var 0) (kfmBExistsPrec tyN1 (.var 0) (.top)))

def _probe_err : Nat := "probe"
