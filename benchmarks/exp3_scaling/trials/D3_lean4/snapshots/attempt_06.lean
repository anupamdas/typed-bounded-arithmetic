import MuPVLean
open MuPVLean

#print iterStepCand
#print checkEntry
#eval checkKAxiom [] KAxiom.n2Unit
#eval checkKAxiom [tyN1, tyN1] (KAxiom.n2Pair (.var 0) (.var 1))
#eval checkKAxiom [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1))
#eval checkKAxiom [tyN1, tyN1, tyN1] (KAxiom.s5Trans (.var 0) (.var 1) (.var 2))
#eval checkKAxiom [tyN1] (KAxiom.n1AddZero (.var 0))
#eval checkKAxiom [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1))
#eval inferKType [tyW2, tyN1] (KTm.iter (fList tyTwo) tyW2 (.var 0) (KTm.nil (fList tyTwo)) (.var 1))
#print inferKType

example : 1 = 2 := rfl
