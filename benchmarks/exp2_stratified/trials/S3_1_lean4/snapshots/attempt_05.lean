import MuPVLean
open MuPVLean

#print checkModuleGo
#print iterStepCand
#print inferKType

#eval checkKAxiom [tyTwo, tyN1, tyW2] (.n2Unit)
#eval checkKAxiom [tyTwo, tyN1, tyW2] (.n2Pair (.var 0) (.var 1))
#eval checkKAxiom [tyTwo, tyN1, tyW2] (.s1 (.var 1))
#eval checkKAxiom [tyTwo, tyN1, tyW2] (.s2 (.var 1) (.var 0) (.var 2))
#eval checkKAxiom [tyTwo, tyN1, tyW2] (.s3L tyN1 (.var 0) (.var 1))
#eval checkKAxiom [tyTwo, tyN1, tyW2] (.s3R tyTwo (.var 0) (.var 1))
#eval checkKAxiom [tyTwo, tyN1, tyW2] (.s4 (fList tyTwo) (.var 2) (.var 2))
#eval checkKAxiom [tyN1, tyN1, tyN1] (.s5Trans (.var 0) (.var 1) (.var 2))
#eval checkKAxiom [tyW2, tyW2] (.s5NormMono (.var 0) (.var 1))
#eval checkKAxiom [tyTwo, tyW2] (.d5SumR Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [.var 1] (.pair (.var 0) (.var 1)))
#eval checkKAxiom [tyTwo, tyW2] (.d5Prod tyTwo (Ty.var 0) [tyW2] [.var 1] (.var 0) (.var 1))

def _probe_stop : Nat := "stop"
