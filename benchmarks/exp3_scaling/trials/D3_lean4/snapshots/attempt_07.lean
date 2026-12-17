import MuPVLean
open MuPVLean

#print inferKType._f

example : checkKAxiom [] KAxiom.n2Unit = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n2Pair (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyN1, tyN1, tyN1] (KAxiom.s5Trans (.var 0) (.var 1) (.var 2)) = none := rfl
example : checkKAxiom [tyN1] (KAxiom.n1AddZero (.var 0)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyW2, unfoldMu (fList tyTwo)] (KAxiom.s4 (fList tyTwo) (.var 0) (.var 1)) = none := rfl
