import MuPVLean
open MuPVLean

#reduce (checkKAxiom [] KAxiom.n2Unit)
#reduce (checkKAxiom [tyN1, tyN1] (KAxiom.n2Pair (.var 0) (.var 1)))
#reduce (checkKAxiom [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1)))
#reduce (checkKAxiom [tyN1, tyN1, tyN1] (KAxiom.s5Trans (.var 0) (.var 1) (.var 2)))
#reduce (checkKAxiom [tyW2, unfoldMu (fList tyTwo)] (KAxiom.s4 (fList tyTwo) (.var 0) (.var 1)))
#print mkN1Ind

example : 1 = 2 := rfl
