import MuPVLean
open MuPVLean

#reduce (checkKAxiom [tyW2] (KAxiom.d5One [tyW2] [KTm.var 0]))
#reduce (checkKAxiom [tyTwo, tyW2] (KAxiom.d5Prod tyTwo (Ty.var 0) [tyW2] [KTm.var 0] (.var 0) (.var 1)))
#reduce (checkKAxiom [tyW2] (KAxiom.d5SumL Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [KTm.var 0] KTm.unit))
#reduce (checkKAxiom [tyTwo, tyW2] (KAxiom.d5SumR Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [KTm.var 0] ((KTm.var 0).pair (.var 1))))
#reduce (checkKAxiom [tyW2] (KAxiom.d5Var [tyW2] [KTm.var 0] 0 (.var 0)))
#reduce (checkKAxiom [tyN1] (KAxiom.s3L tyN1 (.var 0) KTm.unit))

example : 1 = 2 := rfl
