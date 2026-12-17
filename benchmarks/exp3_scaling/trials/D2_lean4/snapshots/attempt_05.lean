import MuPVLean
open MuPVLean

#print inferKType._f
#print mkSubReflOfTy
#print mkN1Ind
#reduce checkKAxiom [] KAxiom.n2Unit
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.n2Pair (.var 0) (.var 1))
#reduce checkKAxiom [tyN1] (KAxiom.n1AddZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1] (KAxiom.n1MulZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.n1MulSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1))
#reduce checkKAxiom [tyW2] (KAxiom.d5One [tyW2] [KTm.var 0])
#reduce checkKAxiom [tyW2] (KAxiom.d5Var [tyW2] [KTm.var 0] 0 (.var 0))
#reduce checkKAxiom [tyTwo, tyW2] (KAxiom.d5Prod tyTwo (.var 0) [tyW2] [KTm.var 0] (.var 0) (.var 1))
#reduce checkKAxiom [tyW2] (KAxiom.d5SumL .one (tyTwo.prod (.var 0)) [tyW2] [KTm.var 0] .unit)
#reduce checkKAxiom [tyTwo, tyW2] (KAxiom.d5SumR .one (tyTwo.prod (.var 0)) [tyW2] [KTm.var 0] (KTm.pair (.var 0) (.var 1)))

def _probe : Nat := KAxiom.i1
