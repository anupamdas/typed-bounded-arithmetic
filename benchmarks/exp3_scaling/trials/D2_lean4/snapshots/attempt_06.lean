import MuPVLean
open MuPVLean

#print n1_le_succ
#reduce checkKAxiom [] KAxiom.n2Unit
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.n2Pair (.var 0) (.var 1))
#reduce checkKAxiom [tyN1] (KAxiom.n1AddZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1] (KAxiom.n1MulZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.n1MulSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1] (KAxiom.s1 (.var 0))
#reduce checkKAxiom [tyW2, tyTwo, tyW2] (KAxiom.s2 (.var 2) (.var 1) (.var 0))
#reduce checkKAxiom [tyN1, tyOne] (KAxiom.s3L tyN1 (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.s3R .one (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, unfoldMu fN1] (KAxiom.s4 fN1 (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, tyN1, tyN1] (KAxiom.s5Trans (.var 0) (.var 1) (.var 2))
#reduce checkKAxiom [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1))

def _probe : Nat := KAxiom.i1
