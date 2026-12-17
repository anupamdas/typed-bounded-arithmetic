import MuPVLean
open MuPVLean

#print iterStepCand
#print inferKType
#print checkModuleGo._f
#print ktmZeroN1
#print ktmSucc

example : checkKAxiom [] KAxiom.n2Unit = none := by rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n2Pair (.var 0) (.var 1)) = none := by rfl
example : checkKAxiom [tyN1] (KAxiom.n1AddZero (.var 0)) = none := by rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1)) = none := by rfl
example : checkKAxiom [tyN1] (KAxiom.n1MulZero (.var 0)) = none := by rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1MulSucc (.var 0) (.var 1)) = none := by rfl
