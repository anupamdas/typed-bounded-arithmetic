import MuPVLean
open MuPVLean

#print EntryValid
#print inferKType

example : checkKAxiom [.sum .one tyN1, tyN1] (KAxiom.i1 fN1 tyN1 (.var 0) ktmZeroN1 (.var 1)) = none := rfl
example : checkKAxiom [tyN1] (KAxiom.i1 fN1 tyN1 (.inl .one tyN1 .unit) ktmZeroN1 (.var 0)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1AddZero (.var 0)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1MulZero (.var 0)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.n1MulSucc (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.s5Trans (.var 0) (.var 1) (.var 0)) = none := rfl
example : checkKAxiom [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyN1] (KAxiom.n2In fN1 (.inl .one tyN1 .unit)) = none := rfl
example : checkKAxiom [tyN1] (KAxiom.s4 fN1 (.var 0) (.out (.var 0))) = none := rfl
