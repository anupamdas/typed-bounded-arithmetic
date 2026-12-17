import MuPVLean
open MuPVLean

#print mkSumCases
#print mkSubReflOfTy

#eval inferKType [tyW2] (.iter (fList tyTwo) tyTwo (.var 0) ktmFF ktmZeroN1)
#eval inferKType [tyW2] (.iter (fList tyTwo) tyTwo (.var 0) ktmFF ktmFF)
#eval checkKAxiom [tyTwo] (.d5Var [tyTwo] [KTm.var 0] 0 (KTm.var 0))
#eval checkKAxiom [tyTwo] (.d5One [tyTwo] [KTm.var 0])
#eval checkKAxiom [tyTwo] (.d5Prod (.var 0) .one [tyTwo] [KTm.var 0] (.var 0) .unit)
#eval checkKAxiom [tyTwo] (.d5SumL .one (.var 0) [tyTwo] [KTm.var 0] .unit)
#eval checkKAxiom [tyTwo] (.d5SumR .one (.var 0) [tyTwo] [KTm.var 0] (.var 0))
#eval checkKAxiom [tyTwo] (.s1 (.var 0))
#eval checkKAxiom [tyTwo, tyTwo] (.s2 (.var 0) (.var 0) (.var 1))
#eval checkKAxiom [tyTwo] (.s3L tyTwo (.var 0) (.var 0))
#eval checkKAxiom [tyTwo] (.s3R tyTwo (.var 0) (.var 0))
#eval checkKAxiom [tyW2] (.s4 (fList tyTwo) (ktmNil tyTwo) (.inl .one (tyTwo.prod tyW2) .unit))
#eval checkKAxiom [tyTwo] (.s5Trans (.var 0) (.var 0) (.var 0))
#eval checkKAxiom [tyTwo] (.s5NormMono (.var 0) (.var 0))
#eval checkKAxiom [] .n2Unit
#eval checkKAxiom [tyTwo, tyTwo] (.n2Pair (.var 0) (.var 1))
#eval checkKAxiom [] (.n2Inl tyTwo .unit)

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
