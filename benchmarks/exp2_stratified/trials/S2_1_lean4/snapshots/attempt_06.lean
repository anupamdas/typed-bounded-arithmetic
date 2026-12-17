import MuPVLean
open MuPVLean

-- Probe inferKType on iter with bound : tyN1 vs bound : targetTy
example : inferKType [tyW2] (.iter (fList tyTwo) tyTwo (.var 0) ktmFF ktmZeroN1) = none := rfl
example : inferKType [tyW2] (.iter (fList tyTwo) tyTwo (.var 0) ktmFF ktmFF) = none := rfl

-- Probe d5 axioms
example : checkKAxiom [tyTwo] (.d5Var [tyTwo] [KTm.var 0] 0 (KTm.var 0)) = none := rfl
example : checkKAxiom [tyTwo] (.d5One [tyTwo] [KTm.var 0]) = none := rfl
example : checkKAxiom [tyTwo] (.d5Prod (.var 0) .one [tyTwo] [KTm.var 0] (.var 0) .unit) = none := rfl
example : checkKAxiom [tyTwo] (.d5SumL .one (.var 0) [tyTwo] [KTm.var 0] .unit) = none := rfl
example : checkKAxiom [tyTwo] (.d5SumR .one (.var 0) [tyTwo] [KTm.var 0] (.var 0)) = none := rfl

-- Probe s axioms
example : checkKAxiom [tyTwo] (.s1 (.var 0)) = none := rfl
example : checkKAxiom [tyTwo, tyTwo] (.s2 (.var 0) (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [tyTwo] (.s3L tyTwo (.var 0) (.var 0)) = none := rfl
example : checkKAxiom [tyTwo] (.s3R tyTwo (.var 0) (.var 0)) = none := rfl
example : checkKAxiom [tyW2] (.s4 (fList tyTwo) (ktmNil tyTwo) (.inl .one (tyTwo.prod tyW2) .unit)) = none := rfl
example : checkKAxiom [tyTwo] (.s5Trans (.var 0) (.var 0) (.var 0)) = none := rfl
example : checkKAxiom [tyTwo] (.s5NormMono (.var 0) (.var 0)) = none := rfl

-- Probe n2 axioms
example : checkKAxiom [] .n2Unit = none := rfl
example : checkKAxiom [tyTwo, tyTwo] (.n2Pair (.var 0) (.var 1)) = none := rfl
example : checkKAxiom [] (.n2Inl tyTwo .unit) = none := rfl

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
