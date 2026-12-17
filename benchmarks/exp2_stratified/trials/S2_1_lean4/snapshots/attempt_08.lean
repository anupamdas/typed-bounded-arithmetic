import MuPVLean
open MuPVLean

#print checkModule
#print kfmInstArgs
#print checkKArgs
#reduce checkKAxiom [] .n2Unit
#reduce checkKAxiom [tyTwo, tyTwo] (.n2Pair (.var 0) (.var 1))
#reduce checkKAxiom [] (.n2Inl tyTwo .unit)
#reduce checkKAxiom [tyTwo] (.s5Trans (.var 0) (.var 0) (.var 0))
#reduce checkKAxiom [tyTwo] (.s5NormMono (.var 0) (.var 0))
#reduce checkKAxiom [tyTwo] (.d5Var [tyTwo] [KTm.var 0] 0 (KTm.var 0))
#reduce checkKAxiom [tyTwo] (.d5One [tyTwo] [KTm.var 0])
#reduce checkKAxiom [tyTwo] (.d5Prod (.var 0) .one [tyTwo] [KTm.var 0] (.var 0) .unit)
#reduce checkKAxiom [tyTwo] (.d5SumL .one (.var 0) [tyTwo] [KTm.var 0] .unit)
#reduce checkKAxiom [tyTwo] (.d5SumR .one (.var 0) [tyTwo] [KTm.var 0] (.var 0))

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
