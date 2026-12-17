import MuPVLean
open MuPVLean

#print n1_succ_le_mono
#print EntryValid
#print checkModuleGo._f
#check @NDPrv.eqE
#reduce checkKAxiom [tyN1] (.s1 (.var 0))
#reduce checkKAxiom [tyN1] (.s3L tyN1 (.var 0) .unit)

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
