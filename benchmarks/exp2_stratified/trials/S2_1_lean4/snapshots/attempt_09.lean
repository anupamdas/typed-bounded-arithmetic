import MuPVLean
open MuPVLean

#print NDPrv
#print checkModuleGo
#print ModuleValid._f
#print ktmNat
#reduce checkKAxiom [tyN1] (.n1AddZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
