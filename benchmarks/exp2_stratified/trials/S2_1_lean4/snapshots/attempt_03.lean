import MuPVLean
open MuPVLean

#print KThmEntry
#print KTm
#print fList
#print ktmNil
#print ktmCons
#check @mkEqSym
#print ModuleValid
#check @NDPrv.ax
#check @NDPrv.erasedEq

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
