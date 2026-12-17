import MuPVLean
open MuPVLean

#print tyW2
#print fN1
#print tyN1
#print checkKAxiom

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
