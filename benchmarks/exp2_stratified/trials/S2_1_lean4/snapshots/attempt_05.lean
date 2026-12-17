import MuPVLean
open MuPVLean

#print iterStepCand
#print inferKType
#print mkEqSym
#print mkEqTrans
#print mkCong
#print mkTwoCases
#print mkListInd

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
