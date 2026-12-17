import MuPVLean
open MuPVLean

#print KAxiom
#print KProof
#print KThmEntry
#print KTm
#print fList
#print tyList
#print ktmNil
#print ktmCons
#check @mkEqSym
#check @mkEqTrans
#check @mkCong
#check @mkSumCases
#check @mkTwoCases
#check @mkSubReflOfTy
#check @mkListInd
#check @mkN1Ind
#check @ndInstArgs
#check @ndFromNil
#check @checkSingle_sound
#check @checkModule_sound
#check @checkModule
#check @ModuleValid
#check @ktmSubst
#check @scons
#check @kfmSubst
#check @n1_le_zero
#check @n1_le_succ
#check @n1_le_trans
#check @n1_succ_le_mono
#check @n1_add_zero_r
#check @n1_add_succ_r
#check @n1_add_comm

def word_parity (w : KTm) : KTm := w
def mask_bits (m w : KTm) : KTm := w
def word_parity_nil : Nat := "force_lean_error"
