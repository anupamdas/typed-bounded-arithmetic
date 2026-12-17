import MuPVLean
open MuPVLean

#print NDPrv
#print KProof
#print KAxiom
#print KThmEntry
#check @ndInstArgs
#check @ndFromNil
#check @n1_add_zero_r
#check @n1_add_succ_r
#check @n1_add_comm
#check @n1_le_succ
#check @n1_le_zero
#check @n1_le_trans
#check @n1_succ_le_mono
#check @checkSingle_sound
#check @checkModule_sound
#check @mkEqSym
#check @mkEqTrans
#check @mkCong
#check @mkN1Ind
#check @mkSubReflOfTy
#print kfmPrec
#print kfmBExistsPrec
#print ktmZeroN1
#print ktmSucc
#check @ktmSubst
#check @kfmSubst
#check @scons

def triple (q : KTm) : KTm := .add (.add q q) q
def _probe_end : True := 0
