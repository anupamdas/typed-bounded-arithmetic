import MuPVLean
open MuPVLean

def cond_swap (flag p : KTm) : KTm :=
  .case flag (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p)))

#print KAxiom
#print KProof
#print KThmEntry
#print Footprint
#check checkSingle_sound
#check checkModule_sound
#check mkTwoCases
#check mkEqSym
#check mkEqTrans
#check mkCong
#check mkSubReflOfTy
#check ndInstArgs
#check ndFromNil
#check n1_add_comm
#check ktmFF
#check ktmTT
#check scons
#check ktmShift
#check ktmSubst
