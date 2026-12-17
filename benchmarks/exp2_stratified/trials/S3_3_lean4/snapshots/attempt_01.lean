import MuPVLean
open MuPVLean

#print Footprint
#print KAxiom
#print KProof
#print KThmEntry
#print NDPrv

#check checkSingle_sound
#check checkModule_sound
#check checkModule
#check ndInstArgs
#check ndFromNil
#check mkEqSym
#check mkEqTrans
#check mkCong
#check mkN1Ind
#check mkSubReflOfTy
#check n1_add_zero_r
#check n1_add_succ_r
#check n1_add_comm
#check n1_le_succ
#check n1_le_zero
#check n1_le_trans
#check n1_succ_le_mono
#check kfmNot
#check kfmBExistsSub
#check kfmBForallSub
#check kfmPrec
#check kfmBExistsPrec
#check ktmZeroN1
#check ktmSucc
#check ktmShift
#check kfmShift
#check ktmSubst
#check scons

def poly_f (x : KTm) : KTm := .add (.mul x x) x

def poly_f_zero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f ktmZeroN1) ktmZeroN1) :=
  checkSingle_sound
    { id := 0
      ctx := []
      goal := .eq tyN1 (poly_f ktmZeroN1) ktmZeroN1
      budget := some Footprint.muIPV
      proof := .ax (.n1MulZero ktmZeroN1) }
    Footprint.muIPV rfl (by rfl)
