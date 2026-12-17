import MuPVLean
open MuPVLean

#print Footprint
#print Ty
#print KTm
#print KFm
#print KAxiom
#print KProof
#print KThmEntry
#print NDPrv
#check @checkSingle_sound
#check @checkModule_sound
#check @mkListInd
#check @mkN1Ind
#check @mkTwoCases
#check @mkCong
#check @mkEqSym
#check @mkEqTrans
#check @mkSubReflOfTy
#check @ndInstArgs
#check @ndFromNil
#print fList
#print fN1
#print ktmNil
#print ktmCons
#print ktmZeroN1
#print ktmSucc
#print ktmFF
#print ktmTT

def zero_count_step : KTm :=
  .case (.var 0)
    ktmZeroN1
    (.case (.fst (.var 0))
      (ktmSucc (.snd (.var 1)))
      (.snd (.var 1)))

def zero_count (w : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 w zero_count_step (.norm w)
