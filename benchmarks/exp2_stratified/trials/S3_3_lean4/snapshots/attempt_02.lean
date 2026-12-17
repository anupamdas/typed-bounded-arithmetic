import MuPVLean
open MuPVLean

#print KProof
#print KThmEntry
#print NDPrv
#check checkSingle_sound
#check checkModule_sound
#check ndInstArgs

def poly_f (x : KTm) : KTm := .add (.mul x x) x

def poly_f_zero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f ktmZeroN1) ktmZeroN1) :=
  checkSingle_sound
    { ctx := []
      goal := .eq tyN1 (poly_f ktmZeroN1) ktmZeroN1
      budget := some Footprint.muIPV
      proof :=
        mkEqTrans tyN1 (.mul ktmZeroN1 ktmZeroN1)
          (.ax (.n1AddZero (.mul ktmZeroN1 ktmZeroN1)))
          (.ax (.n1MulZero ktmZeroN1)) }
    Footprint.muIPV rfl (by rfl)
