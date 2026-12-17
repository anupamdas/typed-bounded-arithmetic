import MuPVLean
open MuPVLean

#print KTm
#print KAxiom
#print KProof
#print KThmEntry
#check @ModuleValid
#print fList
#print fN1
#check @mkN1Ind
#check @mkListInd
#check @mkTwoCases
#check @mkCong
#check @mkEqTrans
#check @mkEqSym
#check @mkSubReflOfTy
#check @ndInstArgs
#check @ndFromNil
#check @n1_add_zero_r
#check @n1_add_succ_r
#check @n1_add_comm
#check @n1_le_succ

def neg_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0))))
    (.norm w)

def dup_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (.fst (.var 0)) (ktmCons tyTwo (.fst (.var 0)) (.snd (.var 0)))))
    (.add (.norm w) (.norm w))

def false_run (n : KTm) : KTm :=
  .iter fN1 tyW2 n
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo ktmFF (.var 0)))
    (.mul (ktmNat 8) (.norm n))

def keep_tt (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w
    (.case (.var 0) (ktmNil tyTwo)
      (.case (.fst (.var 0)) (.snd (.var 1)) (ktmCons tyTwo ktmTT (.snd (.var 1)))))
    (.norm w)

def __probe_err : Nat := "probe"
