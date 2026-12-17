import MuPVLean
open MuPVLean

def neg_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w
    (.case (.var 0)
      (ktmNil tyTwo)
      (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0))))
    (.norm w)

theorem neg_bits_subst (c : KTm) :
    ktmSubst (scons c KTm.var) (neg_bits (.var 0)) = neg_bits c := rfl

def _probe1 : Unit := KTm.iter
def _probe2 : Unit := KThmEntry.mk
def _probe3 : Unit := KAxiom.i1
def _probe4 : Unit := checkSingle_sound
def _probe5 : Unit := checkModule_sound
def _probe6 : Unit := mkListInd
def _probe7 : Unit := mkTwoCases
def _probe8 : Unit := mkCong
def _probe9 : Unit := mkEqTrans
def _probe10 : Unit := mkEqSym
def _probe11 (p : KProof) : Unit := by cases p
def _probe12 (a : KAxiom) : Unit := by cases a
