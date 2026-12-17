import MuPVLean
open MuPVLean

def cond_swap (flag p : KTm) : KTm :=
  .case flag (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p)))

#print KAxiom
#print KProof
#print KThmEntry
#check checkSingle_sound
#check mkTwoCases
#check mkEqSym
#check mkEqTrans
#check mkCong
#check ndInstArgs
#check n1_add_comm

private def e_ff : KThmEntry :=
  { name := "cond_swap_ff"
  , ctx := [.prod tyN1 tyN1]
  , goal := .eq (.prod tyN1 tyN1) (cond_swap ktmFF (.var 0)) (.var 0)
  , budget := some Footprint.muIPV
  , proof := .ax (.d3BetaL .one .one (.prod tyN1 tyN1) .unit (.var 1) (.pair (.snd (.var 1)) (.fst (.var 1)))) }

theorem cond_swap_ff : NDPrv Footprint.muIPV [.prod tyN1 tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap ktmFF (.var 0)) (.var 0)) :=
  checkSingle_sound e_ff Footprint.muIPV rfl (by rfl)
