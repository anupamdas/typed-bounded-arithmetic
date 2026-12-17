import MuPVLean
open MuPVLean

def cond_swap (flag p : KTm) : KTm :=
  .case flag (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p)))

#print NDPrv
#print checkModule
#print mkTwoCases
#print mkCong
#print mkEqSym
#print mkEqTrans
#check ktmFF
#check ktmTT

private def e_ff : KThmEntry :=
  { ctx := [.prod tyN1 tyN1]
  , goal := .eq (.prod tyN1 tyN1) (cond_swap ktmFF (.var 0)) (.var 0)
  , budget := some Footprint.muIPV
  , proof := .ax (.d3BetaL .one .unit (.var 1) (.pair (.snd (.var 1)) (.fst (.var 1)))) }

theorem cond_swap_ff : NDPrv Footprint.muIPV [.prod tyN1 tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap ktmFF (.var 0)) (.var 0)) :=
  checkSingle_sound e_ff Footprint.muIPV rfl (by rfl)

private def pf_tt : KProof :=
  let p0 := cond_swap ktmTT (.pair (.var 0) (.var 1))
  let p1 := KTm.pair (.snd (.pair (.var 0) (.var 1))) (.fst (.pair (.var 0) (.var 1)))
  let p2 := KTm.pair (.var 1) (.fst (.pair (.var 0) (.var 1)))
  let p3 := KTm.pair (.var 1) (.var 0)
  let eq1 : KProof := .ax (.d3BetaR .one .unit (.pair (.var 1) (.var 2)) (.pair (.snd (.pair (.var 1) (.var 2))) (.fst (.pair (.var 1) (.var 2)))))
  let eqSnd : KProof := .ax (.d2Snd (.var 0) (.var 1))
  let eq2 : KProof := mkCong (.prod tyN1 tyN1) (.pair (.var 0) (.fst (.pair (.var 1) (.var 2)))) (.snd (.pair (.var 0) (.var 1))) eqSnd
  let eqFst : KProof := .ax (.d2Fst (.var 0) (.var 1))
  let eq3 : KProof := mkCong (.prod tyN1 tyN1) (.pair (.var 2) (.var 0)) (.fst (.pair (.var 0) (.var 1))) eqFst
  mkEqTrans (.prod tyN1 tyN1) p0 eq1 (mkEqTrans (.prod tyN1 tyN1) p1 eq2 eq3)

private def e_tt : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := .eq (.prod tyN1 tyN1) (cond_swap ktmTT (.pair (.var 0) (.var 1))) (.pair (.var 1) (.var 0))
  , budget := some Footprint.muIPV
  , proof := pf_tt }

theorem cond_swap_tt : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap ktmTT (.pair (.var 0) (.var 1))) (.pair (.var 1) (.var 0))) :=
  checkSingle_sound e_tt Footprint.muIPV rfl (by rfl)
