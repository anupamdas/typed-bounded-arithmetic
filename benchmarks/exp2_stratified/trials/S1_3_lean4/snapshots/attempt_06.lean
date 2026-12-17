import MuPVLean
open MuPVLean

def cond_swap (flag p : KTm) : KTm :=
  .case flag (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p)))

#reduce checkKAxiom [tyTwo, tyN1, tyN1] (.s2 (.var 1) (.var 1) (.var 2))
#reduce checkKAxiom [tyTwo, tyN1, tyN1] (.n2Pair (.var 1) (.var 2))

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

private def pf_inv : KProof :=
  let tyP := Ty.prod tyN1 tyN1
  let p := KTm.var 1
  let motive : KFm := .eq tyP (cond_swap (.var 0) (cond_swap (.var 0) (.var 2))) (.var 2)
  let innerFF : KProof := .ax (.d3BetaL .one .unit (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p))))
  let stepFF1 : KProof := mkCong tyP (cond_swap ktmFF (.var 0)) (cond_swap ktmFF p) innerFF
  let pFF : KProof := mkEqTrans tyP (cond_swap ktmFF (cond_swap ktmFF p)) stepFF1 innerFF
  let sw := KTm.pair (.snd p) (.fst p)
  let innerTT : KProof := .ax (.d3BetaR .one .unit (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p))))
  let stepTT1 : KProof := mkCong tyP (cond_swap ktmTT (.var 0)) (cond_swap ktmTT p) innerTT
  let stepTT2 : KProof := .ax (.d3BetaR .one .unit (ktmShift sw) (.pair (.snd (ktmShift sw)) (.fst (ktmShift sw))))
  let eqSnd : KProof := .ax (.d2Snd (.snd p) (.fst p))
  let stepTT3 : KProof := mkCong tyP (.pair (.var 0) (.fst (ktmShift sw))) (.snd sw) eqSnd
  let eqFst : KProof := .ax (.d2Fst (.snd p) (.fst p))
  let stepTT4 : KProof := mkCong tyP (.pair (.fst (ktmShift p)) (.var 0)) (.fst sw) eqFst
  let stepTT5 : KProof := mkEqSym tyP p (.ax (.d2Eta p))
  let chainTT :=
    mkEqTrans tyP (cond_swap ktmTT (cond_swap ktmTT p)) stepTT1
      (mkEqTrans tyP (cond_swap ktmTT sw) stepTT2
        (mkEqTrans tyP (.pair (.snd sw) (.fst sw)) stepTT3
          (mkEqTrans tyP (.pair (.fst p) (.fst sw)) stepTT4 stepTT5)))
  mkTwoCases (.var 0) motive pFF chainTT

private def e_inv : KThmEntry :=
  { ctx := [tyTwo, .prod tyN1 tyN1]
  , goal := .eq (.prod tyN1 tyN1) (cond_swap (.var 0) (cond_swap (.var 0) (.var 1))) (.var 1)
  , budget := some Footprint.muIPV
  , proof := pf_inv }

theorem cond_swap_involutive : NDPrv Footprint.muIPV [tyTwo, .prod tyN1 tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap (.var 0) (cond_swap (.var 0) (.var 1))) (.var 1)) :=
  checkSingle_sound e_inv Footprint.muIPV rfl (by rfl)

-- Diagnostic checks on sub-steps of cond_swap_fst_sub:
#eval checkModule [{ ctx := [tyTwo, tyN1, tyN1], goal := .sub tyN1 tyN1 (.var 1) (.var 1), budget := some Footprint.muIPV, proof := (mkSubReflOfTy tyN1 (.var 1)).getD .topI }]
#eval checkModule [{ ctx := [tyTwo, tyN1, tyN1], goal := .sub tyN1 (.prod tyN1 tyN1) (.var 1) (.pair (.var 1) (.var 2)), budget := some Footprint.muIPV, proof := .impE (.andE2 (.ax (.s2 (.var 1) (.var 1) (.var 2)))) (.orI1 ((mkSubReflOfTy tyN1 (.var 1)).getD .topI) (.sub tyN1 tyN1 (.var 1) (.var 2))) }]

private def e_fst_sub : KThmEntry :=
  { ctx := [tyTwo, tyN1, tyN1]
  , goal := .sub tyN1 (.prod tyN1 tyN1) (.fst (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.pair (.var 1) (.var 2))
  , budget := some Footprint.muIPV
  , proof := .topI }

theorem cond_swap_fst_sub : NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] [] (.sub tyN1 (.prod tyN1 tyN1) (.fst (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.pair (.var 1) (.var 2))) :=
  checkSingle_sound e_fst_sub Footprint.muIPV rfl (by rfl)
