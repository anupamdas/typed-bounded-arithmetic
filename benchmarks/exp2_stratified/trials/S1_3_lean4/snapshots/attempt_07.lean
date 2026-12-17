import MuPVLean
open MuPVLean

def cond_swap (flag p : KTm) : KTm :=
  .case flag (ktmShift p) (.pair (.snd (ktmShift p)) (.fst (ktmShift p)))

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

private def pf_fst_sub : KProof :=
  let tyP := Ty.prod tyN1 tyN1
  let pairXY := KTm.pair (.var 1) (.var 2)
  let motive : KFm := .sub tyN1 tyP (.fst (cond_swap (.var 0) (.pair (.var 2) (.var 3)))) (.pair (.var 2) (.var 3))
  -- FF branch:
  let eqSwapFF : KProof := .ax (.d3BetaL .one .unit (ktmShift pairXY) (.pair (.snd (ktmShift pairXY)) (.fst (ktmShift pairXY))))
  let eqFstFF1 : KProof := mkCong tyN1 (.fst (.var 0)) (cond_swap ktmFF pairXY) eqSwapFF
  let eqFstFF2 : KProof := .ax (.d2Fst (.var 1) (.var 2))
  let eqFstFF : KProof := mkEqTrans tyN1 (.fst (cond_swap ktmFF pairXY)) eqFstFF1 eqFstFF2
  let eqFstFFSym : KProof := mkEqSym tyN1 (.fst (cond_swap ktmFF pairXY)) eqFstFF
  let refl1 : KProof := (mkSubReflOfTy tyN1 (.var 1)).getD .topI
  let s2Ax1 : KProof := .ax (.s2 (.var 1) (.var 1) (.var 2))
  let or1 : KProof := .orI1 (.orI2 .bot refl1) (.sub tyN1 tyN1 (.var 1) (.var 2))
  let sub1 : KProof := .impE (.andE2 s2Ax1) or1
  let pFF : KProof := .eqE (.sub tyN1 tyP (.var 0) (.pair (.var 2) (.var 3))) eqFstFFSym sub1
  -- TT branch:
  let eqSwapTT1 : KProof := .ax (.d3BetaR .one .unit (ktmShift pairXY) (.pair (.snd (ktmShift pairXY)) (.fst (ktmShift pairXY))))
  let eqSwapTT2 : KProof := mkCong tyP (.pair (.var 0) (.fst (.pair (.var 2) (.var 3)))) (.snd pairXY) (.ax (.d2Snd (.var 1) (.var 2)))
  let eqSwapTT3 : KProof := mkCong tyP (.pair (.var 3) (.var 0)) (.fst pairXY) (.ax (.d2Fst (.var 1) (.var 2)))
  let eqSwapTT : KProof := mkEqTrans tyP (cond_swap ktmTT pairXY) eqSwapTT1 (mkEqTrans tyP (.pair (.snd pairXY) (.fst pairXY)) eqSwapTT2 eqSwapTT3)
  let eqFstTT1 : KProof := mkCong tyN1 (.fst (.var 0)) (cond_swap ktmTT pairXY) eqSwapTT
  let eqFstTT2 : KProof := .ax (.d2Fst (.var 2) (.var 1))
  let eqFstTT : KProof := mkEqTrans tyN1 (.fst (cond_swap ktmTT pairXY)) eqFstTT1 eqFstTT2
  let eqFstTTSym : KProof := mkEqSym tyN1 (.fst (cond_swap ktmTT pairXY)) eqFstTT
  let refl2 : KProof := (mkSubReflOfTy tyN1 (.var 2)).getD .topI
  let s2Ax2 : KProof := .ax (.s2 (.var 2) (.var 1) (.var 2))
  let or2 : KProof := .orI2 (.or .bot (.sub tyN1 tyN1 (.var 2) (.var 1))) refl2
  let sub2 : KProof := .impE (.andE2 s2Ax2) or2
  let pTT : KProof := .eqE (.sub tyN1 tyP (.var 0) (.pair (.var 2) (.var 3))) eqFstTTSym sub2
  mkTwoCases (.var 0) motive pFF pTT

private def e_fst_sub : KThmEntry :=
  { ctx := [tyTwo, tyN1, tyN1]
  , goal := .sub tyN1 (.prod tyN1 tyN1) (.fst (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.pair (.var 1) (.var 2))
  , budget := some Footprint.muIPV
  , proof := pf_fst_sub }

theorem cond_swap_fst_sub : NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] [] (.sub tyN1 (.prod tyN1 tyN1) (.fst (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.pair (.var 1) (.var 2))) :=
  checkSingle_sound e_fst_sub Footprint.muIPV rfl (by rfl)

private def pf_norm_imp : KProof :=
  let tyP := Ty.prod tyN1 tyN1
  let pairXY := KTm.pair (.var 1) (.var 2)
  let succTm (x : KTm) : KTm := KTm.in_ fN1 (KTm.inr Ty.one tyN1 x)
  let commA : KFm := .eq tyN1 (.add (.norm (.var 2)) (.norm (.var 1))) (.add (.norm (.var 1)) (.norm (.var 2)))
  let motive : KFm := .eq tyN1 (.norm (cond_swap (.var 0) (.pair (.var 2) (.var 3)))) (.norm (.pair (.var 2) (.var 3)))
  -- FF branch:
  let eqSwapFF : KProof := .ax (.d3BetaL .one .unit (ktmShift pairXY) (.pair (.snd (ktmShift pairXY)) (.fst (ktmShift pairXY))))
  let pFF : KProof := mkCong tyN1 (.norm (.var 0)) (cond_swap ktmFF pairXY) eqSwapFF
  -- TT branch:
  let eqSwapTT1 : KProof := .ax (.d3BetaR .one .unit (ktmShift pairXY) (.pair (.snd (ktmShift pairXY)) (.fst (ktmShift pairXY))))
  let eqSwapTT2 : KProof := mkCong tyP (.pair (.var 0) (.fst (.pair (.var 2) (.var 3)))) (.snd pairXY) (.ax (.d2Snd (.var 1) (.var 2)))
  let eqSwapTT3 : KProof := mkCong tyP (.pair (.var 3) (.var 0)) (.fst pairXY) (.ax (.d2Fst (.var 1) (.var 2)))
  let eqSwapTT : KProof := mkEqTrans tyP (cond_swap ktmTT pairXY) eqSwapTT1 (mkEqTrans tyP (.pair (.snd pairXY) (.fst pairXY)) eqSwapTT2 eqSwapTT3)
  let eqNorm1 : KProof := mkCong tyN1 (.norm (.var 0)) (cond_swap ktmTT pairXY) eqSwapTT
  let eqN2L : KProof := .ax (.n2Pair (.var 2) (.var 1))
  let eqComm : KProof := .hyp 0
  let eqSuccComm : KProof := mkCong tyN1 (succTm (.var 0)) (.add (.norm (.var 2)) (.norm (.var 1))) eqComm
  let eqN2R : KProof := mkEqSym tyN1 (.norm pairXY) (.ax (.n2Pair (.var 1) (.var 2)))
  let pTT : KProof :=
    mkEqTrans tyN1 (.norm (cond_swap ktmTT pairXY)) eqNorm1
      (mkEqTrans tyN1 (.norm (.pair (.var 2) (.var 1))) eqN2L
        (mkEqTrans tyN1 (succTm (.add (.norm (.var 2)) (.norm (.var 1)))) eqSuccComm eqN2R))
  .impI commA (mkTwoCases (.var 0) motive pFF pTT)

private def e_norm_imp : KThmEntry :=
  { ctx := [tyTwo, tyN1, tyN1]
  , goal := .imp (.eq tyN1 (.add (.norm (.var 2)) (.norm (.var 1))) (.add (.norm (.var 1)) (.norm (.var 2)))) (.eq tyN1 (.norm (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.norm (.pair (.var 1) (.var 2))))
  , budget := some Footprint.muIPV
  , proof := pf_norm_imp }

theorem cond_swap_norm_eq : NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] [] (.eq tyN1 (.norm (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.norm (.pair (.var 1) (.var 2)))) :=
  let hImp := checkSingle_sound e_norm_imp Footprint.muIPV rfl (by rfl)
  let hComm := ndInstArgs [.norm (.var 2), .norm (.var 1)] rfl rfl n1_add_comm rfl rfl
  NDPrv.impE hImp hComm rfl
