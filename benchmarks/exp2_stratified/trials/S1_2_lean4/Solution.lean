import MuPVLean
open MuPVLean

private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))

def fa_sum (a b cin : KTm) : KTm := _bxor (_bxor a b) cin
def fa_carry (a b cin : KTm) : KTm := _bor (_band a b) (_band cin (_bxor a b))

private def upSucc (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k + 2

private def boolToKTm (b : Bool) : KTm :=
  if b then ktmTT else ktmFF

private def proveClosedTwo : Nat → KTm → Option (Bool × KProof)
  | 0, _ => none
  | _ + 1, .inl .one .one .unit => some (false, .eqI ktmFF)
  | _ + 1, .inr .one .one .unit => some (true, .eqI ktmTT)
  | fuel + 1, .case r u v => do
      let (br, pr_r) ← proveClosedTwo fuel r
      let val_r := boolToKTm br
      let template := KTm.case (.var 0) (ktmRen upSucc u) (ktmRen upSucc v)
      let p1 := mkCong tyTwo template r pr_r
      let p2 := KProof.ax (if br then KAxiom.d3BetaR .one .unit u v else KAxiom.d3BetaL .one .unit u v)
      let body := if br then ktmSubst0 .unit v else ktmSubst0 .unit u
      let (bres, p3) ← proveClosedTwo fuel body
      let p12 := mkEqTrans tyTwo (.case r u v) p1 p2
      let p123 := mkEqTrans tyTwo (.case r u v) p12 p3
      some (bres, p123)
  | _, _ => none

private def proveClosedFm : KFm → Option KProof
  | .and a b => do
      let pa ← proveClosedFm a
      let pb ← proveClosedFm b
      some (.andI pa pb)
  | .eq _ lhs rhs => do
      let (b1, pL) ← proveClosedTwo 100 lhs
      let (b2, pR) ← proveClosedTwo 100 rhs
      if b1 == b2 then
        let pRsym := mkEqSym tyTwo rhs pR
        some (mkEqTrans tyTwo lhs pL pRsym)
      else
        none
  | _ => none

private def proveVars : Nat → Nat → KFm → Option KProof
  | 0, _, phi => proveClosedFm phi
  | n + 1, idx, phi => do
      let motive := kfmRen (fun j => if j == idx then 0 else j + 1) phi
      let phiFF := kfmSubst0 ktmFF motive
      let phiTT := kfmSubst0 ktmTT motive
      let pFF ← proveVars n (idx + 1) phiFF
      let pTT ← proveVars n (idx + 1) phiTT
      some (mkTwoCases (.var idx) motive pFF pTT)

private def entryZeroCin : KThmEntry :=
  let goal := KFm.and
    (.eq tyTwo (fa_sum (.var 0) ktmFF ktmFF) (.var 0))
    (.eq tyTwo (fa_carry (.var 0) ktmFF ktmFF) ktmFF)
  KThmEntry.mk [tyTwo] goal (some Footprint.muIPV)
    ((proveVars 1 0 goal).getD (.eqI ktmFF))

private def entryAllTT : KThmEntry :=
  let goal := KFm.and
    (.eq tyTwo (fa_sum ktmTT ktmTT ktmTT) ktmTT)
    (.eq tyTwo (fa_carry ktmTT ktmTT ktmTT) ktmTT)
  KThmEntry.mk [] goal (some Footprint.muIPV)
    ((proveVars 0 0 goal).getD (.eqI ktmFF))

private def entryCommAB : KThmEntry :=
  let goal := KFm.and
    (.eq tyTwo (fa_sum (.var 0) (.var 1) (.var 2)) (fa_sum (.var 1) (.var 0) (.var 2)))
    (.eq tyTwo (fa_carry (.var 0) (.var 1) (.var 2)) (fa_carry (.var 1) (.var 0) (.var 2)))
  KThmEntry.mk [tyTwo, tyTwo, tyTwo] goal (some Footprint.muIPV)
    ((proveVars 3 0 goal).getD (.eqI ktmFF))

private def entrySelfCarry : KThmEntry :=
  let goal := KFm.and
    (.eq tyTwo (fa_sum (.var 0) (.var 0) (.var 1)) (.var 1))
    (.eq tyTwo (fa_carry (.var 0) (.var 0) (.var 1)) (.var 0))
  KThmEntry.mk [tyTwo, tyTwo] goal (some Footprint.muIPV)
    ((proveVars 2 0 goal).getD (.eqI ktmFF))

private def entryInvertAll : KThmEntry :=
  let goal := KFm.and
    (.eq tyTwo (fa_sum (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_sum (.var 0) (.var 1) (.var 2))))
    (.eq tyTwo (fa_carry (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_carry (.var 0) (.var 1) (.var 2))))
  KThmEntry.mk [tyTwo, tyTwo, tyTwo] goal (some Footprint.muIPV)
    ((proveVars 3 0 goal).getD (.eqI ktmFF))

theorem fa_zero_cin : NDPrv Footprint.muIPV [tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) ktmFF ktmFF) (.var 0)) (.eq tyTwo (fa_carry (.var 0) ktmFF ktmFF) ktmFF)) :=
  checkSingle_sound entryZeroCin Footprint.muIPV rfl (by rfl)

theorem fa_all_tt : NDPrv Footprint.muIPV [] [] (.and (.eq tyTwo (fa_sum ktmTT ktmTT ktmTT) ktmTT) (.eq tyTwo (fa_carry ktmTT ktmTT ktmTT) ktmTT)) :=
  checkSingle_sound entryAllTT Footprint.muIPV rfl (by rfl)

theorem fa_comm_ab : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) (.var 1) (.var 2)) (fa_sum (.var 1) (.var 0) (.var 2))) (.eq tyTwo (fa_carry (.var 0) (.var 1) (.var 2)) (fa_carry (.var 1) (.var 0) (.var 2)))) :=
  checkSingle_sound entryCommAB Footprint.muIPV rfl (by rfl)

theorem fa_self_carry : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) (.var 0) (.var 1)) (.var 1)) (.eq tyTwo (fa_carry (.var 0) (.var 0) (.var 1)) (.var 0))) :=
  checkSingle_sound entrySelfCarry Footprint.muIPV rfl (by rfl)

theorem fa_invert_all : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_sum (.var 0) (.var 1) (.var 2)))) (.eq tyTwo (fa_carry (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_carry (.var 0) (.var 1) (.var 2))))) :=
  checkSingle_sound entryInvertAll Footprint.muIPV rfl (by rfl)
