import MuPVLean
open MuPVLean

private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF

def mux2 (sel x y : KTm) : KTm :=
  .case sel (ktmShift x) (ktmShift y)

private def mkThm (name : String) (ctx : Ctx) (goal : KFm) (proof : KProof) : KThmEntry :=
  { name := name, ctx := ctx, goal := goal, budget := some Footprint.muIPV, proof := proof }

private def p_mux2_ff : KProof :=
  .ax (.d3BetaL .one .one tyTwo .unit (.var 1) (.var 2))

private def p_mux2_tt : KProof :=
  .ax (.d3BetaR .one .one tyTwo .unit (.var 1) (.var 2))

private def p_mux2_idempotent : KProof :=
  let motive : KFm := .eq tyTwo (mux2 (.var 0) (.var 2) (.var 2)) (.var 2)
  let pFF : KProof := .ax (.d3BetaL .one .one tyTwo .unit (.var 2) (.var 2))
  let pTT : KProof := .ax (.d3BetaR .one .one tyTwo .unit (.var 2) (.var 2))
  mkTwoCases (.var 0) motive pFF pTT

private def p_mux2_neg_sel : KProof :=
  let motive : KFm :=
    .eq tyTwo (mux2 (_bnot (.var 0)) (.var 2) (.var 3)) (mux2 (.var 0) (.var 3) (.var 2))
  let pFF : KProof :=
    let p_not_ff : KProof := .ax (.d3BetaL .one .one tyTwo .unit ktmTT ktmFF)
    let p1 : KProof := mkCong tyTwo (mux2 (.var 0) (.var 2) (.var 3)) (_bnot ktmFF) p_not_ff
    let p2 : KProof := .ax (.d3BetaR .one .one tyTwo .unit (.var 2) (.var 3))
    let p12 : KProof := mkEqTrans tyTwo (mux2 (_bnot ktmFF) (.var 1) (.var 2)) p1 p2
    let p3 : KProof := .ax (.d3BetaL .one .one tyTwo .unit (.var 3) (.var 2))
    let p3sym : KProof := mkEqSym tyTwo (mux2 ktmFF (.var 2) (.var 1)) p3
    mkEqTrans tyTwo (mux2 (_bnot ktmFF) (.var 1) (.var 2)) p12 p3sym
  let pTT : KProof :=
    let p_not_tt : KProof := .ax (.d3BetaR .one .one tyTwo .unit ktmTT ktmFF)
    let p1 : KProof := mkCong tyTwo (mux2 (.var 0) (.var 2) (.var 3)) (_bnot ktmTT) p_not_tt
    let p2 : KProof := .ax (.d3BetaL .one .one tyTwo .unit (.var 2) (.var 3))
    let p12 : KProof := mkEqTrans tyTwo (mux2 (_bnot ktmTT) (.var 1) (.var 2)) p1 p2
    let p3 : KProof := .ax (.d3BetaR .one .one tyTwo .unit (.var 3) (.var 2))
    let p3sym : KProof := mkEqSym tyTwo (mux2 ktmTT (.var 2) (.var 1)) p3
    mkEqTrans tyTwo (mux2 (_bnot ktmTT) (.var 1) (.var 2)) p12 p3sym
  mkTwoCases (.var 0) motive pFF pTT

private def p_mux2_distrib_not : KProof :=
  let motive : KFm :=
    .eq tyTwo (_bnot (mux2 (.var 0) (.var 2) (.var 3)))
      (mux2 (.var 0) (_bnot (.var 2)) (_bnot (.var 3)))
  let pFF : KProof :=
    let p_mux_ff : KProof := .ax (.d3BetaL .one .one tyTwo .unit (.var 2) (.var 3))
    let p1 : KProof := mkCong tyTwo (_bnot (.var 0)) (mux2 ktmFF (.var 1) (.var 2)) p_mux_ff
    let p2 : KProof :=
      .ax (.d3BetaL .one .one tyTwo .unit (ktmShift (_bnot (.var 1))) (ktmShift (_bnot (.var 2))))
    let p2sym : KProof :=
      mkEqSym tyTwo (mux2 ktmFF (_bnot (.var 1)) (_bnot (.var 2))) p2
    mkEqTrans tyTwo (_bnot (mux2 ktmFF (.var 1) (.var 2))) p1 p2sym
  let pTT : KProof :=
    let p_mux_tt : KProof := .ax (.d3BetaR .one .one tyTwo .unit (.var 2) (.var 3))
    let p1 : KProof := mkCong tyTwo (_bnot (.var 0)) (mux2 ktmTT (.var 1) (.var 2)) p_mux_tt
    let p2 : KProof :=
      .ax (.d3BetaR .one .one tyTwo .unit (ktmShift (_bnot (.var 1))) (ktmShift (_bnot (.var 2))))
    let p2sym : KProof :=
      mkEqSym tyTwo (mux2 ktmTT (_bnot (.var 1)) (_bnot (.var 2))) p2
    mkEqTrans tyTwo (_bnot (mux2 ktmTT (.var 1) (.var 2))) p1 p2sym
  mkTwoCases (.var 0) motive pFF pTT

theorem mux2_ff :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (mux2 ktmFF (.var 0) (.var 1)) (.var 0)) :=
  let e := mkThm "mux2_ff" [tyTwo, tyTwo] (.eq tyTwo (mux2 ktmFF (.var 0) (.var 1)) (.var 0)) p_mux2_ff
  checkSingle_sound e Footprint.muIPV rfl rfl

theorem mux2_tt :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (mux2 ktmTT (.var 0) (.var 1)) (.var 1)) :=
  let e := mkThm "mux2_tt" [tyTwo, tyTwo] (.eq tyTwo (mux2 ktmTT (.var 0) (.var 1)) (.var 1)) p_mux2_tt
  checkSingle_sound e Footprint.muIPV rfl rfl

theorem mux2_idempotent :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (mux2 (.var 0) (.var 1) (.var 1)) (.var 1)) :=
  let e := mkThm "mux2_idempotent" [tyTwo, tyTwo]
    (.eq tyTwo (mux2 (.var 0) (.var 1) (.var 1)) (.var 1)) p_mux2_idempotent
  checkSingle_sound e Footprint.muIPV rfl rfl

theorem mux2_neg_sel :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.eq tyTwo (mux2 (_bnot (.var 0)) (.var 1) (.var 2)) (mux2 (.var 0) (.var 2) (.var 1))) :=
  let e := mkThm "mux2_neg_sel" [tyTwo, tyTwo, tyTwo]
    (.eq tyTwo (mux2 (_bnot (.var 0)) (.var 1) (.var 2)) (mux2 (.var 0) (.var 2) (.var 1)))
    p_mux2_neg_sel
  checkSingle_sound e Footprint.muIPV rfl rfl

theorem mux2_distrib_not :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.eq tyTwo (_bnot (mux2 (.var 0) (.var 1) (.var 2)))
        (mux2 (.var 0) (_bnot (.var 1)) (_bnot (.var 2)))) :=
  let e := mkThm "mux2_distrib_not" [tyTwo, tyTwo, tyTwo]
    (.eq tyTwo (_bnot (mux2 (.var 0) (.var 1) (.var 2)))
      (mux2 (.var 0) (_bnot (.var 1)) (_bnot (.var 2))))
    p_mux2_distrib_not
  checkSingle_sound e Footprint.muIPV rfl rfl
