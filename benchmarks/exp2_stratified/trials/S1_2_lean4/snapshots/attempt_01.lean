import MuPVLean
open MuPVLean

private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))

def fa_sum (a b cin : KTm) : KTm := _bxor (_bxor a b) cin
def fa_carry (a b cin : KTm) : KTm := _bor (_band a b) (_band cin (_bxor a b))

#print KThmEntry
#print KProof
#print KAxiom
#check @mkTwoCases
#check @mkSumCases
#check @mkEqSym
#check @mkEqTrans
#check @mkCong
#check @checkSingle_sound
#check @checkModule_sound
#check @ModuleValid
#check @checkModule
#check @ndInstArgs
#check @ndFromNil
#check @ktmShift
#check @kfmShift
#check @ktmSubst
#check @kfmSubst
#check @scons
#check @tyTwo
#check @ktmFF
#check @ktmTT

def _probe_fail : Nat := ""
