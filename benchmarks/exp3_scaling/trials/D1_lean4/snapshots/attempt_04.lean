import MuPVLean
open MuPVLean

def nbStep : KTm :=
  .case (.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0)))

def neg_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w nbStep w

-- Unfold ModuleValid & check n1_* types
theorem _unfold_mv (es : List KThmEntry) : ModuleValid es = False := by dsimp [ModuleValid]
def _p_n1az : Unit := n1_add_zero_r
def _p_n1as : Unit := n1_add_succ_r
def _p_n1ac : Unit := n1_add_comm

-- Test open i1 in [tyTwo, tyW2]
def consArg : KTm := .inr .one (.prod tyTwo tyW2) (.pair (.var 0) (.var 1))
def consBnd : KTm := .in_ (fList tyTwo) consArg
def consMapShift : KTm := .map (fList tyTwo) [tyW2] consArg [.iter (fList tyTwo) tyW2 (.var 0) nbStep (ktmShift consBnd)]
def consRhsShift : KTm := ktmSubst (scons consMapShift KTm.var) nbStep

theorem _test_i1_open_shift :
    checkModule [⟨[tyTwo, tyW2], .imp (kfmPrec consRhsShift consBnd)
      (.eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) consArg) nbStep consBnd) consRhsShift),
      some .muIPV, .ax (.i1 (fList tyTwo) tyW2 consArg nbStep consBnd)⟩] = true := rfl

-- Test s1, n2Unit, n2Inl, n2Inr, n2Pair, n2In, n1AddZero, n1AddSucc
theorem _test_s1 :
    checkModule [⟨[tyW2], .sub tyW2 tyW2 (.var 0) (.var 0), some .muIPV, .ax (.s1 (.var 0))⟩] = true := rfl

theorem _test_n2Unit :
    checkModule [⟨[], .eq tyN1 (.norm .unit) ktmZeroN1, some .muIPV, .ax .n2Unit⟩] = true := rfl

theorem _test_n2Unit1 :
    checkModule [⟨[], .eq tyN1 (.norm .unit) (ktmSucc ktmZeroN1), some .muIPV, .ax .n2Unit⟩] = true := rfl

theorem _test_n2Inl0 :
    checkModule [⟨[], .eq tyN1 (.norm ktmFF) (.norm .unit), some .muIPV, .ax (.n2Inl tyOne .unit)⟩] = true := rfl

theorem _test_n2Inl1 :
    checkModule [⟨[], .eq tyN1 (.norm ktmFF) (ktmSucc (.norm .unit)), some .muIPV, .ax (.n2Inl .one .unit)⟩] = true := rfl

theorem _test_n2Inr1 :
    checkModule [⟨[], .eq tyN1 (.norm ktmTT) (ktmSucc (.norm .unit)), some .muIPV, .ax (.n2Inr .one .unit)⟩] = true := rfl

theorem _test_n2Pair :
    checkModule [⟨[tyTwo, tyW2], .eq tyN1 (.norm (.pair (.var 0) (.var 1))) (.add (.norm (.var 0)) (.norm (.var 1))),
      some .muIPV, .ax (.n2Pair (.var 0) (.var 1))⟩] = true := rfl

theorem _test_n2PairSucc :
    checkModule [⟨[tyTwo, tyW2], .eq tyN1 (.norm (.pair (.var 0) (.var 1))) (ktmSucc (.add (.norm (.var 0)) (.norm (.var 1)))),
      some .muIPV, .ax (.n2Pair (.var 0) (.var 1))⟩] = true := rfl

theorem _test_n2In :
    checkModule [⟨[tyTwo, tyW2], .eq tyN1 (.norm (.in_ (fList tyTwo) consArg)) (ktmSucc (.norm consArg)),
      some .muIPV, .ax (.n2In (fList tyTwo) consArg)⟩] = true := rfl

theorem _test_n1AddZero :
    checkModule [⟨[tyN1], .eq tyN1 (.add ktmZeroN1 (.var 0)) (.var 0), some .muIPV, .ax (.n1AddZero (.var 0))⟩] = true := rfl

theorem _test_n1AddSucc :
    checkModule [⟨[tyN1, tyN1], .eq tyN1 (.add (ktmSucc (.var 0)) (.var 1)) (ktmSucc (.add (.var 0) (.var 1))),
      some .muIPV, .ax (.n1AddSucc (.var 0) (.var 1))⟩] = true := rfl

theorem _test_d5One :
    checkModule [⟨[], .eq .one (.map .one [tyW2] .unit [.var 0]) .unit, some .muIPV, .ax (.d5One [tyW2] [.var 0])⟩] = true := rfl

theorem _test_d2Fst :
    checkModule [⟨[tyTwo, tyW2], .eq tyTwo (.fst (.pair (.var 0) (.var 1))) (.var 0), some .muIPV, .ax (.d2Fst (.var 0) (.var 1))⟩] = true := rfl

theorem _test_d2Snd :
    checkModule [⟨[tyTwo, tyW2], .eq tyW2 (.snd (.pair (.var 0) (.var 1))) (.var 1), some .muIPV, .ax (.d2Snd (.var 0) (.var 1))⟩] = true := rfl
