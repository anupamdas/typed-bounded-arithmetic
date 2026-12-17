import MuPVLean
open MuPVLean

-- Test mkListInd on trivial equality: in [tyW2], .var 0 = .var 0
theorem _test_mkListInd :
    (match mkListInd tyTwo (.var 0) (.eq tyW2 (.var 0) (.var 0))
       (.eqI (ktmNil tyTwo))
       (.eqI (ktmCons tyTwo (.var 1) (.var 0))) with
     | some p => checkModule [⟨[tyW2], .eq tyW2 (.var 0) (.var 0), some .muIPV, p⟩]
     | none => false) = true := rfl

-- Test mkListInd with outer var in ctx = [tyW2] (e.g. proving forall b, .var 1 = .var 1, or using Hyp 0)
theorem _test_mkListInd_hyp :
    (match mkListInd tyTwo (.var 0) (.eq tyW2 (.var 0) (.var 0))
       (.eqI (ktmNil tyTwo))
       (mkCong tyW2 (ktmCons tyTwo (.var 2) (.var 0)) (.var 0) (.hyp 0)) with
     | some p => checkModule [⟨[tyW2], .eq tyW2 (.var 0) (.var 0), some .muIPV, p⟩]
     | none => false) = true := rfl

-- Test s2, s3R, s4 schemas
theorem _test_s2_pairR :
    checkModule [⟨[tyTwo, tyW2, tyW2],
      .imp (.sub tyW2 tyW2 (.var 2) (.var 1))
           (.sub tyW2 (.prod tyTwo tyW2) (.var 2) (.pair (.var 0) (.var 1))),
      some .muIPV, .ax (.s2 (.var 2) (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s2_pairL :
    checkModule [⟨[tyTwo, tyW2, tyTwo],
      .imp (.sub tyTwo tyTwo (.var 0) (.var 2))
           (.sub tyTwo (.prod tyTwo tyW2) (.var 0) (.pair (.var 2) (.var 1))),
      some .muIPV, .ax (.s2 (.var 0) (.var 2) (.var 1))⟩] = true := rfl

theorem _test_s2_direct :
    checkModule [⟨[tyTwo, tyW2],
      .sub tyW2 (.prod tyTwo tyW2) (.var 1) (.pair (.var 0) (.var 1)),
      some .muIPV, .ax (.s2 (.var 1) (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s3R_embed :
    checkModule [⟨[tyW2, .prod tyTwo tyW2],
      .imp (.sub tyW2 (.prod tyTwo tyW2) (.var 0) (.var 1))
           (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.inr .one (.prod tyTwo tyW2) (.var 1))),
      some .muIPV, .ax (.s3R .one (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s4_embed :
    checkModule [⟨[tyW2, .sum .one (.prod tyTwo tyW2)],
      .imp (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.var 1))
           (.sub tyW2 tyW2 (.var 0) (.in_ (fList tyTwo) (.var 1))),
      some .muIPV, .ax (.s4 (fList tyTwo) (.var 0) (.var 1))⟩] = true := rfl

-- Test forallI, forallE, andI, andE1, andE2
theorem _test_logic :
    checkModule [⟨[tyN1],
      .imp (.and (.eq tyN1 (.var 0) (.var 0)) (.eq tyN1 (.var 0) (.var 0)))
           (.eq tyN1 (.var 0) (.var 0)),
      some .muIPV,
      .impI (.and (.eq tyN1 (.var 0) (.var 0)) (.eq tyN1 (.var 0) (.var 0)))
        (.andE1 (.hyp 0))⟩] = true := rfl

theorem _test_forall :
    checkModule [⟨[tyW2],
      .forall_ tyW2 (.eq tyW2 (.var 0) (.var 0)),
      some .muIPV,
      .forallI tyW2 (.eqI (.var 0))⟩] = true := rfl

theorem _test_forallE :
    checkModule [⟨[tyW2],
      .imp (.forall_ tyW2 (.eq tyW2 (.var 0) (.var 1))) (.eq tyW2 (.var 0) (.var 0)),
      some .muIPV,
      .impI (.forall_ tyW2 (.eq tyW2 (.var 0) (.var 1)))
        (.forallE (.hyp 0) (.var 0))⟩] = true := rfl

-- Check NDPrv constructors
def _probe_nd {fp ctx delta phi} (p : NDPrv fp ctx delta phi) : Unit := by cases p
