import MuPVLean
open MuPVLean

-- Probe NDPrv constructors
theorem _probe_nd {fp ctx delta phi} (p : NDPrv fp ctx delta phi) : False := by cases p

-- Probe mkN1Ind type
def _probe_mkN1Ind : Unit := mkN1Ind

-- Test s1
theorem _test_s1_unit :
    checkModule [⟨[], .sub .one .one .unit .unit, some .muIPV, .ax (.s1 .unit)⟩] = true := rfl

theorem _test_s1_var_one :
    checkModule [⟨[.one], .sub .one .one (.var 0) (.var 0), some .muIPV, .ax (.s1 (.var 0))⟩] = true := rfl

-- Test s2 argument order / or
theorem _test_s2_abx :
    checkModule [⟨[tyTwo, tyW2],
      .imp (.or (.sub tyW2 tyTwo (.var 1) (.var 0)) (.sub tyW2 tyW2 (.var 1) (.var 1)))
           (.sub tyW2 (.prod tyTwo tyW2) (.var 1) (.pair (.var 0) (.var 1))),
      some .muIPV, .ax (.s2 (.var 0) (.var 1) (.var 1))⟩] = true := rfl

theorem _test_s2_xab_or :
    checkModule [⟨[tyTwo, tyW2],
      .imp (.or (.sub tyW2 tyTwo (.var 1) (.var 0)) (.sub tyW2 tyW2 (.var 1) (.var 1)))
           (.sub tyW2 (.prod tyTwo tyW2) (.var 1) (.pair (.var 0) (.var 1))),
      some .muIPV, .ax (.s2 (.var 1) (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s2_iff :
    checkModule [⟨[tyTwo, tyW2],
      kfmIff (.sub tyW2 (.prod tyTwo tyW2) (.var 1) (.pair (.var 0) (.var 1)))
             (.or (.sub tyW2 tyTwo (.var 1) (.var 0)) (.sub tyW2 tyW2 (.var 1) (.var 1))),
      some .muIPV, .ax (.s2 (.var 1) (.var 0) (.var 1))⟩] = true := rfl

-- Test s3R swapped (s, b, a) and iff
theorem _test_s3R_swap :
    checkModule [⟨[tyW2, .prod tyTwo tyW2],
      .imp (.sub tyW2 (.prod tyTwo tyW2) (.var 0) (.var 1))
           (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.inr .one (.prod tyTwo tyW2) (.var 1))),
      some .muIPV, .ax (.s3R .one (.var 1) (.var 0))⟩] = true := rfl

theorem _test_s3R_iff :
    checkModule [⟨[tyW2, .prod tyTwo tyW2],
      kfmIff (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.inr .one (.prod tyTwo tyW2) (.var 1)))
             (.sub tyW2 (.prod tyTwo tyW2) (.var 0) (.var 1)),
      some .muIPV, .ax (.s3R .one (.var 0) (.var 1))⟩] = true := rfl

-- Test s4 swapped (f, b, a) and iff and eq-or
theorem _test_s4_swap :
    checkModule [⟨[tyW2, .sum .one (.prod tyTwo tyW2)],
      .imp (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.var 1))
           (.sub tyW2 tyW2 (.var 0) (.in_ (fList tyTwo) (.var 1))),
      some .muIPV, .ax (.s4 (fList tyTwo) (.var 1) (.var 0))⟩] = true := rfl

theorem _test_s4_iff :
    checkModule [⟨[tyW2, .sum .one (.prod tyTwo tyW2)],
      kfmIff (.sub tyW2 tyW2 (.var 0) (.in_ (fList tyTwo) (.var 1)))
             (.or (.eq tyW2 (.var 0) (.in_ (fList tyTwo) (.var 1)))
                  (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.var 1))),
      some .muIPV, .ax (.s4 (fList tyTwo) (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s4_imp_or :
    checkModule [⟨[tyW2, .sum .one (.prod tyTwo tyW2)],
      .imp (.or (.eq tyW2 (.var 0) (.in_ (fList tyTwo) (.var 1)))
                (.sub tyW2 (.sum .one (.prod tyTwo tyW2)) (.var 0) (.var 1)))
           (.sub tyW2 tyW2 (.var 0) (.in_ (fList tyTwo) (.var 1))),
      some .muIPV, .ax (.s4 (fList tyTwo) (.var 0) (.var 1))⟩] = true := rfl
