import MuPVLean
open MuPVLean

theorem _unfold_succ : ktmSucc (.var 0) = KTm.unit := by dsimp [ktmSucc]

-- 1. Test mkSubReflOfTy on tyN1
theorem _test_sub_refl_n1 :
    (match mkSubReflOfTy tyN1 (.var 0) with
     | some p => checkModule [⟨[tyN1], .sub tyN1 tyN1 (.var 0) (.var 0), some .muIPV, p⟩]
     | none => false) = true := rfl

-- 2. Test eqE, mkCong (with outer var .var 0 in [tyTwo, tyW2]), mkTwoCases, mkListInd
-- Suppose ctx = [tyTwo, tyW2]. We have pEq : .var 0 = ktmFF (e.g. hyp 0).
-- Does mkCong shift outer vars by +1 in template?
theorem _test_mkCong_shift :
    checkModule [⟨[tyTwo, tyW2],
      .imp (.eq tyTwo (.var 0) ktmFF)
           (.eq tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (ktmCons tyTwo ktmFF (.var 1))),
      some .muIPV,
      .impI (.eq tyTwo (.var 0) ktmFF)
        (mkCong tyW2 (ktmCons tyTwo (.var 0) (.var 2)) (.var 0) (.hyp 0))⟩] = true := rfl

theorem _test_mkCong_noshift :
    checkModule [⟨[tyTwo, tyW2],
      .imp (.eq tyTwo (.var 0) ktmFF)
           (.eq tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (ktmCons tyTwo ktmFF (.var 1))),
      some .muIPV,
      .impI (.eq tyTwo (.var 0) ktmFF)
        (mkCong tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (.var 0) (.hyp 0))⟩] = true := rfl

-- Test mkTwoCases motive in ctx = [tyTwo, tyW2]
theorem _test_mkTwoCases_shift :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (ktmCons tyTwo (.var 0) (.var 1)),
      some .muIPV,
      mkTwoCases (.var 0) (.eq tyW2 (ktmCons tyTwo (.var 0) (.var 2)) (ktmCons tyTwo (.var 0) (.var 2)))
        (.eqI (ktmCons tyTwo ktmFF (.var 1)))
        (.eqI (ktmCons tyTwo ktmTT (.var 1)))⟩] = true := rfl

theorem _test_mkTwoCases_noshift :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (ktmCons tyTwo (.var 0) (.var 1)),
      some .muIPV,
      mkTwoCases (.var 0) (.eq tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (ktmCons tyTwo (.var 0) (.var 1)))
        (.eqI (ktmCons tyTwo ktmFF (.var 1)))
        (.eqI (ktmCons tyTwo ktmTT (.var 1)))⟩] = true := rfl

-- Test eqE in [tyN1, tyN1]: given eq : .var 0 = .var 1 (hyp 1) and body : .sub tyN1 tyN1 (.var 0) (.var 0) (hyp 0),
-- prove .sub tyN1 tyN1 (.var 1) (.var 0)
theorem _test_eqE :
    checkModule [⟨[tyN1, tyN1],
      .imp (.eq tyN1 (.var 0) (.var 1))
        (.imp (.sub tyN1 tyN1 (.var 0) (.var 0)) (.sub tyN1 tyN1 (.var 1) (.var 0))),
      some .muIPV,
      .impI (.eq tyN1 (.var 0) (.var 1))
        (.impI (.sub tyN1 tyN1 (.var 0) (.var 0))
          (.eqE (.sub tyN1 tyN1 (.var 0) (.var 1)) (.hyp 1) (.hyp 0)))⟩] = true := rfl

-- 3. Test s3R, s4, s5Trans, s5NormMono, s2
theorem _test_s3R :
    checkModule [⟨[tyN1, tyN1],
      .imp (.sub tyN1 tyN1 (.var 0) (.var 1))
        (.sub (.sum .one tyN1) (.sum .one tyN1) (.inr .one tyN1 (.var 0)) (.inr .one tyN1 (.var 1))),
      some .muIPV,
      .ax (.s3R .one (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s4 :
    checkModule [⟨[.sum .one tyN1, .sum .one tyN1],
      .imp (.sub (.sum .one tyN1) (.sum .one tyN1) (.var 0) (.var 1))
        (.sub tyN1 tyN1 (.in_ fN1 (.var 0)) (.in_ fN1 (.var 1))),
      some .muIPV,
      .ax (.s4 fN1 (.var 0) (.var 1))⟩] = true := rfl

theorem _test_s5Trans_imp :
    checkModule [⟨[tyN1, tyN1, tyN1],
      .imp (.sub tyN1 tyN1 (.var 0) (.var 1))
        (.imp (.sub tyN1 tyN1 (.var 1) (.var 2)) (.sub tyN1 tyN1 (.var 0) (.var 2))),
      some .muIPV,
      .ax (.s5Trans (.var 0) (.var 1) (.var 2))⟩] = true := rfl

theorem _test_s5Trans_and :
    checkModule [⟨[tyN1, tyN1, tyN1],
      .imp (.and (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (.var 1) (.var 2)))
        (.sub tyN1 tyN1 (.var 0) (.var 2)),
      some .muIPV,
      .ax (.s5Trans (.var 0) (.var 1) (.var 2))⟩] = true := rfl

theorem _test_s5NormMono :
    checkModule [⟨[tyW2, tyW2],
      .imp (.sub tyW2 tyW2 (.var 0) (.var 1))
        (.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 1))),
      some .muIPV,
      .ax (.s5NormMono (.var 0) (.var 1))⟩] = true := rfl

theorem _test_n2Inr :
    checkModule [⟨[tyN1],
      .eq tyN1 (.norm (.inr .one tyN1 (.var 0))) (ktmSucc (.norm (.var 0))),
      some .muIPV,
      .ax (.n2Inr .one (.var 0))⟩] = true := rfl

-- 4. Test d3BetaR, d5SumR, d5Prod, d5Var
theorem _test_d3R :
    checkModule [⟨[tyTwo, tyW2],
      .eq tyW2 (.case (.inr .one (.prod tyTwo tyW2) (.pair (.var 0) (.var 1))) (ktmNil tyTwo) (ktmCons tyTwo (.fst (.var 0)) (.snd (.var 0))))
        (ktmCons tyTwo (.fst (.pair (.var 0) (.var 1))) (.snd (.pair (.var 0) (.var 1)))),
      some .muIPV,
      .ax (.d3BetaR .one (.pair (.var 0) (.var 1)) (ktmNil tyTwo) (ktmCons tyTwo (.fst (.var 0)) (.snd (.var 0))))⟩] = true := rfl

theorem _test_d5SumR :
    checkModule [⟨[tyTwo, tyW2],
      .eq (.sum .one (.prod tyTwo tyW2))
        (.map (fList tyTwo) [tyW2] (.inr .one (.prod tyTwo tyW2) (.pair (.var 0) (.var 1))) [.var 0])
        (.inr .one (.prod tyTwo tyW2) (.map (.prod (tyShift tyTwo) (.var 0)) [tyW2] (.pair (.var 0) (.var 1)) [.var 0])),
      some .muIPV,
      .ax (.d5SumR .one (.prod (tyShift tyTwo) (.var 0)) [tyW2] [.var 0] (.pair (.var 0) (.var 1)))⟩] = true := rfl

theorem _test_d5Prod :
    checkModule [⟨[tyTwo, tyW2],
      .eq (.prod tyTwo tyW2)
        (.map (.prod (tyShift tyTwo) (.var 0)) [tyW2] (.pair (.var 0) (.var 1)) [.var 0])
        (.pair (.map (tyShift tyTwo) [tyW2] (.var 0) [.var 0]) (.map (.var 0) [tyW2] (.var 1) [.var 0])),
      some .muIPV,
      .ax (.d5Prod (tyShift tyTwo) (.var 0) [tyW2] [.var 0] (.var 0) (.var 1))⟩] = true := rfl

theorem _test_d5Var :
    checkModule [⟨[tyW2],
      .eq tyW2 (.map (.var 0) [tyW2] (.var 0) [.var 0]) (.var 0),
      some .muIPV,
      .ax (.d5Var [tyW2] [.var 0] 0 (.var 0))⟩] = true := rfl
