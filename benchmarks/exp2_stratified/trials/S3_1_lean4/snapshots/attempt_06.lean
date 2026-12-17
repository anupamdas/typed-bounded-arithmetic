import MuPVLean
open MuPVLean

#print checkModuleGo._f

def showTy : Ty → String
  | .zero => "0" | .one => "1" | .var n => s!"X{n}"
  | .sum a b => s!"({showTy a}+{showTy b})" | .prod a b => s!"({showTy a}*{showTy b})"
  | .mu f => s!"(mu {showTy f})"
mutual
def showTm : KTm → String
  | .var n => s!"v{n}" | .absurd _ r => s!"abs({showTm r})" | .unit => "()"
  | .pair a b => s!"({showTm a},{showTm b})" | .fst r => s!"fst({showTm r})" | .snd r => s!"snd({showTm r})"
  | .inl _ _ r => s!"inl({showTm r})" | .inr _ _ r => s!"inr({showTm r})"
  | .case r u v => s!"case({showTm r},{showTm u},{showTm v})"
  | .in_ _ r => s!"in({showTm r})" | .out r => s!"out({showTm r})"
  | .map _ _ v bs => s!"map({showTm v},{showTms bs})"
  | .norm r => s!"|{showTm r}|" | .add a b => s!"({showTm a}+{showTm b})" | .mul a b => s!"({showTm a}*{showTm b})"
  | .iter _ _ s st b => s!"iter({showTm s},{showTm st},{showTm b})"
def showTms : List KTm → String
  | [] => "" | x :: xs => showTm x ++ ";" ++ showTms xs
end
def showFm : KFm → String
  | .bot => "⊥" | .top => "⊤"
  | .eq _ a b => s!"({showTm a}={showTm b})"
  | .sub s t a b => s!"({showTm a}:{showTy s}≤{showTm b}:{showTy t})"
  | .and a b => s!"({showFm a}∧{showFm b})" | .or a b => s!"({showFm a}∨{showFm b})"
  | .imp a b => s!"({showFm a}→{showFm b})"
  | .forall_ s b => s!"(∀{showTy s}.{showFm b})" | .exists_ s b => s!"(∃{showTy s}.{showFm b})"

def showAx (G : Ctx) (a : KAxiom) : String :=
  match checkKAxiom G a with
  | none => "NONE"
  | some (phi, _) => showFm phi

def zero_count_step : KTm :=
  .case (.var 0) ktmZeroN1 (.case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1)))

#eval (inferKType [tyW2] (.iter (fList tyTwo) tyN1 (.var 0) zero_count_step (.var 0))).isSome
#eval (inferKType [tyW2] (.iter (fList tyTwo) tyN1 (.var 0) zero_count_step (.norm (.var 0)))).isSome
#eval showAx [tyTwo, tyN1, tyW2] (.n2Unit)
#eval showAx [tyTwo, tyN1, tyW2] (.n2Pair (.var 0) (.var 1))
#eval showAx [tyTwo, tyN1, tyW2] (.s1 (.var 1))
#eval showAx [tyTwo, tyN1, tyW2] (.s2 (.var 1) (.var 0) (.var 2))
#eval showAx [tyTwo, tyN1, tyW2] (.s3L tyN1 (.var 0) (.var 1))
#eval showAx [tyTwo, tyN1, tyW2] (.s3R tyTwo (.var 0) (.var 1))
#eval showAx [tyTwo, tyN1, tyW2] (.s4 (fList tyTwo) (.var 2) (.var 2))
#eval showAx [tyN1, tyN1, tyN1] (.s5Trans (.var 0) (.var 1) (.var 2))
#eval showAx [tyW2, tyW2] (.s5NormMono (.var 0) (.var 1))
#eval showAx [tyTwo, tyW2] (.d5One [tyW2] [.var 0])
#eval showAx [tyTwo, tyW2] (.d5Prod tyTwo (Ty.var 0) [tyW2] [.var 0] (.var 0) (.var 1))
#eval showAx [tyTwo, tyW2] (.d5SumL Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [.var 0] .unit)
#eval showAx [tyTwo, tyW2] (.d5SumR Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [.var 0] (.pair (.var 0) (.var 1)))
#eval showAx [tyN1, tyN1] (.n1AddZero (.var 0))
#eval showAx [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))

def _probe_stop : Nat := "stop"
