import MuPVLean
open MuPVLean

#print iterStepCand
#print inferKType

private def ppTy : Ty → String
  | .zero => "0"
  | .one => "1"
  | .var n => s!"X{n}"
  | .sum a b => s!"({ppTy a}+{ppTy b})"
  | .prod a b => s!"({ppTy a}*{ppTy b})"
  | .mu b => s!"(mu {ppTy b})"

private def ppTm : KTm → String
  | .var n => s!"v{n}"
  | .absurd s r => s!"absurd({ppTy s},{ppTm r})"
  | .unit => "()"
  | .pair a b => s!"({ppTm a},{ppTm b})"
  | .fst r => s!"fst({ppTm r})"
  | .snd r => s!"snd({ppTm r})"
  | .inl _ _ r => s!"inl({ppTm r})"
  | .inr _ _ r => s!"inr({ppTm r})"
  | .case r u v => s!"case({ppTm r},{ppTm u},{ppTm v})"
  | .in_ _ r => s!"in({ppTm r})"
  | .out r => s!"out({ppTm r})"
  | .map g _ v _ => s!"map({ppTy g},{ppTm v})"
  | .norm r => s!"norm({ppTm r})"
  | .add m n => s!"({ppTm m}+{ppTm n})"
  | .mul m n => s!"({ppTm m}*{ppTm n})"
  | .iter f s r t b => s!"iter({ppTy f},{ppTy s},{ppTm r},{ppTm t},{ppTm b})"

private def ppFm : KFm → String
  | .bot => "bot"
  | .top => "top"
  | .eq _ s t => s!"({ppTm s} = {ppTm t})"
  | .sub _ _ s t => s!"({ppTm s} <= {ppTm t})"
  | .and a b => s!"({ppFm a} /\\ {ppFm b})"
  | .or a b => s!"({ppFm a} \\/ {ppFm b})"
  | .imp a b => s!"({ppFm a} -> {ppFm b})"
  | .forall_ s b => s!"(forall {ppTy s}. {ppFm b})"
  | .exists_ s b => s!"(exists {ppTy s}. {ppFm b})"

private def showAx (name : String) (G : Ctx) (a : KAxiom) : String :=
  match checkKAxiom G a with
  | some (f, _) => s!"{name}: {ppFm f}"
  | none => s!"{name}: NONE"

private def testG : Ctx := [tyN1, tyN1, tyW2, tyTwo, Ty.one, Ty.prod Ty.one tyN1]

#eval IO.println (showAx "n1AddZero" testG (.n1AddZero (.var 0)))
#eval IO.println (showAx "n1AddSucc" testG (.n1AddSucc (.var 0) (.var 1)))
#eval IO.println (showAx "n1MulZero" testG (.n1MulZero (.var 0)))
#eval IO.println (showAx "n1MulSucc" testG (.n1MulSucc (.var 0) (.var 1)))
#eval IO.println (showAx "n2Unit" testG .n2Unit)
#eval IO.println (showAx "n2Pair" testG (.n2Pair (.var 4) (.var 0)))
#eval IO.println (showAx "s1" testG (.s1 (.var 4)))
#eval IO.println (showAx "s2" testG (.s2 (.var 5) (.var 4) (.var 0)))
#eval IO.println (showAx "s3L" testG (.s3L tyN1 (.inl Ty.one tyN1 (.var 4)) (.var 4)))
#eval IO.println (showAx "s4" testG (.s4 fN1 (.var 0) (.out (.var 0))))
#eval IO.println (showAx "s5Trans" testG (.s5Trans (.var 0) (.var 1) (.var 0)))
#eval IO.println (showAx "s5NormMono" testG (.s5NormMono (.var 4) (.var 0)))
#eval IO.println (showAx "d5One" testG (.d5One [tyN1] [.var 0]))
#eval IO.println (showAx "d5Prod" testG (.d5Prod Ty.one (Ty.var 0) [tyN1] [.var 0] (.var 4) (.var 0)))
#eval IO.println (showAx "d5SumL" testG (.d5SumL Ty.one (Ty.var 0) [tyN1] [.var 0] (.var 4)))
#eval IO.println (showAx "d5SumR" testG (.d5SumR Ty.one (Ty.var 0) [tyN1] [.var 0] (.var 0)))
#eval IO.println (showAx "d5Mu" testG (.d5Mu (Ty.sum Ty.one (Ty.var 0)) [tyN1] [.var 0] (.var 0)))

def _probe : Nat := ()
