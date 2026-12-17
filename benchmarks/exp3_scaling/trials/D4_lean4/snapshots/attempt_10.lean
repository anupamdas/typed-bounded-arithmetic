import MuPVLean
open MuPVLean

#print inferKType
#print iterStepCand

def showTm : KTm → String
  | .var n => s!"v{n}"
  | .absurd _ r => s!"abs({showTm r})"
  | .unit => "1"
  | .pair a b => s!"({showTm a},{showTm b})"
  | .fst r => s!"fst({showTm r})"
  | .snd r => s!"snd({showTm r})"
  | .inl _ _ r => s!"inl({showTm r})"
  | .inr _ _ r => s!"inr({showTm r})"
  | .case r u v => s!"case({showTm r},{showTm u},{showTm v})"
  | .in_ _ r => s!"in({showTm r})"
  | .out r => s!"out({showTm r})"
  | .map _ _ v bs => s!"map({showTm v},{bs.length})"
  | .norm r => s!"norm({showTm r})"
  | .add m n => s!"({showTm m}+{showTm n})"
  | .mul m n => s!"({showTm m}*{showTm n})"
  | .iter _ _ s _ b => s!"iter({showTm s},{showTm b})"

def showFm : KFm → String
  | .bot => "⊥"
  | .top => "⊤"
  | .eq _ a b => s!"{showTm a} = {showTm b}"
  | .sub _ _ a b => s!"{showTm a} <= {showTm b}"
  | .and a b => s!"({showFm a} /\\ {showFm b})"
  | .or a b => s!"({showFm a} \\/ {showFm b})"
  | .imp a b => s!"({showFm a} -> {showFm b})"
  | .forall_ _ b => s!"∀({showFm b})"
  | .exists_ _ b => s!"∃({showFm b})"

def chk (g : Ctx) (a : KAxiom) : String :=
  match checkKAxiom g a with
  | some (f, _) => showFm f
  | none => "NONE"

#eval chk [] .n2Unit
#eval chk [tyN1, tyN1] (.n2Pair (.var 0) (.var 1))
#eval chk [tyN1] (.n1AddZero (.var 0))
#eval chk [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))
#eval chk [tyN1, tyN1] (.s5NormMono (.var 0) (.var 1))
#eval chk [tyW2] (.d5SumL .one (tyTwo.prod (.var 0)) [tyW2] [.var 0] .unit)
#eval chk [tyTwo, tyW2] (.d5SumR .one (tyTwo.prod (.var 0)) [tyW2] [.var 0] ((.var 0).pair (.var 1)))
#eval chk [tyTwo, tyW2] (.d5Prod tyTwo (.var 0) [tyW2] [.var 0] (.var 0) (.var 1))

def __probe_err : Nat := "probe"
