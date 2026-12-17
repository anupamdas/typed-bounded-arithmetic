import MuPVLean
open MuPVLean

#print checkKFm._f
#print isDelta0

private def ppTy : Ty → String
  | .zero => "0" | .one => "1" | .var n => s!"X{n}"
  | .sum a b => s!"({ppTy a}+{ppTy b})" | .prod a b => s!"({ppTy a}*{ppTy b})" | .mu b => s!"(mu {ppTy b})"

private def ppTm : KTm → String
  | .var n => s!"v{n}" | .absurd _ _ => "abs" | .unit => "()"
  | .pair a b => s!"({ppTm a},{ppTm b})" | .fst r => s!"fst({ppTm r})" | .snd r => s!"snd({ppTm r})"
  | .inl _ _ r => s!"inl({ppTm r})" | .inr _ _ r => s!"inr({ppTm r})" | .case r u v => s!"case({ppTm r},{ppTm u},{ppTm v})"
  | .in_ _ r => s!"in({ppTm r})" | .out r => s!"out({ppTm r})" | .map _ _ _ _ => "map"
  | .norm r => s!"norm({ppTm r})" | .add m n => s!"({ppTm m}+{ppTm n})" | .mul m n => s!"({ppTm m}*{ppTm n})"
  | .iter _ _ _ _ _ => "iter"

private def ppFm : KFm → String
  | .bot => "bot" | .top => "top" | .eq _ s t => s!"({ppTm s}={ppTm t})" | .sub _ _ s t => s!"({ppTm s}<={ppTm t})"
  | .and a b => s!"({ppFm a}/\\{ppFm b})" | .or a b => s!"({ppFm a}\\/{ppFm b})" | .imp a b => s!"({ppFm a}->{ppFm b})"
  | .forall_ s b => s!"(A {ppTy s}.{ppFm b})" | .exists_ s b => s!"(E {ppTy s}.{ppFm b})"

private def showAx (name : String) (G : Ctx) (a : KAxiom) : String :=
  match checkKAxiom G a with
  | some (f, _) => s!"{name}: {ppFm f}"
  | none => s!"{name}: NONE"

private def g : Ctx := [tyN1, tyN1]

#eval IO.println (showAx "s1_n" g (.s1 (.var 0)))
#eval IO.println (showAx "s3L_n" g (.s3L tyN1 (.var 0) .unit))
#eval IO.println (showAx "s3R_n" g (.s3R Ty.one (.var 0) (.var 1)))
#eval IO.println (showAx "s4_n" g (.s4 fN1 (.var 0) (.inl Ty.one tyN1 .unit)))
#eval IO.println (showAx "s4_sum" [Ty.one.sum tyN1, tyN1] (.s4 fN1 (.var 0) (.inr Ty.one tyN1 (.var 1))))

def _probe : Nat := ()
