import MuPVLean
open MuPVLean

#print iterStepCand
#print mkSubIndFm

private def ppTy : Ty → String
  | .zero => "0" | .one => "1" | .var n => s!"X{n}"
  | .sum a b => s!"({ppTy a}+{ppTy b})"
  | .prod a b => s!"({ppTy a}*{ppTy b})"
  | .mu f => s!"mu({ppTy f})"

private def ppTm : KTm → String
  | .var n => s!"v{n}"
  | .absurd _ r => s!"abs({ppTm r})"
  | .unit => "()"
  | .pair a b => s!"({ppTm a},{ppTm b})"
  | .fst r => s!"fst({ppTm r})"
  | .snd r => s!"snd({ppTm r})"
  | .inl _ _ r => s!"inl({ppTm r})"
  | .inr _ _ r => s!"inr({ppTm r})"
  | .case r u v => s!"case({ppTm r},{ppTm u},{ppTm v})"
  | .in_ _ r => s!"in({ppTm r})"
  | .out r => s!"out({ppTm r})"
  | .map g _ v bs => s!"map[{ppTy g}]({ppTm v}; {bs.length})"
  | .norm r => s!"norm({ppTm r})"
  | .add a b => s!"({ppTm a}+{ppTm b})"
  | .mul a b => s!"({ppTm a}*{ppTm b})"
  | .iter _ _ s st b => s!"iter({ppTm s},{ppTm st},{ppTm b})"

private def ppFm : KFm → String
  | .bot => "bot" | .top => "top"
  | .eq _ s t => s!"({ppTm s} = {ppTm t})"
  | .sub _ _ s t => s!"({ppTm s} <= {ppTm t})"
  | .and a b => s!"({ppFm a} /\\ {ppFm b})"
  | .or a b => s!"({ppFm a} \\/ {ppFm b})"
  | .imp a b => s!"({ppFm a} -> {ppFm b})"
  | .forall_ _ b => s!"forall({ppFm b})"
  | .exists_ _ b => s!"exists({ppFm b})"

private def showAx (G : Ctx) (a : KAxiom) : String :=
  match checkKAxiom G a with
  | none => "NONE"
  | some (phi, _) => ppFm phi

#eval showAx [] .n2Unit
#eval showAx [tyN1, tyN1] (.n2Pair (.var 0) (.var 1))
#eval showAx [tyN1] (.s1 (.var 0))
#eval showAx [Ty.one] (.s1 (.var 0))
#eval showAx [tyN1, tyPureTree] (.s5NormMono (.var 0) (.var 1))
#eval showAx [tyN1, tyN1] (.s5Trans (.var 0) (.var 1) (.var 0))
#eval showAx [tyN1] (.n1AddZero (.var 0))
#eval showAx [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))
#eval showAx [tyPureTree] (.d5SumL Ty.one (tyPureTree.prod tyPureTree) [tyPureTree] [.var 0] KTm.unit)
#eval showAx [tyPureTree, tyPureTree] (.d5SumR Ty.one (tyPureTree.prod tyPureTree) [tyPureTree] [.var 0] (KTm.pair (.var 0) (.var 1)))
#eval showAx [tyPureTree, tyPureTree] (.d5Prod (Ty.var 0) (Ty.var 0) [tyPureTree] [.var 0] (.var 0) (.var 1))
#eval showAx [tyPureTree] (.d5One [tyPureTree] [.var 0])
#eval showAx [tyPureTree] (.d5Mu (Ty.sum Ty.one (Ty.var 0)) [tyPureTree] [.var 0] (.var 0))
#eval showAx [tyPureTree] (.s4 fPureTree ktmZeroN1 (KTm.inl Ty.one (tyPureTree.prod tyPureTree) KTm.unit))

def _probe : Nat := "err"
