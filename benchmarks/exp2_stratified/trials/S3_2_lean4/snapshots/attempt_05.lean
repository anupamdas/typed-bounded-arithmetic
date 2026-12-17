import MuPVLean
open MuPVLean

#print iterStepCand
#print inferKType
#print ModuleValid.eq_2
#print mkEqTrans
#print mkCong

private def ppTy : Ty → String
  | .zero => "0"
  | .one => "1"
  | .var n => s!"X{n}"
  | .sum a b => s!"({ppTy a}+{ppTy b})"
  | .prod a b => s!"({ppTy a}*{ppTy b})"
  | .mu b => s!"mu({ppTy b})"

private def ppKTm : KTm → String
  | .var n => s!"v{n}"
  | .absurd _ r => s!"abs({ppKTm r})"
  | .unit => "()"
  | .pair a b => s!"({ppKTm a},{ppKTm b})"
  | .fst r => s!"fst({ppKTm r})"
  | .snd r => s!"snd({ppKTm r})"
  | .inl _ _ r => s!"inl({ppKTm r})"
  | .inr _ _ r => s!"inr({ppKTm r})"
  | .case r u v => s!"case({ppKTm r};{ppKTm u};{ppKTm v})"
  | .in_ _ r => s!"in({ppKTm r})"
  | .out r => s!"out({ppKTm r})"
  | .map g _ v bs => s!"map({ppTy g},{ppKTm v},{bs.map ppKTm})"
  | .norm r => s!"norm({ppKTm r})"
  | .add m n => s!"({ppKTm m}+{ppKTm n})"
  | .mul m n => s!"({ppKTm m}*{ppKTm n})"
  | .iter f s r t b => s!"iter({ppTy f}->{ppTy s},{ppKTm r},{ppKTm t},{ppKTm b})"

private def ppKFm : KFm → String
  | .bot => "bot"
  | .top => "top"
  | .eq _ s t => s!"({ppKTm s}={ppKTm t})"
  | .sub _ _ s t => s!"({ppKTm s}<={ppKTm t})"
  | .and a b => s!"({ppKFm a}/\\{ppKFm b})"
  | .or a b => s!"({ppKFm a}\\/{ppKFm b})"
  | .imp a b => s!"({ppKFm a}->{ppKFm b})"
  | .forall_ s b => s!"(forall {ppTy s}.{ppKFm b})"
  | .exists_ s b => s!"(exists {ppTy s}.{ppKFm b})"

private def showAx (g : Ctx) (a : KAxiom) : String :=
  match checkKAxiom g a with
  | none => "NONE"
  | some (phi, _) => ppKFm phi

#eval showAx [tyPureTree, tyPureTree] (.n2Unit)
#eval showAx [tyPureTree, tyPureTree] (.n2Pair (.var 0) (.var 1))
#eval showAx [tyPureTree, tyPureTree] (.s1 (.var 0))
#eval showAx [tyPureTree, tyPureTree] (.s2 (.var 0) (.var 0) (.var 1))
#eval showAx [tyPureTree, tyPureTree] (.s3L (.prod tyPureTree tyPureTree) .unit (.var 0))
#eval showAx [tyPureTree, tyPureTree] (.s3R .one (.pair (.var 0) (.var 1)) (.pair (.var 0) (.var 1)))
#eval showAx [tyPureTree, tyPureTree] (.s4 fPureTree (.inl .one (tyPureTree.prod tyPureTree) .unit) (ktmNode (.var 0) (.var 1)))
#eval showAx [tyN1, tyN1, tyN1] (.s5Trans (.var 0) (.var 1) (.var 2))
#eval showAx [tyPureTree, tyPureTree] (.s5NormMono (.var 0) (.var 1))
#eval showAx [tyN1, tyN1] (.n1AddZero (.var 0))
#eval showAx [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))
#eval showAx [tyPureTree, tyPureTree] (.d3BetaL (.prod tyPureTree tyPureTree) .unit ktmZeroN1 (ktmSucc (.var 0)))
#eval showAx [tyPureTree, tyPureTree] (.d3BetaR .one (.pair (.var 0) (.var 1)) ktmZeroN1 (ktmSucc (.snd (.var 0))))
#eval showAx [tyPureTree, tyPureTree] (.d5Mu fPureTree [tyN1] [KTm.var 0] (ktmNode (.var 0) (.var 1)))
#eval showAx [tyPureTree, tyPureTree] (.d5SumR .one (tyPureTree.prod tyPureTree) [tyN1] [KTm.var 0] (.pair (.var 0) (.var 1)))
#eval showAx [tyPureTree, tyPureTree] (.d5Prod tyPureTree tyPureTree [tyN1] [KTm.var 0] (.var 0) (.var 1))
#eval showAx [tyPureTree, tyPureTree] (.d5Var [tyN1] [KTm.var 0] 0 (.var 0))
#eval showAx [tyPureTree, tyPureTree] (.d5One [tyN1] [KTm.var 0])

def _probe : Unit := (0 : Nat)
