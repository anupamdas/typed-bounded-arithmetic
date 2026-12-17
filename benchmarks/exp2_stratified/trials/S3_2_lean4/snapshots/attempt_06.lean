import MuPVLean
open MuPVLean

private def rhStep : KTm :=
  .case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0)))

def right_height_bounded (t b : KTm) : KTm :=
  .iter fPureTree tyN1 t rhStep b

def right_height (t : KTm) : KTm :=
  right_height_bounded t t.norm

example (sigma : Nat → KTm) : ktmSubst sigma (right_height (.var 0)) = right_height (sigma 0) := rfl

private def kptMatrix : KFm :=
  .imp (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2)))
       (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 2)))

private def kptBody : KFm := .forall_ tyPureTree kptMatrix
private def kptGoal : KFm := .exists_ tyPureTree kptBody
private def exWitnessFm : KFm := .exists_ tyPureTree (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 1)))

private def kptProof : KProof :=
  .orE (.lem exWitnessFm)
    (.existsE kptGoal (.hyp 0)
      (.existsI tyPureTree
        (.forall_ tyPureTree
          (.imp (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 3)))
                (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 3)))))
        (.var 0)
        (.forallI tyPureTree
          (.impI (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2)))
            (.hyp 1)))))
    (.existsI tyPureTree kptBody ktmLeaf
      (.forallI tyPureTree
        (.impI (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 1)))
          (.botE (.eq tyN1 (right_height ktmLeaf) (ktmSucc (.var 1)))
            (.impE (.hyp 1)
              (.existsI tyPureTree (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2))) (.var 0) (.hyp 0)))))))

private def kptEntry : KThmEntry :=
  { ctx := [tyN1, tyPureTree], goal := kptGoal, budget := some Footprint.muPV, proof := kptProof }

#eval checkModule [kptEntry]
#print EntryValid
#print mkN1Ind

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

#eval showAx [tyN1, tyN1] (.s4 fN1 (.inl .one tyN1 .unit) (.inr .one tyN1 (.var 0)))
#eval showAx [tyN1, tyN1] (.s4 fN1 (.inr .one tyN1 (.var 0)) (.inr .one tyN1 (.var 1)))
#eval showAx [tyN1, tyN1] (.d2Snd (.var 0) (.var 1))
#eval showAx [tyN1, tyN1] (.d3BetaL (.prod tyN1 tyN1) .unit ktmZeroN1 (ktmSucc (.snd (.var 0))))
#eval showAx [tyN1, tyN1] (.d3BetaR .one (.pair (.var 0) (.var 1)) ktmZeroN1 (ktmSucc (.snd (.var 0))))
#eval showAx [tyPureTree, tyPureTree] (.d4Beta fPureTree (.inr .one (tyPureTree.prod tyPureTree) (.pair (.var 0) (.var 1))))
#eval showAx [tyPureTree, tyPureTree] (.d5Var [tyPureTree] [KTm.iter fPureTree tyN1 (.var 0) rhStep ktmZeroN1] 0 (.var 0))
#eval showAx [tyPureTree, tyPureTree] (.d5SumL .one (.prod (.var 0) (.var 0)) [tyPureTree] [KTm.iter fPureTree tyN1 (.var 0) rhStep ktmZeroN1] .unit)
#eval showAx [tyPureTree, tyPureTree] (.d5SumR .one (.prod (.var 0) (.var 0)) [tyPureTree] [KTm.iter fPureTree tyN1 (.var 0) rhStep ktmZeroN1] (.pair (.var 0) (.var 1)))
#eval showAx [tyPureTree, tyPureTree] (.d5Prod (.var 0) (.var 0) [tyPureTree] [KTm.iter fPureTree tyN1 (.var 0) rhStep ktmZeroN1] (.var 0) (.var 1))

def _probe : Unit := (0 : Nat)
