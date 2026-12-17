import MuPVLean
open MuPVLean

def rep_add_step (c : KTm) : KTm :=
  .case (.var 0) ktmZeroN1 (.add (.var 0) (ktmShift (ktmShift c)))

def rep_add (c n : KTm) : KTm :=
  .iter fN1 tyN1 n (rep_add_step c) (.mul n c)

example : inferKType [tyN1, tyN1] (rep_add (.var 0) (.var 1)) = some tyN1 := rfl
example (c0 n0 : KTm) : ktmSubst (scons c0 (scons n0 KTm.var)) (rep_add (.var 0) (.var 1)) = rep_add c0 n0 := rfl

#print checkModuleGo
#print checkKProof

mutual
def ppTm : KTm → String
  | .var n => s!"v{n}"
  | .absurd _ r => s!"absurd({ppTm r})"
  | .unit => "()"
  | .pair a b => s!"({ppTm a},{ppTm b})"
  | .fst r => s!"fst({ppTm r})"
  | .snd r => s!"snd({ppTm r})"
  | .inl _ _ r => s!"inl({ppTm r})"
  | .inr _ _ r => s!"inr({ppTm r})"
  | .case r u v => s!"case({ppTm r}; {ppTm u}; {ppTm v})"
  | .in_ _ r => s!"in({ppTm r})"
  | .out r => s!"out({ppTm r})"
  | .map g _ v bs => s!"map({ppTm v}, [{String.intercalate "," (ppTmList bs)}])"
  | .norm r => s!"norm({ppTm r})"
  | .add m n => s!"({ppTm m}+{ppTm n})"
  | .mul m n => s!"({ppTm m}*{ppTm n})"
  | .iter _ _ sc st bd => s!"iter({ppTm sc}; {ppTm st}; {ppTm bd})"
def ppTmList : List KTm → List String
  | [] => []
  | t :: ts => ppTm t :: ppTmList ts
end

def ppFm : KFm → String
  | .bot => "⊥"
  | .top => "⊤"
  | .eq _ s t => s!"({ppTm s} = {ppTm t})"
  | .sub _ _ s t => s!"({ppTm s} ≤ {ppTm t})"
  | .and a b => s!"({ppFm a} ∧ {ppFm b})"
  | .or a b => s!"({ppFm a} ∨ {ppFm b})"
  | .imp a b => s!"({ppFm a} → {ppFm b})"
  | .forall_ _ b => s!"(∀ {ppFm b})"
  | .exists_ _ b => s!"(∃ {ppFm b})"

def showAx (G : Ctx) (a : KAxiom) : String :=
  match checkKAxiom G a with
  | none => "NONE"
  | some (phi, _) => ppFm phi

#eval showAx [tyN1, tyN1] (KAxiom.i1 fN1 tyN1 (.inl .one tyN1 .unit) (rep_add_step (.var 0)) (.mul (.var 1) (.var 0)))
#eval showAx [tyN1, tyN1] (KAxiom.i1 fN1 tyN1 (.inr .one tyN1 (.var 1)) (rep_add_step (.var 0)) (.mul (ktmSucc (.var 1)) (.var 0)))
#eval showAx [tyN1, tyN1] (KAxiom.d5SumL .one (.var 0) [tyN1] [KTm.var 0] (.inl .one tyN1 .unit))
#eval showAx [tyN1, tyN1] (KAxiom.d5SumR .one (.var 0) [tyN1] [KTm.var 0] (.inr .one tyN1 (.var 1)))

def _probe : Nat := "probe"
