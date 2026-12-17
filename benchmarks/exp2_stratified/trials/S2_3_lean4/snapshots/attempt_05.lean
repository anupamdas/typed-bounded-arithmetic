import MuPVLean
open MuPVLean

#print inferKType._f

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
  | .map _ _ v bs => s!"map({ppTm v}, [{String.intercalate "," (ppTmList bs)}])"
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

#eval showAx [.sum .one tyN1, tyN1] (KAxiom.i1 fN1 tyN1 (.var 0) ktmZeroN1 (.var 1))
#eval showAx [tyN1] (KAxiom.i1 fN1 tyN1 (.inl .one tyN1 .unit) ktmZeroN1 (.var 0))
#eval showAx [tyN1, tyN1] (KAxiom.n1AddZero (.var 0))
#eval showAx [tyN1, tyN1] (KAxiom.n1AddSucc (.var 0) (.var 1))
#eval showAx [tyN1, tyN1] (KAxiom.n1MulZero (.var 0))
#eval showAx [tyN1, tyN1] (KAxiom.n1MulSucc (.var 0) (.var 1))
#eval showAx [tyN1, tyN1] (KAxiom.s5Trans (.var 0) (.var 1) (.var 0))
#eval showAx [tyN1, tyN1] (KAxiom.s5NormMono (.var 0) (.var 1))
#eval showAx [tyN1] (KAxiom.n2In fN1 (.inl .one tyN1 .unit))
#eval showAx [tyN1] (KAxiom.s4 fN1 (.var 0) (.out (.var 0)))

def _probe : Nat := "probe"
