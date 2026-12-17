import MuPVLean
open MuPVLean

#print selectConstructiveIndAx
#print indHypAnte
#print fN1
#print tyN1
#print mkEqSym
#print mkEqTrans
#print mkCong
#print checkKAxiom

private def fmtTy : Ty → String
  | .zero => "0"
  | .one => "1"
  | .var n => s!"v{n}"
  | .sum a b => s!"({fmtTy a}+{fmtTy b})"
  | .prod a b => s!"({fmtTy a}*{fmtTy b})"
  | .mu f => s!"(mu {fmtTy f})"

private def fmtTm : KTm → String
  | .var n => s!"x{n}"
  | .absurd _ r => s!"abs({fmtTm r})"
  | .unit => "()"
  | .pair a b => s!"({fmtTm a},{fmtTm b})"
  | .fst r => s!"fst({fmtTm r})"
  | .snd r => s!"snd({fmtTm r})"
  | .inl _ _ r => s!"inl({fmtTm r})"
  | .inr _ _ r => s!"inr({fmtTm r})"
  | .case r u v => s!"case({fmtTm r},{fmtTm u},{fmtTm v})"
  | .in_ _ r => s!"in({fmtTm r})"
  | .out r => s!"out({fmtTm r})"
  | .map _ _ v _ => s!"map({fmtTm v})"
  | .norm r => s!"norm({fmtTm r})"
  | .add m n => s!"({fmtTm m}+{fmtTm n})"
  | .mul m n => s!"({fmtTm m}*{fmtTm n})"
  | .iter _ _ s st b => s!"iter({fmtTm s},{fmtTm st},{fmtTm b})"

private def fmtFm : KFm → String
  | .bot => "bot"
  | .top => "top"
  | .eq s a b => s!"({fmtTm a} ={fmtTy s} {fmtTm b})"
  | .sub s t a b => s!"({fmtTm a} <={fmtTy s},{fmtTy t} {fmtTm b})"
  | .and a b => s!"({fmtFm a} /\\ {fmtFm b})"
  | .or a b => s!"({fmtFm a} \\/ {fmtFm b})"
  | .imp a b => s!"({fmtFm a} -> {fmtFm b})"
  | .forall_ s b => s!"(FA {fmtTy s}. {fmtFm b})"
  | .exists_ s b => s!"(EX {fmtTy s}. {fmtFm b})"

private def fmtAx (G : Ctx) (a : KAxiom) : String :=
  match checkKAxiom G a with
  | none => "NONE"
  | some (f, _) => fmtFm f

#eval fmtAx [] (.n2Unit)
#eval fmtAx [tyN1] (.n2Inl tyN1 (.var 0))
#eval fmtAx [tyN1] (.n2Inr .one (.var 0))
#eval fmtAx [Ty.sum .one tyN1] (.n2In fN1 (.var 0))
#eval fmtAx [tyN1] (.s3L tyN1 (ktmZeroN1) (.unit))
#eval fmtAx [tyN1] (.s3R .one (ktmSucc (.var 0)) (.var 0))
#eval fmtAx [tyN1] (.s4 fN1 (ktmSucc (.var 0)) (.inr .one tyN1 (.var 0)))

def triple (q : KTm) : KTm := .add (.add q q) q
def _probe_end : True := 0
