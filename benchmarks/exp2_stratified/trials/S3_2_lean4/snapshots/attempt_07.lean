import MuPVLean
open MuPVLean

private def rhStep : KTm :=
  .case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0)))

def right_height_bounded (t b : KTm) : KTm :=
  .iter fPureTree tyN1 t rhStep b

def right_height (t : KTm) : KTm :=
  right_height_bounded t t.norm

#print n1_le_succ
#print n1_le_zero
#print n1_succ_le_mono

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

#eval showAx [tyN1] (.s4 fN1 (.var 0) (.inr .one tyN1 (.var 0)))
#eval showAx [tyN1, tyN1] (.s4 fN1 (ktmSucc (.var 0)) (.inr .one tyN1 (.var 1)))
#eval showAx [tyN1] (.s4 fN1 (.var 0) (.inl .one tyN1 .unit))
#eval showAx [tyN1] (.s4 fN1 (ktmSucc (.var 0)) (.inl .one tyN1 .unit))

private def n1LeSuccProof : KProof :=
  let v0 := KTm.var 0
  let pRefl := (mkSubReflOfTy tyN1 v0).getD (.hyp 0)
  let pInr := (KProof.ax (.s3R .one v0 v0)).andE2.impE (.orI2 .bot pRefl)
  (KProof.ax (.s4 fN1 v0 (.inr .one tyN1 v0))).andE2.impE (.orI2 .bot pInr)

private def n1LeSuccEntry : KThmEntry :=
  { ctx := [tyN1], goal := .sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0)), budget := some Footprint.muIPV, proof := n1LeSuccProof }

private def n1LeZeroProof : KProof :=
  let v0 := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD (.hyp 0)
  let pStep := (KProof.ax (.s5Trans ktmZeroN1 v0 (ktmSucc v0))).impE
    (.andI (.hyp 0) (.lemma 0 [v0]))
  (mkN1Ind v0 phi pBase pStep).getD (.hyp 0)

private def n1LeZeroEntry : KThmEntry :=
  { ctx := [tyN1], goal := .sub tyN1 tyN1 ktmZeroN1 (.var 0), budget := some Footprint.muIPV, proof := n1LeZeroProof }

private def rhBoundedLeafProof : KProof :=
  let vLeaf := KTm.inl .one (tyPureTree.prod tyPureTree) .unit
  let b := KTm.var 0
  let iterB := KTm.iter fPureTree tyN1 (.var 0) rhStep (ktmShift b)
  let mapped := KTm.map fPureTree [tyPureTree] vLeaf [iterB]
  let cand := iterStepCand fPureTree tyN1 vLeaf rhStep b
  let pMap1 := KProof.ax (.d5SumL .one (.prod (.var 0) (.var 0)) [tyPureTree] [iterB] .unit)
  let pMap2 := KProof.ax (.d5One [tyPureTree] [iterB])
  let pMap2Cong := mkCong (.sum .one (tyN1.prod tyN1)) (.inl .one (tyN1.prod tyN1) (.var 0)) (KTm.map .one [tyPureTree] .unit [iterB]) pMap2
  let pMappedEq := mkEqTrans (.sum .one (tyN1.prod tyN1)) mapped pMap1 pMap2Cong
  let pCand1 := mkCong tyN1 (ktmSubst0 (.var 0) rhStep) mapped pMappedEq
  let pCand2 := KProof.ax (.d3BetaL (tyN1.prod tyN1) .unit ktmZeroN1 (ktmSucc (.snd (.var 0))))
  let pCandEqZero := mkEqTrans tyN1 cand pCand1 pCand2
  let pZeroLeB := KProof.lemma 1 [b]
  let pCandLeB := KProof.eqE (.sub tyN1 tyN1 (.var 0) (ktmShift b)) (mkEqSym tyN1 cand pCandEqZero) pZeroLeB
  let pNormLe := (KProof.ax (.s5NormMono cand b)).impE pCandLeB
  let pI1 := (KProof.ax (.i1 fPureTree tyN1 vLeaf rhStep b)).impE pNormLe
  mkEqTrans tyN1 (right_height_bounded ktmLeaf b) pI1 pCandEqZero

private def rhBoundedLeafEntry : KThmEntry :=
  { ctx := [tyN1], goal := .eq tyN1 (right_height_bounded ktmLeaf (.var 0)) ktmZeroN1, budget := some Footprint.muIPV, proof := rhBoundedLeafProof }

#eval checkModule [n1LeSuccEntry]
#eval checkModule [n1LeSuccEntry, n1LeZeroEntry]
#eval checkModule [n1LeSuccEntry, n1LeZeroEntry, rhBoundedLeafEntry]

def _probe : Unit := (0 : Nat)
