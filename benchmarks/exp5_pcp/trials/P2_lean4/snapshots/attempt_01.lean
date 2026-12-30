import MuPVLean
open MuPVLean

-- ============================================================================
-- Shared list/boolean helpers matching the specification checker
-- ============================================================================

private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
private def _beq  (a b : KTm) : KTm := .case a (ktmShift (_bnot b)) (ktmShift b)

private def _listHead (elt : Ty) (dflt xs : KTm) : KTm :=
  .case (.out xs) (ktmShift dflt) (.fst (.var 0))
private def _listTail (elt : Ty) (xs : KTm) : KTm :=
  .case (.out xs) (ktmNil elt) (.snd (.var 0))
private def _listDrop (elt : Ty) (xs k : KTm) : KTm :=
  .iter fN1 (tyList elt) k
    (.case (.var 0) (ktmShift (ktmShift xs)) (_listTail elt (.var 0)))
    xs
private def _listNth (elt : Ty) (dflt xs idx : KTm) : KTm :=
  _listHead elt dflt (_listDrop elt xs idx)
private def _w2Nth (w idx : KTm) : KTm := _listNth tyTwo ktmFF w idx

-- ============================================================================
-- Fixed object-level types & macros matching the specification checker
-- ============================================================================

private def tyLit : Ty := .prod tyN1 tyTwo
private def tyClause3 : Ty := .prod tyLit (.prod tyLit tyLit)
private def tyIClause3 : Ty := .prod tyN1 tyClause3
private def tyCNF3 : Ty := tyList tyIClause3
private def tySym8 : Ty := .prod tyTwo (.prod tyTwo tyTwo)
private def tySuperAssign : Ty := tyList tySym8

private def _sym8Nth (y idx : KTm) : KTm := _listNth tySym8 (.pair ktmFF (.pair ktmFF ktmFF)) y idx
private def _sym8Eq (a b : KTm) : KTm :=
  _band (_beq (.fst a) (.fst b)) (_band (_beq (.fst (.snd a)) (.fst (.snd b))) (_beq (.snd (.snd a)) (.snd (.snd b))))
private def _evalClauseBits (signs vals : KTm) : KTm :=
  _bor (_beq (.fst vals) (.fst signs))
       (_bor (_beq (.fst (.snd vals)) (.fst (.snd signs))) (_beq (.snd (.snd vals)) (.snd (.snd signs))))
private def _clauseSigns (c : KTm) : KTm :=
  .pair (.snd (.fst c)) (.pair (.snd (.fst (.snd c))) (.snd (.snd (.snd c))))
private def _clauseTuple (u c : KTm) : KTm :=
  .pair (_w2Nth u (.fst (.fst c))) (.pair (_w2Nth u (.fst (.fst (.snd c)))) (_w2Nth u (.fst (.snd (.snd c)))))
private def _evalClause3 (u c : KTm) : KTm := _evalClauseBits (_clauseSigns c) (_clauseTuple u c)
private def _evalCon1 (u y ic : KTm) : KTm :=
  _band (_evalClauseBits (_clauseSigns (.snd ic)) (_sym8Nth y (.fst ic)))
        (_beq (.fst (_sym8Nth y (.fst ic))) (_w2Nth u (.fst (.fst (.snd ic)))))
private def _evalCon2 (u y ic : KTm) : KTm :=
  _band (_evalClauseBits (_clauseSigns (.snd ic)) (_sym8Nth y (.fst ic)))
        (_beq (.fst (.snd (_sym8Nth y (.fst ic)))) (_w2Nth u (.fst (.fst (.snd (.snd ic))))))
private def _evalCon3 (u y ic : KTm) : KTm :=
  _band (_evalClauseBits (_clauseSigns (.snd ic)) (_sym8Nth y (.fst ic)))
        (_beq (.snd (.snd (_sym8Nth y (.fst ic)))) (_w2Nth u (.fst (.snd (.snd (.snd ic))))))

def eval_3cnf_at (cap u phi : KTm) : KTm :=
  .iter (fList tyIClause3) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalClause3 (ktmShift (ktmShift u)) (.snd (.fst (.var 0)))) (.snd (.var 0))))
    cap
def eval_3cnf (u phi : KTm) : KTm := eval_3cnf_at (.norm phi) u phi

def arity_red_at (cap u y phi : KTm) : KTm :=
  .iter (fList tyIClause3) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalCon1 (ktmShift (ktmShift u)) (ktmShift (ktmShift y)) (.fst (.var 0)))
        (ktmCons tyTwo (_evalCon2 (ktmShift (ktmShift u)) (ktmShift (ktmShift y)) (.fst (.var 0)))
          (ktmCons tyTwo (_evalCon3 (ktmShift (ktmShift u)) (ktmShift (ktmShift y)) (.fst (.var 0)))
            (.snd (.var 0))))))
    cap
def arity_red (u y phi : KTm) : KTm := arity_red_at (.norm phi) u y phi

def super_consistent (u y phi : KTm) : KTm :=
  .iter (fList tyIClause3) tyTwo phi
    (.case (.var 0) ktmTT
      (_band (_sym8Eq (_sym8Nth (ktmShift (ktmShift y)) (.fst (.fst (.var 0))))
                      (_clauseTuple (ktmShift (ktmShift u)) (.snd (.fst (.var 0)))))
             (.snd (.var 0))))
    ktmTT

-- ============================================================================
-- Exported w2_len and count_ff macros
-- ============================================================================

private def _w2_len_step : KTm :=
  .case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0)))

private def _w2_len_at (cap w : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 w _w2_len_step cap

def w2_len (w : KTm) : KTm := _w2_len_at (.norm w) w

private def _count_ff_rhs (b acc : KTm) : KTm :=
  .case b (ktmSucc (ktmShift acc)) (ktmShift acc)

private def _count_ff_step : KTm :=
  .case (.var 0) ktmZeroN1 (_count_ff_rhs (.fst (.var 0)) (.snd (.var 0)))

private def _count_ff_at (cap w : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 w _count_ff_step cap

def count_ff (w : KTm) : KTm := _count_ff_at (.norm w) w

-- ============================================================================
-- Proof Construction Combinators
-- ============================================================================

private def mkEqChain (sig : Ty) : List (KTm × KProof) → KTm → KProof
  | [], t => .eqI t
  | [(_, p)], _ => p
  | (s, p) :: rest, endTm => mkEqTrans sig s p (mkEqChain sig rest endTm)

private def mkCong2 (rho : Ty) (f : KTm → KTm → KTm) (a1 a2 b1 _b2 : KTm) (pa pb : KProof) : KProof :=
  let p1 := mkCong rho (f (.var 0) (ktmShift b1)) a1 pa
  let p2 := mkCong rho (f (ktmShift a2) (.var 0)) b1 pb
  mkEqTrans rho (f a1 b1) p1 p2

private def mkRewriteSubL (sig tau : Ty) (_a1 _a2 b : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (.sub sig tau (.var 0) (ktmShift b)) pEq pSub

private def mkRewriteSubR (sig tau : Ty) (a _b1 _b2 : KTm) (pEq pSub : KProof) : KProof :=
  .eqE (.sub sig tau (ktmShift a) (.var 0)) pEq pSub

private def mkRewriteEqL (sig : Ty) (_a1 _a2 b : KTm) (pEq pOrig : KProof) : KProof :=
  .eqE (.eq sig (.var 0) (ktmShift b)) pEq pOrig

private def mkSubTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  .impE (.ax (.s5Trans a b c)) (.andI p1 p2)

private def mkSubChain : KTm → List (KTm × KProof) → KProof
  | a, [] => (mkSubReflOfTy tyN1 a).getD .topI
  | _, [(_, p)] => p
  | a, (b, p1) :: rest =>
      let tailLast := match rest.getLast? with | some (c, _) => c | none => b
      mkSubTrans a b tailLast p1 (mkSubChain b rest)

private def mkImpChain : List KFm → KProof → KProof
  | [], body => body
  | h :: hs, body => .impI h (mkImpChain hs body)

private def mkImpApp : KProof → List KProof → KProof
  | p, [] => p
  | p, a :: as_ => mkImpApp (.impE p a) as_

private def mkTwoCasesWithEq (scrut : KTm) (goal : KFm) (pFF pTT : KProof) : KProof :=
  let motive := KFm.imp (.eq tyTwo (ktmShift scrut) (.var 0)) (kfmShift goal)
  let brFF := KProof.impI (.eq tyTwo scrut ktmFF) pFF
  let brTT := KProof.impI (.eq tyTwo scrut ktmTT) pTT
  .impE (mkTwoCases scrut motive brFF brTT) (.eqI scrut)

private def mkGroundAdd : (a b : Nat) → KProof
  | 0, b => .ax (.n1AddZero (ktmNat b))
  | a + 1, b =>
      let p1 := KProof.ax (.n1AddSucc (ktmNat a) (ktmNat b))
      let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat a) (ktmNat b)) (mkGroundAdd a b)
      mkEqTrans tyN1 (.add (ktmNat (a + 1)) (ktmNat b)) p1 p2

private def mkN1LeSuccInline (x : KTm) : KProof :=
  let s3r := KProof.ax (.s3R .one x x)
  let xRefl := (mkSubReflOfTy tyN1 x).getD .topI
  let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot xRefl)
  let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
  .impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)

private def mkGroundLeSteps (start : Nat) : Nat → KProof
  | 0 => (mkSubReflOfTy tyN1 (ktmNat start)).getD .topI
  | d + 1 =>
      let mid := start + d
      mkSubTrans (ktmNat start) (ktmNat mid) (ktmNat (mid + 1))
        (mkGroundLeSteps start d) (mkN1LeSuccInline (ktmNat mid))

private def mkGroundLe (a b : Nat) : KProof :=
  mkGroundLeSteps a (b - a)

private def mkClosedMapId : (t : Ty) → (alphas : List Ty) → (bs : List KTm) → (x : KTm) → KProof
  | .one, alphas, bs, x =>
      let bsG1 := ktmRenList (upRen Nat.succ) bs
      let p1 := KProof.ax (.d1One x)
      let p2 := mkCong .one (.map .one alphas (.var 0) bsG1) x p1
      let p3 := KProof.ax (.d5One alphas bs)
      let p4 := mkEqSym .one x p1
      mkEqChain .one [(.map .one alphas x bs, p2), (.map .one alphas .unit bs, p3), (.unit, p4)] x
  | .sum .one .one, alphas, bs, x =>
      let bsG1 := ktmRenList (upRen Nat.succ) bs
      let motive := KFm.eq tyTwo (.map tyTwo alphas (.var 0) bsG1) (.var 0)
      let pFF :=
        let q1 := KProof.ax (.d5SumL .one .one alphas bs .unit)
        let q2 := mkCong tyTwo (.inl .one .one (.var 0)) (.map .one alphas .unit bs) (.ax (.d5One alphas bs))
        mkEqTrans tyTwo (.map tyTwo alphas ktmFF bs) q1 q2
      let pTT :=
        let q1 := KProof.ax (.d5SumR .one .one alphas bs .unit)
        let q2 := mkCong tyTwo (.inr .one .one (.var 0)) (.map .one alphas .unit bs) (.ax (.d5One alphas bs))
        mkEqTrans tyTwo (.map tyTwo alphas ktmTT bs) q1 q2
      mkTwoCases x motive pFF pTT
  | .prod s1 s2, alphas, bs, x =>
      let prodTy := Ty.prod s1 s2
      let bsG1 := ktmRenList (upRen Nat.succ) bs
      let fx := KTm.fst x
      let sx := KTm.snd x
      let pairFS := KTm.pair fx sx
      let pEta := KProof.ax (.d2Eta x)
      let p1 := mkCong prodTy (.map prodTy alphas (.var 0) bsG1) x pEta
      let p2 := KProof.ax (.d5Prod s1 s2 alphas bs fx sx)
      let pRec1 := mkClosedMapId s1 alphas bs fx
      let pRec2 := mkClosedMapId s2 alphas bs sx
      let p3 := mkCong2 prodTy KTm.pair (.map s1 alphas fx bs) fx (.map s2 alphas sx bs) sx pRec1 pRec2
      let p4 := mkEqSym prodTy x pEta
      mkEqChain prodTy
        [ (.map prodTy alphas x bs, p1)
        , (.map prodTy alphas pairFS bs, p2)
        , (.pair (.map s1 alphas fx bs) (.map s2 alphas sx bs), p3)
        , (pairFS, p4) ] x
  | .mu (.sum .one (.var 0)), alphas, bs, x =>
      let bsG1 := ktmRenList (upRen Nat.succ) bs
      let phi := KFm.eq tyN1 (.map tyN1 alphas (.var 0) bsG1) (.var 0)
      let pBase : KProof :=
        let recMap := KTm.map tyN1 alphas (.var 0) bsG1
        let outerAlphas := tyN1 :: alphas
        let outerBs := recMap :: bs
        let inlU := KTm.inl .one tyN1 .unit
        let p1 := KProof.ax (.d5Mu fN1 alphas bs inlU)
        let p2raw := KProof.ax (.d5SumL .one (.var 0) outerAlphas outerBs .unit)
        let p2 := mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 outerAlphas inlU outerBs) p2raw
        let p3raw := KProof.ax (.d5One outerAlphas outerBs)
        let p3 := mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) (.map .one outerAlphas .unit outerBs) p3raw
        mkEqChain tyN1
          [ (.map tyN1 alphas ktmZeroN1 bs, p1)
          , (.in_ fN1 (.map fN1 outerAlphas inlU outerBs), p2)
          , (.in_ fN1 (.inl .one tyN1 (.map .one outerAlphas .unit outerBs)), p3) ] ktmZeroN1
      let pSucc : KProof :=
        let k := KTm.var 0
        let bsG2 := ktmRenList (upRen Nat.succ) bsG1
        let recMapS := KTm.map tyN1 alphas (.var 0) bsG2
        let outerAlphas := tyN1 :: alphas
        let outerBsS := recMapS :: bsG1
        let inrK := KTm.inr .one tyN1 k
        let p1 := KProof.ax (.d5Mu fN1 alphas bsG1 inrK)
        let p2raw := KProof.ax (.d5SumR .one (.var 0) outerAlphas outerBsS k)
        let p2 := mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 outerAlphas inrK outerBsS) p2raw
        let p3raw := KProof.ax (.d5Var outerAlphas outerBsS 0 k)
        let p3 := mkCong tyN1 (ktmSucc (.var 0)) (.map (.var 0) outerAlphas k outerBsS) p3raw
        let p4 := mkCong tyN1 (ktmSucc (.var 0)) (.map tyN1 alphas k bsG1) (.hyp 0)
        mkEqChain tyN1
          [ (.map tyN1 alphas (ktmSucc k) bsG1, p1)
          , (.in_ fN1 (.map fN1 outerAlphas inrK outerBsS), p2)
          , (ktmSucc (.map (.var 0) outerAlphas k outerBsS), p3)
          , (ktmSucc (.map tyN1 alphas k bsG1), p4) ] (ktmSucc k)
      (mkN1Ind x phi pBase pSucc).getD .topI
  | _, _, _, _ => .topI

private def mkListIterNilPrf (elemTy sig : Ty) (uNil uCons bound : KTm) (pBoundNorm : KProof) : KProof :=
  let fBody := fList elemTy
  let muTy := tyList elemTy
  let step := KTm.case (.var 0) uNil uCons
  let v := KTm.inl .one (.prod elemTy muTy) .unit
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  let mapped := KTm.map fBody [muTy] v [iterBranch]
  let cand := ktmSubst0 mapped step
  let sumTy := Ty.sum .one (.prod elemTy sig)
  let targetInl := KTm.inl .one (.prod elemTy sig) .unit
  let pMap1 := KProof.ax (.d5SumL .one (.prod elemTy (.var 0)) [muTy] [iterBranch] .unit)
  let pMap2 := mkCong sumTy (.inl .one (.prod elemTy sig) (.var 0))
    (.map .one [muTy] .unit [iterBranch]) (.ax (.d5One [muTy] [iterBranch]))
  let pMapped := mkEqTrans sumTy mapped pMap1 pMap2
  let pCand1 := mkCong sig step mapped pMapped
  let uNil' := ktmSubst (upKtm (scons targetInl KTm.var)) uNil
  let uCons' := ktmSubst (upKtm (scons targetInl KTm.var)) uCons
  let nilRes := ktmSubst0 .unit uNil'
  let pBeta := KProof.ax (.d3BetaL (.prod elemTy sig) .unit uNil' uCons')
  let pCandEq := mkEqTrans sig cand pCand1 pBeta
  let pNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pCandLe := mkRewriteSubL tyN1 tyN1 (.norm nilRes) (.norm cand) (.norm bound)
    (mkEqSym tyN1 (.norm cand) pNormEq) pBoundNorm
  let pI1 := KProof.impE (.ax (.i1 fBody sig v step bound)) pCandLe
  mkEqTrans sig (.iter fBody sig (ktmNil elemTy) step bound) pI1 pCandEq

private def mkListIterConsRawPrf (elemTy sig : Ty) (uNil uCons bound h rest : KTm)
    (mkRhs : (Nat → Nat) → KTm → KTm → KTm) (pRhsNormLe : KProof) : KProof :=
  let fBody := fList elemTy
  let muTy := tyList elemTy
  let step := KTm.case (.var 0) uNil uCons
  let v := KTm.inr .one (.prod elemTy muTy) (.pair h rest)
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  let recCall := KTm.iter fBody sig rest step bound
  let mapped := KTm.map fBody [muTy] v [iterBranch]
  let cand := ktmSubst0 mapped step
  let prodTy := Ty.prod elemTy sig
  let sumTy := Ty.sum .one prodTy
  let pairTm := KTm.pair h recCall
  let targetInr := KTm.inr .one prodTy pairTm
  let pMap1 := KProof.ax (.d5SumR .one (.prod elemTy (.var 0)) [muTy] [iterBranch] (.pair h rest))
  let pProd := KProof.ax (.d5Prod elemTy (.var 0) [muTy] [iterBranch] h rest)
  let pElem := mkClosedMapId elemTy [muTy] [iterBranch] h
  let pVar := KProof.ax (.d5Var [muTy] [iterBranch] 0 rest)
  let pPair := mkCong2 prodTy KTm.pair
    (.map elemTy [muTy] h [iterBranch]) h
    (.map (.var 0) [muTy] rest [iterBranch]) recCall pElem pVar
  let pMap2 := mkCong sumTy (.inr .one prodTy (.var 0))
    (.map (.prod elemTy (.var 0)) [muTy] (.pair h rest) [iterBranch])
    (mkEqTrans prodTy (.map (.prod elemTy (.var 0)) [muTy] (.pair h rest) [iterBranch]) pProd pPair)
  let pMapped := mkEqTrans sumTy mapped pMap1 pMap2
  let pCand1 := mkCong sig step mapped pMapped
  let uNil' := ktmSubst (upKtm (scons targetInr KTm.var)) uNil
  let uCons' := ktmSubst (upKtm (scons targetInr KTm.var)) uCons
  let pBeta := KProof.ax (.d3BetaR .one pairTm uNil' uCons')
  let mid0 := mkRhs id (.fst pairTm) (.snd pairTm)
  let mid1 := mkRhs id h (.snd pairTm)
  let rhs := mkRhs id h recCall
  let tmpl1 := mkRhs Nat.succ (.var 0) (ktmShift (.snd pairTm))
  let pFst := mkCong sig tmpl1 (.fst pairTm) (.ax (.d2Fst h recCall))
  let tmpl2 := mkRhs Nat.succ (ktmShift h) (.var 0)
  let pSnd := mkCong sig tmpl2 (.snd pairTm) (.ax (.d2Snd h recCall))
  let pCandEq := mkEqChain sig
    [ (cand, pCand1)
    , (ktmSubst0 targetInr step, pBeta)
    , (mid0, pFst)
    , (mid1, pSnd) ] rhs
  let pNormEq := mkCong tyN1 (.norm (.var 0)) cand pCandEq
  let pCandLe := mkRewriteSubL tyN1 tyN1 (.norm rhs) (.norm cand) (.norm bound)
    (mkEqSym tyN1 (.norm cand) pNormEq) pRhsNormLe
  let pI1 := KProof.impE (.ax (.i1 fBody sig v step bound)) pCandLe
  mkEqTrans sig (.iter fBody sig (ktmCons elemTy h rest) step bound) pI1 pCandEq

-- ============================================================================
-- Module Builder & Verification Bridge
-- ============================================================================

private structure ModState where
  entries : List KThmEntry := []

private def ModState.add (st : ModState) (ctx : Ctx) (goal : KFm) (proof : KProof) : ModState × Nat :=
  let lid := st.entries.length
  let e : KThmEntry := { ctx := ctx, goal := goal, budget := some Footprint.muIPV, proof := proof }
  ({ entries := st.entries ++ [e] }, lid)

private structure BuiltModule where
  entries : List KThmEntry
  idx_w2_len_nil : Nat
  idx_w2_len_cons : Nat
  idx_count_ff_nil : Nat
  idx_count_ff_cons : Nat
  idx_eval_3cnf_at_nil : Nat
  idx_eval_3cnf_at_cons : Nat
  idx_arity_red_at_nil : Nat
  idx_arity_red_at_cons : Nat
  idx_super_consistent_nil : Nat
  idx_super_consistent_cons : Nat
  idx_arity_red_count : Nat
  idx_arity_red_complete : Nat
  idx_arity_red_unsat_le : Nat
  idx_arity_red_gap_preserve : Nat

private def buildAllEntries : BuiltModule := Id.run do
  let mut st : ModState := {}

  -- --------------------------------------------------------------------------
  -- Part A: N1 Arithmetic in muIPV
  -- --------------------------------------------------------------------------

  -- add_zero_r : [m] |- m + 0 = m
  let (st', lid_add_zero_r) := st.add [tyN1]
    (.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0))
    (let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
     let pBase := KProof.ax (.n1AddZero ktmZeroN1)
     let pSucc :=
       let k := KTm.var 0
       mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1)
         (.ax (.n1AddSucc k ktmZeroN1))
         (mkCong tyN1 (ktmSucc (.var 0)) (.add k ktmZeroN1) (.hyp 0))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_succ_r : [m, n] |- m + succ(n) = succ(m + n)
  let (st', lid_add_succ_r) := st.add [tyN1, tyN1]
    (.eq tyN1 (.add (.var 0) (ktmSucc (.var 1))) (ktmSucc (.add (.var 0) (.var 1))))
    (let nShifted := KTm.var 2
     let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc nShifted)) (ktmSucc (.add (.var 0) nShifted))
     let pBase :=
       let p1 := KProof.ax (.n1AddZero (ktmSucc (.var 1)))
       let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.var 1)
         (mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (.ax (.n1AddZero (.var 1))))
       mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc (.var 1))) p1 p2
     let pSucc :=
       let k := KTm.var 0
       let nS := KTm.var 2
       let p1 := KProof.ax (.n1AddSucc k (ktmSucc nS))
       let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k (ktmSucc nS)) (.hyp 0)
       let p3 := mkCong tyN1 (ktmSucc (.var 0)) (ktmSucc (.add k nS))
         (mkEqSym tyN1 (.add (ktmSucc k) nS) (.ax (.n1AddSucc k nS)))
       mkEqChain tyN1
         [ (.add (ktmSucc k) (ktmSucc nS), p1)
         , (ktmSucc (.add k (ktmSucc nS)), p2)
         , (ktmSucc (ktmSucc (.add k nS)), p3) ] (ktmSucc (.add (ktmSucc k) nS))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_comm : [m, n] |- m + n = n + m
  let (st', lid_add_comm) := st.add [tyN1, tyN1]
    (.eq tyN1 (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)))
    (let nShifted := KTm.var 2
     let phi := KFm.eq tyN1 (.add (.var 0) nShifted) (.add nShifted (.var 0))
     let pBase :=
       mkEqTrans tyN1 (.add ktmZeroN1 (.var 1))
         (.ax (.n1AddZero (.var 1)))
         (mkEqSym tyN1 (.add (.var 1) ktmZeroN1) (.lemma lid_add_zero_r [.var 1]))
     let pSucc :=
       let k := KTm.var 0
       let nS := KTm.var 2
       let p1 := KProof.ax (.n1AddSucc k nS)
       let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k nS) (.hyp 0)
       let p3 := mkEqSym tyN1 (.add nS (ktmSucc k)) (.lemma lid_add_succ_r [nS, k])
       mkEqChain tyN1
         [ (.add (ktmSucc k) nS, p1)
         , (ktmSucc (.add k nS), p2)
         , (ktmSucc (.add nS k), p3) ] (.add nS (ktmSucc k))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_assoc : [a, b, c] |- (a + b) + c = a + (b + c)
  let (st', lid_add_assoc) := st.add [tyN1, tyN1, tyN1]
    (.eq tyN1 (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))))
    (let bS := KTm.var 2
     let cS := KTm.var 3
     let phi := KFm.eq tyN1 (.add (.add (.var 0) bS) cS) (.add (.var 0) (.add bS cS))
     let pBase :=
       let b := KTm.var 1
       let c := KTm.var 2
       let p1 := mkCong tyN1 (.add (.var 0) (ktmShift c)) (.add ktmZeroN1 b) (.ax (.n1AddZero b))
       let p2 := mkEqSym tyN1 (.add ktmZeroN1 (.add b c)) (.ax (.n1AddZero (.add b c)))
       mkEqTrans tyN1 (.add (.add ktmZeroN1 b) c) p1 p2
     let pSucc :=
       let k := KTm.var 0
       let p1 := mkCong tyN1 (.add (.var 0) (ktmShift cS)) (.add (ktmSucc k) bS) (.ax (.n1AddSucc k bS))
       let p2 := KProof.ax (.n1AddSucc (.add k bS) cS)
       let p3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (.add k bS) cS) (.hyp 0)
       let p4 := mkEqSym tyN1 (.add (ktmSucc k) (.add bS cS)) (.ax (.n1AddSucc k (.add bS cS)))
       mkEqChain tyN1
         [ (.add (.add (ktmSucc k) bS) cS, p1)
         , (.add (ktmSucc (.add k bS)) cS, p2)
         , (ktmSucc (.add (.add k bS) cS), p3)
         , (ktmSucc (.add k (.add bS cS)), p4) ] (.add (ktmSucc k) (.add bS cS))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- le_zero : [n] |- 0 <= n
  let (st', lid_le_zero) := st.add [tyN1]
    (.sub tyN1 tyN1 ktmZeroN1 (.var 0))
    (let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
     let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
     let pSucc :=
       let k := KTm.var 0
       mkSubTrans ktmZeroN1 k (ktmSucc k) (.hyp 0) (mkN1LeSuccInline k)
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- succ_le_mono_swapped : [n, m] |- m <= n -> succ(m) <= succ(n)
  let (st', lid_succ_le_swapped) := st.add [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0))))
    (let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 2)) (ktmSucc (.var 0)))
     let pBase : KProof :=
       let m0 := KTm.var 1
       let s4 := KProof.ax (.s4 fN1 m0 (.inl .one tyN1 .unit))
       let hOr := KProof.impE (.andE1 s4) (.hyp 0)
       let refl0 := (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1)).getD .topI
       let eqCase := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1))
         (mkEqSym tyN1 m0 (.hyp 0)) refl0
       let hS3L := KProof.ax (.s3L tyN1 m0 .unit)
       let hS1 := KProof.ax (.s1 m0)
       let goalBase := KFm.sub tyN1 tyN1 (ktmSucc m0) (ktmSucc ktmZeroN1)
       let hBotOrSub1 := KProof.impE (.andE1 hS3L) (.hyp 0)
       let br1 := KProof.botE goalBase (.hyp 0)
       let br2 := KProof.botE goalBase (.impE (.andE1 hS1) (.hyp 0))
       .impI (.sub tyN1 tyN1 m0 ktmZeroN1) (.orE hOr eqCase (.orE hBotOrSub1 br1 br2))
     let pSucc : KProof :=
       let k := KTm.var 0
       let mS := KTm.var 2
       let goalS := KFm.sub tyN1 tyN1 (ktmSucc mS) (ktmSucc (ktmSucc k))
       let s4 := KProof.ax (.s4 fN1 mS (.inr .one tyN1 k))
       let hOr := KProof.impE (.andE1 s4) (.hyp 0)
       let reflSucc := (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc k))).getD .topI
       let brEq := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k))))
         (mkEqSym tyN1 mS (.hyp 0)) reflSucc
       let s3r := KProof.ax (.s3R .one mS k)
       let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0)
       let brBot := KProof.botE goalS (.hyp 0)
       let brSub := mkSubTrans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))
         (.impE (.hyp 3) (.hyp 0)) (mkN1LeSuccInline (ktmSucc k))
       .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq (.orE hOr2 brBot brSub))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- succ_le_mono : [m, n] |- m <= n -> succ(m) <= succ(n)
  let (st', lid_succ_le_mono) := st.add [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))))
    (.lemma lid_succ_le_swapped [.var 1, .var 0])
  st := st'

  -- le_add_r_swapped : [b, a] |- a <= a + b
  let (st', lid_le_add_r_swapped) := st.add [tyN1, tyN1]
    (.sub tyN1 tyN1 (.var 1) (.add (.var 1) (.var 0)))
    (let aS := KTm.var 2
     let phi := KFm.sub tyN1 tyN1 aS (.add aS (.var 0))
     let pBase :=
       let a := KTm.var 1
       mkRewriteSubR tyN1 tyN1 a a (.add a ktmZeroN1)
         (mkEqSym tyN1 (.add a ktmZeroN1) (.lemma lid_add_zero_r [a]))
         ((mkSubReflOfTy tyN1 a).getD .topI)
     let pSucc :=
       let k := KTm.var 0
       let p1 := mkSubTrans aS (.add aS k) (ktmSucc (.add aS k)) (.hyp 0) (mkN1LeSuccInline (.add aS k))
       mkRewriteSubR tyN1 tyN1 aS (ktmSucc (.add aS k)) (.add aS (ktmSucc k))
         (mkEqSym tyN1 (.add aS (ktmSucc k)) (.lemma lid_add_succ_r [aS, k])) p1
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- le_add_l : [a, b] |- b <= a + b
  let (st', lid_le_add_l) := st.add [tyN1, tyN1]
    (.sub tyN1 tyN1 (.var 1) (.add (.var 0) (.var 1)))
    (mkRewriteSubR tyN1 tyN1 (.var 1) (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1))
      (.lemma lid_add_comm [.var 1, .var 0])
      (.lemma lid_le_add_r_swapped [.var 0, .var 1]))
  st := st'

  -- add_le_mono_l : [c, a, b] |- a <= b -> c + a <= c + b
  let (st', lid_add_le_mono_l) := st.add [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 2)) (.sub tyN1 tyN1 (.add (.var 0) (.var 1)) (.add (.var 0) (.var 2))))
    (let aS := KTm.var 2
     let bS := KTm.var 3
     let phi := KFm.imp (.sub tyN1 tyN1 aS bS) (.sub tyN1 tyN1 (.add (.var 0) aS) (.add (.var 0) bS))
     let pBase :=
       let a := KTm.var 1
       let b := KTm.var 2
       .impI (.sub tyN1 tyN1 a b)
         (let q1 := mkRewriteSubL tyN1 tyN1 a (.add ktmZeroN1 a) b
            (mkEqSym tyN1 (.add ktmZeroN1 a) (.ax (.n1AddZero a))) (.hyp 0)
          mkRewriteSubR tyN1 tyN1 (.add ktmZeroN1 a) b (.add ktmZeroN1 b)
            (mkEqSym tyN1 (.add ktmZeroN1 b) (.ax (.n1AddZero b))) q1)
     let pSucc :=
       let k := KTm.var 0
       .impI (.sub tyN1 tyN1 aS bS)
         (let ihApp := KProof.impE (.hyp 1) (.hyp 0)
          let qSucc := KProof.impE (.lemma lid_succ_le_mono [.add k aS, .add k bS]) ihApp
          let q1 := mkRewriteSubL tyN1 tyN1 (ktmSucc (.add k aS)) (.add (ktmSucc k) aS) (ktmSucc (.add k bS))
            (mkEqSym tyN1 (.add (ktmSucc k) aS) (.ax (.n1AddSucc k aS))) qSucc
          mkRewriteSubR tyN1 tyN1 (.add (ktmSucc k) aS) (ktmSucc (.add k bS)) (.add (ktmSucc k) bS)
            (mkEqSym tyN1 (.add (ktmSucc k) bS) (.ax (.n1AddSucc k bS))) q1)
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_le_mono : [a, b, c, d] |- a <= b -> c <= d -> a + c <= b + d
  let (st', lid_add_le_mono) := st.add [tyN1, tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1))
      (.imp (.sub tyN1 tyN1 (.var 2) (.var 3))
            (.sub tyN1 tyN1 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))))
    (let a := KTm.var 0; let b := KTm.var 1; let c := KTm.var 2; let d := KTm.var 3
     mkImpChain [.sub tyN1 tyN1 a b, .sub tyN1 tyN1 c d]
       (let pCA_CB := KProof.impE (.lemma lid_add_le_mono_l [c, a, b]) (.hyp 1)
        let pAC_CB := mkRewriteSubL tyN1 tyN1 (.add c a) (.add a c) (.add c b) (.lemma lid_add_comm [c, a]) pCA_CB
        let pAC_BC := mkRewriteSubR tyN1 tyN1 (.add a c) (.add c b) (.add b c) (.lemma lid_add_comm [c, b]) pAC_CB
        let pBC_BD := KProof.impE (.lemma lid_add_le_mono_l [b, c, d]) (.hyp 0)
        mkSubTrans (.add a c) (.add b c) (.add b d) pAC_BC pBC_BD))
  st := st'

  -- mul_zero_r : [m] |- m * 0 = 0
  let (st', lid_mul_zero_r) := st.add [tyN1]
    (.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1)
    (let phi := KFm.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1
     let pBase := KProof.ax (.n1MulZero ktmZeroN1)
     let pSucc :=
       let k := KTm.var 0
       let p1 := KProof.ax (.n1MulSucc k ktmZeroN1)
       let p2 := KProof.ax (.n1AddZero (.mul k ktmZeroN1))
       mkEqChain tyN1
         [ (.mul (ktmSucc k) ktmZeroN1, p1)
         , (.add ktmZeroN1 (.mul k ktmZeroN1), p2)
         , (.mul k ktmZeroN1, .hyp 0) ] ktmZeroN1
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_swap_left : [x, y, z] |- x + (y + z) = y + (x + z)
  let (st', lid_add_swap_left) := st.add [tyN1, tyN1, tyN1]
    (.eq tyN1 (.add (.var 0) (.add (.var 1) (.var 2))) (.add (.var 1) (.add (.var 0) (.var 2))))
    (let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
     let p1 := mkEqSym tyN1 (.add (.add x y) z) (.lemma lid_add_assoc [x, y, z])
     let p2 := mkCong tyN1 (.add (.var 0) (ktmShift z)) (.add x y) (.lemma lid_add_comm [x, y])
     let p3 := KProof.lemma lid_add_assoc [y, x, z]
     mkEqChain tyN1
       [ (.add x (.add y z), p1)
       , (.add (.add x y) z, p2)
       , (.add (.add y x) z, p3) ] (.add y (.add x z)))
  st := st'

  -- mul_succ_r : [m, n] |- m * succ(n) = m + (m * n)
  let (st', lid_mul_succ_r) := st.add [tyN1, tyN1]
    (.eq tyN1 (.mul (.var 0) (ktmSucc (.var 1))) (.add (.var 0) (.mul (.var 0) (.var 1))))
    (let nS := KTm.var 2
     let phi := KFm.eq tyN1 (.mul (.var 0) (ktmSucc nS)) (.add (.var 0) (.mul (.var 0) nS))
     let pBase :=
       let n := KTm.var 1
       let p1 := KProof.ax (.n1MulZero (ktmSucc n))
       let p2 := mkEqSym tyN1 (.mul ktmZeroN1 n) (.ax (.n1MulZero n))
       let p3 := mkEqSym tyN1 (.add ktmZeroN1 (.mul ktmZeroN1 n)) (.ax (.n1AddZero (.mul ktmZeroN1 n)))
       mkEqChain tyN1
         [ (.mul ktmZeroN1 (ktmSucc n), p1)
         , (ktmZeroN1, p2)
         , (.mul ktmZeroN1 n, p3) ] (.add ktmZeroN1 (.mul ktmZeroN1 n))
     let pSucc :=
       let k := KTm.var 0
       let kn := KTm.mul k nS
       let p1 := KProof.ax (.n1MulSucc k (ktmSucc nS))
       let p2 := mkCong tyN1 (.add (ktmSucc (ktmShift nS)) (.var 0)) (.mul k (ktmSucc nS)) (.hyp 0)
       let p3 := KProof.ax (.n1AddSucc nS (.add k kn))
       let p4 := mkCong tyN1 (ktmSucc (.var 0)) (.add nS (.add k kn)) (.lemma lid_add_swap_left [nS, k, kn])
       let p5 := mkEqSym tyN1 (.add (ktmSucc k) (.add nS kn)) (.ax (.n1AddSucc k (.add nS kn)))
       let p6 := mkCong tyN1 (.add (ktmSucc (ktmShift k)) (.var 0)) (.add nS kn)
         (mkEqSym tyN1 (.mul (ktmSucc k) nS) (.ax (.n1MulSucc k nS)))
       mkEqChain tyN1
         [ (.mul (ktmSucc k) (ktmSucc nS), p1)
         , (.add (ktmSucc nS) (.mul k (ktmSucc nS)), p2)
         , (.add (ktmSucc nS) (.add k kn), p3)
         , (ktmSucc (.add nS (.add k kn)), p4)
         , (ktmSucc (.add k (.add nS kn)), p5)
         , (.add (ktmSucc k) (.add nS kn), p6) ] (.add (ktmSucc k) (.mul (ktmSucc k) nS))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- mul_comm : [m, n] |- m * n = n * m
  let (st', lid_mul_comm) := st.add [tyN1, tyN1]
    (.eq tyN1 (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
    (let nS := KTm.var 2
     let phi := KFm.eq tyN1 (.mul (.var 0) nS) (.mul nS (.var 0))
     let pBase :=
       let n := KTm.var 1
       mkEqTrans tyN1 (.mul ktmZeroN1 n) (.ax (.n1MulZero n))
         (mkEqSym tyN1 (.mul n ktmZeroN1) (.lemma lid_mul_zero_r [n]))
     let pSucc :=
       let k := KTm.var 0
       let p1 := KProof.ax (.n1MulSucc k nS)
       let p2 := mkCong tyN1 (.add (ktmShift nS) (.var 0)) (.mul k nS) (.hyp 0)
       let p3 := mkEqSym tyN1 (.mul nS (ktmSucc k)) (.lemma lid_mul_succ_r [nS, k])
       mkEqChain tyN1
         [ (.mul (ktmSucc k) nS, p1)
         , (.add nS (.mul k nS), p2)
         , (.add nS (.mul nS k), p3) ] (.mul nS (ktmSucc k))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_four_rearrange : [b, c, x, y] |- (b + c) + (x + y) = (b + x) + (c + y)
  let (st', lid_add_four) := st.add [tyN1, tyN1, tyN1, tyN1]
    (.eq tyN1 (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
              (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))))
    (let b := KTm.var 0; let c := KTm.var 1; let x := KTm.var 2; let y := KTm.var 3
     let p1 := KProof.lemma lid_add_assoc [b, c, .add x y]
     let p2 := mkCong tyN1 (.add (ktmShift b) (.var 0)) (.add c (.add x y)) (.lemma lid_add_swap_left [c, x, y])
     let p3 := mkEqSym tyN1 (.add (.add b x) (.add c y)) (.lemma lid_add_assoc [b, x, .add c y])
     mkEqChain tyN1
       [ (.add (.add b c) (.add x y), p1)
       , (.add b (.add c (.add x y)), p2)
       , (.add b (.add x (.add c y)), p3) ] (.add (.add b x) (.add c y)))
  st := st'

  -- mul_distrib_l : [a, b, c] |- a * (b + c) = (a * b) + (a * c)
  let (st', lid_mul_distrib_l) := st.add [tyN1, tyN1, tyN1]
    (.eq tyN1 (.mul (.var 0) (.add (.var 1) (.var 2)))
              (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
    (let bS := KTm.var 2; let cS := KTm.var 3
     let phi := KFm.eq tyN1 (.mul (.var 0) (.add bS cS)) (.add (.mul (.var 0) bS) (.mul (.var 0) cS))
     let pBase :=
       let b := KTm.var 1; let c := KTm.var 2
       let p1 := KProof.ax (.n1MulZero (.add b c))
       let p2 := mkEqSym tyN1 (.add ktmZeroN1 ktmZeroN1) (.ax (.n1AddZero ktmZeroN1))
       let p3 := mkCong2 tyN1 KTm.add ktmZeroN1 (.mul ktmZeroN1 b) ktmZeroN1 (.mul ktmZeroN1 c)
         (mkEqSym tyN1 (.mul ktmZeroN1 b) (.ax (.n1MulZero b)))
         (mkEqSym tyN1 (.mul ktmZeroN1 c) (.ax (.n1MulZero c)))
       mkEqChain tyN1
         [ (.mul ktmZeroN1 (.add b c), p1)
         , (ktmZeroN1, p2)
         , (.add ktmZeroN1 ktmZeroN1, p3) ] (.add (.mul ktmZeroN1 b) (.mul ktmZeroN1 c))
     let pSucc :=
       let k := KTm.var 0
       let p1 := KProof.ax (.n1MulSucc k (.add bS cS))
       let p2 := mkCong tyN1 (.add (.add (ktmShift bS) (ktmShift cS)) (.var 0))
         (.mul k (.add bS cS)) (.hyp 0)
       let p3 := KProof.lemma lid_add_four [bS, cS, .mul k bS, .mul k cS]
       let p4 := mkCong2 tyN1 KTm.add
         (.add bS (.mul k bS)) (.mul (ktmSucc k) bS)
         (.add cS (.mul k cS)) (.mul (ktmSucc k) cS)
         (mkEqSym tyN1 (.mul (ktmSucc k) bS) (.ax (.n1MulSucc k bS)))
         (mkEqSym tyN1 (.mul (ktmSucc k) cS) (.ax (.n1MulSucc k cS)))
       mkEqChain tyN1
         [ (.mul (ktmSucc k) (.add bS cS), p1)
         , (.add (.add bS cS) (.mul k (.add bS cS)), p2)
         , (.add (.add bS cS) (.add (.mul k bS) (.mul k cS)), p3)
         , (.add (.add bS (.mul k bS)) (.add cS (.mul k cS)), p4) ]
         (.add (.mul (ktmSucc k) bS) (.mul (ktmSucc k) cS))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- mul_distrib_r : [a, b, c] |- (a + b) * c = (a * c) + (b * c)
  let (st', lid_mul_distrib_r) := st.add [tyN1, tyN1, tyN1]
    (.eq tyN1 (.mul (.add (.var 0) (.var 1)) (.var 2))
              (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
    (let a := KTm.var 0; let b := KTm.var 1; let c := KTm.var 2
     let p1 := KProof.lemma lid_mul_comm [.add a b, c]
     let p2 := KProof.lemma lid_mul_distrib_l [c, a, b]
     let p3 := mkCong2 tyN1 KTm.add (.mul c a) (.mul a c) (.mul c b) (.mul b c)
       (.lemma lid_mul_comm [c, a]) (.lemma lid_mul_comm [c, b])
     mkEqChain tyN1
       [ (.mul (.add a b) c, p1)
       , (.mul c (.add a b), p2)
       , (.add (.mul c a) (.mul c b), p3) ] (.add (.mul a c) (.mul b c)))
  st := st'

  -- mul_assoc : [a, b, c] |- (a * b) * c = a * (b * c)
  let (st', lid_mul_assoc) := st.add [tyN1, tyN1, tyN1]
    (.eq tyN1 (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))))
    (let bS := KTm.var 2; let cS := KTm.var 3
     let phi := KFm.eq tyN1 (.mul (.mul (.var 0) bS) cS) (.mul (.var 0) (.mul bS cS))
     let pBase :=
       let b := KTm.var 1; let c := KTm.var 2
       let p1 := mkCong tyN1 (.mul (.var 0) (ktmShift c)) (.mul ktmZeroN1 b) (.ax (.n1MulZero b))
       let p2 := KProof.ax (.n1MulZero c)
       let p3 := mkEqSym tyN1 (.mul ktmZeroN1 (.mul b c)) (.ax (.n1MulZero (.mul b c)))
       mkEqChain tyN1
         [ (.mul (.mul ktmZeroN1 b) c, p1)
         , (.mul ktmZeroN1 c, p2)
         , (ktmZeroN1, p3) ] (.mul ktmZeroN1 (.mul b c))
     let pSucc :=
       let k := KTm.var 0
       let p1 := mkCong tyN1 (.mul (.var 0) (ktmShift cS)) (.mul (ktmSucc k) bS) (.ax (.n1MulSucc k bS))
       let p2 := KProof.lemma lid_mul_distrib_r [bS, .mul k bS, cS]
       let p3 := mkCong tyN1 (.add (.mul (ktmShift bS) (ktmShift cS)) (.var 0))
         (.mul (.mul k bS) cS) (.hyp 0)
       let p4 := mkEqSym tyN1 (.mul (ktmSucc k) (.mul bS cS)) (.ax (.n1MulSucc k (.mul bS cS)))
       mkEqChain tyN1
         [ (.mul (.mul (ktmSucc k) bS) cS, p1)
         , (.mul (.add bS (.mul k bS)) cS, p2)
         , (.add (.mul bS cS) (.mul (.mul k bS) cS), p3)
         , (.add (.mul bS cS) (.mul k (.mul bS cS)), p4) ] (.mul (ktmSucc k) (.mul bS cS))
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- mul_le_mono_r : [z, x, y] |- x <= y -> z * x <= z * y
  let (st', lid_mul_le_mono_r) := st.add [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 2))
          (.sub tyN1 tyN1 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
    (let xS := KTm.var 2; let yS := KTm.var 3
     let phi := KFm.imp (.sub tyN1 tyN1 xS yS) (.sub tyN1 tyN1 (.mul (.var 0) xS) (.mul (.var 0) yS))
     let pBase :=
       let x := KTm.var 1; let y := KTm.var 2
       .impI (.sub tyN1 tyN1 x y)
         (let q0 := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
          let q1 := mkRewriteSubL tyN1 tyN1 ktmZeroN1 (.mul ktmZeroN1 x) ktmZeroN1
            (mkEqSym tyN1 (.mul ktmZeroN1 x) (.ax (.n1MulZero x))) q0
          mkRewriteSubR tyN1 tyN1 (.mul ktmZeroN1 x) ktmZeroN1 (.mul ktmZeroN1 y)
            (mkEqSym tyN1 (.mul ktmZeroN1 y) (.ax (.n1MulZero y))) q1)
     let pSucc :=
       let k := KTm.var 0
       .impI (.sub tyN1 tyN1 xS yS)
         (let ihApp := KProof.impE (.hyp 1) (.hyp 0)
          let qSum := mkImpApp (.lemma lid_add_le_mono [xS, yS, .mul k xS, .mul k yS]) [.hyp 0, ihApp]
          let q1 := mkRewriteSubL tyN1 tyN1 (.add xS (.mul k xS)) (.mul (ktmSucc k) xS) (.add yS (.mul k yS))
            (mkEqSym tyN1 (.mul (ktmSucc k) xS) (.ax (.n1MulSucc k xS))) qSum
          mkRewriteSubR tyN1 tyN1 (.mul (ktmSucc k) xS) (.add yS (.mul k yS)) (.mul (ktmSucc k) yS)
            (mkEqSym tyN1 (.mul (ktmSucc k) yS) (.ax (.n1MulSucc k yS))) q1)
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- add_three_l : [y] |- 3 + y = succ(succ(succ(y)))
  let (st', lid_add_three_l) := st.add [tyN1]
    (.eq tyN1 (.add (ktmNat 3) (.var 0)) (ktmSucc (ktmSucc (ktmSucc (.var 0)))))
    (let y := KTm.var 0
     let p1 := KProof.ax (.n1AddSucc (ktmNat 2) y)
     let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat 2) y) (.ax (.n1AddSucc (ktmNat 1) y))
     let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.add (ktmNat 1) y) (.ax (.n1AddSucc ktmZeroN1 y))
     let p4 := mkCong tyN1 (ktmSucc (ktmSucc (ktmSucc (.var 0)))) (.add ktmZeroN1 y) (.ax (.n1AddZero y))
     mkEqChain tyN1
       [ (.add (ktmNat 3) y, p1)
       , (ktmSucc (.add (ktmNat 2) y), p2)
       , (ktmSucc (ktmSucc (.add (ktmNat 1) y)), p3)
       , (ktmSucc (ktmSucc (ktmSucc (.add ktmZeroN1 y))), p4) ]
       (ktmSucc (ktmSucc (ktmSucc y))))
  st := st'

  -- count_step_arith : [x, y] |- x = 3 * y -> succ(succ(succ(x))) = 3 * succ(y)
  let (st', lid_count_step_arith) := st.add [tyN1, tyN1]
    (.imp (.eq tyN1 (.var 0) (.mul (ktmNat 3) (.var 1)))
          (.eq tyN1 (ktmSucc (ktmSucc (ktmSucc (.var 0)))) (.mul (ktmNat 3) (ktmSucc (.var 1)))))
    (let x := KTm.var 0; let y := KTm.var 1; let three := ktmNat 3
     .impI (.eq tyN1 x (.mul three y))
       (let p1 := mkCong tyN1 (ktmSucc (ktmSucc (ktmSucc (.var 0)))) x (.hyp 0)
        let p2 := mkEqSym tyN1 (.add three (.mul three y)) (.lemma lid_add_three_l [.mul three y])
        let p3 := mkEqSym tyN1 (.mul three (ktmSucc y)) (.lemma lid_mul_succ_r [three, y])
        mkEqChain tyN1
          [ (ktmSucc (ktmSucc (ktmSucc x)), p1)
          , (ktmSucc (ktmSucc (ktmSucc (.mul three y))), p2)
          , (.add three (.mul three y), p3) ] (.mul three (ktmSucc y))))
  st := st'

  -- succ_ne_zero : [n] |- succ(n) = 0 -> Bot
  let (st', lid_succ_ne_zero) := st.add [tyN1]
    (kfmNot (.eq tyN1 (ktmSucc (.var 0)) ktmZeroN1))
    (let n := KTm.var 0
     let unfN1 := unfoldMu fN1
     .impI (.eq tyN1 (ktmSucc n) ktmZeroN1)
       (let pOutEq := mkCong unfN1 (.out (.var 0)) (ktmSucc n) (.hyp 0)
        let pOutSucc := KProof.ax (.d4Beta fN1 (.inr .one tyN1 n))
        let pOutZero := KProof.ax (.d4Beta fN1 (.inl .one tyN1 .unit))
        let pInrEqInl := mkEqChain unfN1
          [ (.inr .one tyN1 n, mkEqSym unfN1 (.out (ktmSucc n)) pOutSucc)
          , (.out (ktmSucc n), pOutEq)
          , (.out ktmZeroN1, pOutZero) ] (.inl .one tyN1 .unit)
        let pInlEqInr := mkEqSym unfN1 (.inr .one tyN1 n) pInrEqInl
        .impE (.ax (.d3Disj .unit n)) pInlEqInr))
  st := st'

  -- gap_arith : [a, b, l1, l2, f1, f2] |- l2 = 3 * l1 -> f1 <= f2 -> a * l1 <= b * f1 -> a * l2 <= (3 * b) * f2
  let (st', lid_gap_arith) := st.add [tyN1, tyN1, tyN1, tyN1, tyN1, tyN1]
    (.imp (.eq tyN1 (.var 3) (.mul (ktmNat 3) (.var 2)))
      (.imp (.sub tyN1 tyN1 (.var 4) (.var 5))
        (.imp (.sub tyN1 tyN1 (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 4)))
              (.sub tyN1 tyN1 (.mul (.var 0) (.var 3)) (.mul (.mul (ktmNat 3) (.var 1)) (.var 5))))))
    (let a := KTm.var 0; let b := KTm.var 1; let l1 := KTm.var 2
     let l2 := KTm.var 3; let f1 := KTm.var 4; let f2 := KTm.var 5
     let three := ktmNat 3
     mkImpChain
       [ .eq tyN1 l2 (.mul three l1)
       , .sub tyN1 tyN1 f1 f2
       , .sub tyN1 tyN1 (.mul a l1) (.mul b f1) ]
       (let pEq1 := mkCong tyN1 (.mul (ktmShift a) (.var 0)) l2 (.hyp 2)
        let pEq2 := mkEqSym tyN1 (.mul (.mul a three) l1) (.lemma lid_mul_assoc [a, three, l1])
        let pEq3 := mkCong tyN1 (.mul (.var 0) (ktmShift l1)) (.mul a three) (.lemma lid_mul_comm [a, three])
        let pEq4 := KProof.lemma lid_mul_assoc [three, a, l1]
        let pAL2 := mkEqChain tyN1
          [ (.mul a l2, pEq1)
          , (.mul a (.mul three l1), pEq2)
          , (.mul (.mul a three) l1, pEq3)
          , (.mul (.mul three a) l1, pEq4) ] (.mul three (.mul a l1))
        let pLe1 := KProof.impE (.lemma lid_mul_le_mono_r [three, .mul a l1, .mul b f1]) (.hyp 0)
        let pLe1R := mkRewriteSubR tyN1 tyN1 (.mul three (.mul a l1)) (.mul three (.mul b f1)) (.mul (.mul three b) f1)
          (mkEqSym tyN1 (.mul (.mul three b) f1) (.lemma lid_mul_assoc [three, b, f1])) pLe1
        let pLe2 := KProof.impE (.lemma lid_mul_le_mono_r [.mul three b, f1, f2]) (.hyp 1)
        let pChain := mkSubTrans (.mul three (.mul a l1)) (.mul (.mul three b) f1) (.mul (.mul three b) f2) pLe1R pLe2
        mkRewriteSubL tyN1 tyN1 (.mul three (.mul a l1)) (.mul a l2) (.mul (.mul three b) f2)
          (mkEqSym tyN1 (.mul a l2) pAL2) pChain))
  st := st'

  -- --------------------------------------------------------------------------
  -- Part B: Structural Norm Lemmas in muIPV
  -- --------------------------------------------------------------------------

  -- norm_zero_n1 : [] |- |0| = 3
  let (st', lid_norm_zero_n1) := st.add []
    (.eq tyN1 (.norm ktmZeroN1) (ktmNat 3))
    (let p1 := KProof.ax (.n2In fN1 (.inl .one tyN1 .unit))
     let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inl .one tyN1 .unit)) (.ax (.n2Inl tyN1 .unit))
     let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm .unit) (.ax .n2Unit)
     mkEqChain tyN1
       [ (.norm ktmZeroN1, p1)
       , (ktmSucc (.norm (.inl .one tyN1 .unit)), p2)
       , (ktmSucc (ktmSucc (.norm .unit)), p3) ] (ktmNat 3))
  st := st'

  -- norm_succ_n1 : [n] |- |succ(n)| = 2 + |n|
  let (st', lid_norm_succ_n1) := st.add [tyN1]
    (.eq tyN1 (.norm (ktmSucc (.var 0))) (.add (ktmNat 2) (.norm (.var 0))))
    (let n := KTm.var 0
     let p1 := KProof.ax (.n2In fN1 (.inr .one tyN1 n))
     let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr .one tyN1 n)) (.ax (.n2Inr .one n))
     let pAdd1 := KProof.ax (.n1AddSucc (ktmNat 1) (.norm n))
     let pAdd2 := mkCong tyN1 (ktmSucc (.var 0)) (.add (ktmNat 1) (.norm n)) (.ax (.n1AddSucc ktmZeroN1 (.norm n)))
     let pAdd3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.add ktmZeroN1 (.norm n)) (.ax (.n1AddZero (.norm n)))
     let p2Add := mkEqChain tyN1
       [ (.add (ktmNat 2) (.norm n), pAdd1)
       , (ktmSucc (.add (ktmNat 1) (.norm n)), pAdd2)
       , (ktmSucc (ktmSucc (.add ktmZeroN1 (.norm n))), pAdd3) ] (ktmSucc (ktmSucc (.norm n)))
     mkEqChain tyN1
       [ (.norm (ktmSucc n), p1)
       , (ktmSucc (.norm (.inr .one tyN1 n)), p2)
       , (ktmSucc (ktmSucc (.norm n)), mkEqSym tyN1 (.add (ktmNat 2) (.norm n)) p2Add) ]
       (.add (ktmNat 2) (.norm n)))
  st := st'

  -- n1_three_le_norm : [n] |- 3 <= |n|
  let (st', lid_n1_three_le_norm) := st.add [tyN1]
    (.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0)))
    (let phi := KFm.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0))
     let pBase := mkRewriteSubR tyN1 tyN1 (ktmNat 3) (ktmNat 3) (.norm ktmZeroN1)
       (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma lid_norm_zero_n1 []))
       ((mkSubReflOfTy tyN1 (ktmNat 3)).getD .topI)
     let pSucc :=
       let k := KTm.var 0
       let p1 := mkSubTrans (ktmNat 3) (.norm k) (.add (ktmNat 2) (.norm k))
         (.hyp 0) (.lemma lid_le_add_l [ktmNat 2, .norm k])
       mkRewriteSubR tyN1 tyN1 (ktmNat 3) (.add (ktmNat 2) (.norm k)) (.norm (ktmSucc k))
         (mkEqSym tyN1 (.norm (ktmSucc k)) (.lemma lid_norm_succ_n1 [k])) p1
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- n1_le_norm : [n] |- n <= |n|
  let (st', lid_n1_le_norm) := st.add [tyN1]
    (.sub tyN1 tyN1 (.var 0) (.norm (.var 0)))
    (let phi := KFm.sub tyN1 tyN1 (.var 0) (.norm (.var 0))
     let pBase := KProof.lemma lid_le_zero [.norm ktmZeroN1]
     let pSucc :=
       let k := KTm.var 0
       let p1 := KProof.impE (.lemma lid_succ_le_mono [k, .norm k]) (.hyp 0)
       let p2 := mkSubTrans (ktmSucc k) (ktmSucc (.norm k)) (ktmSucc (ktmSucc (.norm k)))
         p1 (mkN1LeSuccInline (ktmSucc (.norm k)))
       let pNorm1 := KProof.ax (.n2In fN1 (.inr .one tyN1 k))
       let pNorm2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inr .one tyN1 k)) (.ax (.n2Inr .one k))
       let pNormEq := mkEqTrans tyN1 (.norm (ktmSucc k)) pNorm1 pNorm2
       mkRewriteSubR tyN1 tyN1 (ktmSucc k) (ktmSucc (ktmSucc (.norm k))) (.norm (ktmSucc k))
         (mkEqSym tyN1 (.norm (ktmSucc k)) pNormEq) p2
     (mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
  st := st'

  -- norm_two : [b : tyTwo] |- |b| = 2
  let (st', lid_norm_two) := st.add [tyTwo]
    (.eq tyN1 (.norm (.var 0)) (ktmNat 2))
    (let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
     let pFF := mkEqTrans tyN1 (.norm ktmFF) (.ax (.n2Inl .one .unit))
       (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit))
     let pTT := mkEqTrans tyN1 (.norm ktmTT) (.ax (.n2Inr .one .unit))
       (mkCong tyN1 (ktmSucc (.var 0)) (.norm .unit) (.ax .n2Unit))
     mkTwoCases (.var 0) motive pFF pTT)
  st := st'

  -- Helper to prove |nil[alpha]| = 3
  let mkNormNilPrf (alpha : Ty) : KProof :=
    let prodTy := Ty.prod alpha (tyList alpha)
    let p1 := KProof.ax (.n2In (fList alpha) (.inl .one prodTy .unit))
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm (.inl .one prodTy .unit)) (.ax (.n2Inl prodTy .unit))
    let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm .unit) (.ax .n2Unit)
    mkEqChain tyN1
      [ (.norm (ktmNil alpha), p1)
      , (ktmSucc (.norm (.inl .one prodTy .unit)), p2)
      , (ktmSucc (ktmSucc (.norm .unit)), p3) ] (ktmNat 3)

  -- norm_nil_w2 : [] |- |nil[Two]| = 3
  let (st', lid_norm_nil_w2) := st.add []
    (.eq tyN1 (.norm (ktmNil tyTwo)) (ktmNat 3))
    (mkNormNilPrf tyTwo)
  st := st'

  -- norm_nil_cnf3 : [] |- |nil[IClause3]| = 3
  let (st', lid_norm_nil_cnf3) := st.add []
    (.eq tyN1 (.norm (ktmNil tyIClause3)) (ktmNat 3))
    (mkNormNilPrf tyIClause3)
  st := st'

  -- Helper to prove |cons[alpha](h, r)| = 3 + (|h| + |r|)
  let mkNormConsPrf (alpha : Ty) (h r : KTm) : KProof :=
    let prodTy := Ty.prod alpha (tyList alpha)
    let pairHR := KTm.pair h r
    let inrP := KTm.inr .one prodTy pairHR
    let sumN := KTm.add (.norm h) (.norm r)
    let p1 := KProof.ax (.n2In (fList alpha) inrP)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.norm inrP) (.ax (.n2Inr .one pairHR))
    let p3 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (.norm pairHR) (.ax (.n2Pair h r))
    let p4 := mkEqSym tyN1 (.add (ktmNat 3) sumN) (.lemma lid_add_three_l [sumN])
    mkEqChain tyN1
      [ (.norm (ktmCons alpha h r), p1)
      , (ktmSucc (.norm inrP), p2)
      , (ktmSucc (ktmSucc (.norm pairHR)), p3)
      , (ktmSucc (ktmSucc (ktmSucc sumN)), p4) ] (.add (ktmNat 3) sumN)

  -- norm_cons_w2 : [b, r] |- |cons(b, r)| = 5 + |r|
  let (st', lid_norm_cons_w2) := st.add [tyTwo, tyW2]
    (.eq tyN1 (.norm (ktmCons tyTwo (.var 0) (.var 1))) (.add (ktmNat 5) (.norm (.var 1))))
    (let b := KTm.var 0; let r := KTm.var 1
     let p1 := mkNormConsPrf tyTwo b r
     let p2 := mkCong tyN1 (.add (ktmNat 3) (.add (.var 0) (.norm (ktmShift r))))
       (.norm b) (.lemma lid_norm_two [b])
     let p3 := mkEqSym tyN1 (.add (.add (ktmNat 3) (ktmNat 2)) (.norm r))
       (.lemma lid_add_assoc [ktmNat 3, ktmNat 2, .norm r])
     let p4 := mkCong tyN1 (.add (.var 0) (.norm (ktmShift r))) (.add (ktmNat 3) (ktmNat 2)) (mkGroundAdd 3 2)
     mkEqChain tyN1
       [ (.norm (ktmCons tyTwo b r), p1)
       , (.add (ktmNat 3) (.add (.norm b) (.norm r)), p2)
       , (.add (ktmNat 3) (.add (ktmNat 2) (.norm r)), p3)
       , (.add (.add (ktmNat 3) (ktmNat 2)) (.norm r), p4) ] (.add (ktmNat 5) (.norm r)))
  st := st'

  -- norm_cons_w2_3 : [b1, b2, b3, r] |- |cons(b1, cons(b2, cons(b3, r)))| = 15 + |r|
  let (st', lid_norm_cons_w2_3) := st.add [tyTwo, tyTwo, tyTwo, tyW2]
    (.eq tyN1 (.norm (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 1) (ktmCons tyTwo (.var 2) (.var 3)))))
              (.add (ktmNat 15) (.norm (.var 3))))
    (let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2; let r := KTm.var 3
     let l1 := ktmCons tyTwo b3 r
     let l2 := ktmCons tyTwo b2 l1
     let l3 := ktmCons tyTwo b1 l2
     let p1 := KProof.lemma lid_norm_cons_w2 [b1, l2]
     let p2 := mkCong tyN1 (.add (ktmNat 5) (.var 0)) (.norm l2) (.lemma lid_norm_cons_w2 [b2, l1])
     let p3 := mkCong tyN1 (.add (ktmNat 5) (.add (ktmNat 5) (.var 0))) (.norm l1) (.lemma lid_norm_cons_w2 [b3, r])
     let p4 := mkCong tyN1 (.add (ktmNat 5) (.var 0)) (.add (ktmNat 5) (.add (ktmNat 5) (.norm r)))
       (mkEqSym tyN1 (.add (.add (ktmNat 5) (ktmNat 5)) (.norm r))
         (.lemma lid_add_assoc [ktmNat 5, ktmNat 5, .norm r]))
     let p5 := mkCong tyN1 (.add (ktmNat 5) (.add (.var 0) (.norm (ktmShift r))))
       (.add (ktmNat 5) (ktmNat 5)) (mkGroundAdd 5 5)
     let p6 := mkEqSym tyN1 (.add (.add (ktmNat 5) (ktmNat 10)) (.norm r))
       (.lemma lid_add_assoc [ktmNat 5, ktmNat 10, .norm r])
     let p7 := mkCong tyN1 (.add (.var 0) (.norm (ktmShift r))) (.add (ktmNat 5) (ktmNat 10)) (mkGroundAdd 5 10)
     mkEqChain tyN1
       [ (.norm l3, p1)
       , (.add (ktmNat 5) (.norm l2), p2)
       , (.add (ktmNat 5) (.add (ktmNat 5) (.norm l1)), p3)
       , (.add (ktmNat 5) (.add (ktmNat 5) (.add (ktmNat 5) (.norm r))), p4)
       , (.add (ktmNat 5) (.add (.add (ktmNat 5) (ktmNat 5)) (.norm r)), p5)
       , (.add (ktmNat 5) (.add (ktmNat 10) (.norm r)), p6)
       , (.add (.add (ktmNat 5) (ktmNat 10)) (.norm r), p7) ] (.add (ktmNat 15) (.norm r)))
  st := st'

  -- norm_tail_le_w2 : [b, r] |- |r| <= |cons(b, r)|
  let (st', lid_norm_tail_le_w2) := st.add [tyTwo, tyW2]
    (.sub tyN1 tyN1 (.norm (.var 1)) (.norm (ktmCons tyTwo (.var 0) (.var 1))))
    (let b := KTm.var 0; let r := KTm.var 1
     mkRewriteSubR tyN1 tyN1 (.norm r) (.add (ktmNat 5) (.norm r)) (.norm (ktmCons tyTwo b r))
       (mkEqSym tyN1 (.norm (ktmCons tyTwo b r)) (.lemma lid_norm_cons_w2 [b, r]))
       (.lemma lid_le_add_l [ktmNat 5, .norm r]))
  st := st'

  -- norm_cons_cnf3 : [ic, rest] |- |cons(ic, rest)| = 3 + (|ic| + |rest|)
  let (st', lid_norm_cons_cnf3) := st.add [tyIClause3, tyCNF3]
    (.eq tyN1 (.norm (ktmCons tyIClause3 (.var 0) (.var 1)))
              (.add (ktmNat 3) (.add (.norm (.var 0)) (.norm (.var 1)))))
    (mkNormConsPrf tyIClause3 (.var 0) (.var 1))
  st := st'

  -- norm_tail_le_cnf3 : [ic, rest] |- |rest| <= |cons(ic, rest)|
  let (st', lid_norm_tail_le_cnf3) := st.add [tyIClause3, tyCNF3]
    (.sub tyN1 tyN1 (.norm (.var 1)) (.norm (ktmCons tyIClause3 (.var 0) (.var 1))))
    (let ic := KTm.var 0; let rest := KTm.var 1
     let sumIR := KTm.add (.norm ic) (.norm rest)
     let p1 := KProof.lemma lid_le_add_l [.norm ic, .norm rest]
     let p2 := KProof.lemma lid_le_add_l [ktmNat 3, sumIR]
     let p3 := mkSubTrans (.norm rest) sumIR (.add (ktmNat 3) sumIR) p1 p2
     mkRewriteSubR tyN1 tyN1 (.norm rest) (.add (ktmNat 3) sumIR) (.norm (ktmCons tyIClause3 ic rest))
       (mkEqSym tyN1 (.norm (ktmCons tyIClause3 ic rest)) (.lemma lid_norm_cons_cnf3 [ic, rest])) p3)
  st := st'

  -- Helper to prove k1 + k2 + 1 <= |p| given p : s1 x s2, k1 <= |fst p|, k2 <= |snd p|
  let mkProdNormLowerPrf (_s1 _s2 : Ty) (p : KTm) (k1 k2 : Nat) (pk1 pk2 : KProof) : KProof :=
    let fp := KTm.fst p
    let sp := KTm.snd p
    let pNormEta := mkCong tyN1 (.norm (.var 0)) p (.ax (.d2Eta p))
    let pNormPair := KProof.ax (.n2Pair fp sp)
    let pNormEq := mkEqTrans tyN1 (.norm p) pNormEta pNormPair
    let pAddLe := mkImpApp (.lemma lid_add_le_mono [ktmNat k1, .norm fp, ktmNat k2, .norm sp]) [pk1, pk2]
    let pAddEq := mkGroundAdd k1 k2
    let pSumLe := mkRewriteSubL tyN1 tyN1 (.add (ktmNat k1) (ktmNat k2)) (ktmNat (k1 + k2))
      (.add (.norm fp) (.norm sp)) pAddEq pAddLe
    let pSuccLe := KProof.impE (.lemma lid_succ_le_mono [ktmNat (k1 + k2), .add (.norm fp) (.norm sp)]) pSumLe
    mkRewriteSubR tyN1 tyN1 (ktmNat (k1 + k2 + 1)) (ktmSucc (.add (.norm fp) (.norm sp))) (.norm p)
      (mkEqSym tyN1 (.norm p) pNormEq) pSuccLe

  -- norm_lit_ge : [lit : tyLit] |- 6 <= |lit|
  let (st', lid_norm_lit_ge) := st.add [tyLit]
    (.sub tyN1 tyN1 (ktmNat 6) (.norm (.var 0)))
    (let lit := KTm.var 0
     let p1 := KProof.lemma lid_n1_three_le_norm [.fst lit]
     let p2 := mkRewriteSubR tyN1 tyN1 (ktmNat 2) (ktmNat 2) (.norm (.snd lit))
       (mkEqSym tyN1 (.norm (.snd lit)) (.lemma lid_norm_two [.snd lit]))
       ((mkSubReflOfTy tyN1 (ktmNat 2)).getD .topI)
     mkProdNormLowerPrf tyN1 tyTwo lit 3 2 p1 p2)
  st := st'

  -- norm_iclause3_ge : [ic : tyIClause3] |- 24 <= |ic|
  let (st', lid_norm_iclause3_ge) := st.add [tyIClause3]
    (.sub tyN1 tyN1 (ktmNat 24) (.norm (.var 0)))
    (let ic := KTm.var 0
     let c := KTm.snd ic
     let c23 := KTm.snd c
     let p23 := mkProdNormLowerPrf tyLit tyLit c23 6 6
       (.lemma lid_norm_lit_ge [.fst c23]) (.lemma lid_norm_lit_ge [.snd c23])
     let pC := mkProdNormLowerPrf tyLit (.prod tyLit tyLit) c 6 13
       (.lemma lid_norm_lit_ge [.fst c]) p23
     mkProdNormLowerPrf tyN1 tyClause3 ic 3 20
       (.lemma lid_n1_three_le_norm [.fst ic]) pC)
  st := st'

  -- norm_cnf3_cons_ge_15 : [ic, rest, r] |- |r| <= |rest| -> 15 + |r| <= |cons(ic, rest)|
  let (st', lid_norm_cnf3_ge_15) := st.add [tyIClause3, tyCNF3, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.norm (.var 1)))
          (.sub tyN1 tyN1 (.add (ktmNat 15) (.norm (.var 2)))
                          (.norm (ktmCons tyIClause3 (.var 0) (.var 1)))))
    (let ic := KTm.var 0; let rest := KTm.var 1; let r := KTm.var 2
     .impI (.sub tyN1 tyN1 (.norm r) (.norm rest))
       (let p15_27 := mkImpApp (.lemma lid_add_le_mono [ktmNat 15, ktmNat 27, .norm r, .norm rest])
          [mkGroundLe 15 27, .hyp 0]
        let pIcRest := mkImpApp (.lemma lid_add_le_mono [ktmNat 24, .norm ic, .norm rest, .norm rest])
          [.lemma lid_norm_iclause3_ge [ic], (mkSubReflOfTy tyN1 (.norm rest)).getD .topI]
        let p3IcRest := KProof.impE
          (.lemma lid_add_le_mono_l [ktmNat 3, .add (ktmNat 24) (.norm rest), .add (.norm ic) (.norm rest)]) pIcRest
        let p27Eq := mkEqTrans tyN1 (.add (ktmNat 3) (.add (ktmNat 24) (.norm rest)))
          (mkEqSym tyN1 (.add (.add (ktmNat 3) (ktmNat 24)) (.norm rest))
            (.lemma lid_add_assoc [ktmNat 3, ktmNat 24, .norm rest]))
          (mkCong tyN1 (.add (.var 0) (.norm (ktmShift rest))) (.add (ktmNat 3) (ktmNat 24)) (mkGroundAdd 3 24))
        let p27_3Ic := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 3) (.add (ktmNat 24) (.norm rest)))
          (.add (ktmNat 27) (.norm rest)) (.add (ktmNat 3) (.add (.norm ic) (.norm rest))) p27Eq p3IcRest
        let p27_Cons := mkRewriteSubR tyN1 tyN1 (.add (ktmNat 27) (.norm rest))
          (.add (ktmNat 3) (.add (.norm ic) (.norm rest))) (.norm (ktmCons tyIClause3 ic rest))
          (mkEqSym tyN1 (.norm (ktmCons tyIClause3 ic rest)) (.lemma lid_norm_cons_cnf3 [ic, rest])) p27_3Ic
        mkSubTrans (.add (ktmNat 15) (.norm r)) (.add (ktmNat 27) (.norm rest))
          (.norm (ktmCons tyIClause3 ic rest)) p15_27 p27_Cons))
  st := st'

  -- norm_cnf3_cons_ge_5 : [ic, rest, r] |- |r| <= |rest| -> 5 + |r| <= |cons(ic, rest)|
  let (st', lid_norm_cnf3_ge_5) := st.add [tyIClause3, tyCNF3, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.norm (.var 1)))
          (.sub tyN1 tyN1 (.add (ktmNat 5) (.norm (.var 2)))
                          (.norm (ktmCons tyIClause3 (.var 0) (.var 1)))))
    (let ic := KTm.var 0; let rest := KTm.var 1; let r := KTm.var 2
     .impI (.sub tyN1 tyN1 (.norm r) (.norm rest))
       (let p5_15 := mkImpApp (.lemma lid_add_le_mono [ktmNat 5, ktmNat 15, .norm r, .norm r])
          [mkGroundLe 5 15, (mkSubReflOfTy tyN1 (.norm r)).getD .topI]
        let p15_Cons := KProof.impE (.lemma lid_norm_cnf3_ge_15 [ic, rest, r]) (.hyp 0)
        mkSubTrans (.add (ktmNat 5) (.norm r)) (.add (ktmNat 15) (.norm r))
          (.norm (ktmCons tyIClause3 ic rest)) p5_15 p15_Cons))
  st := st'

  -- norm_w2_step_le : [b, r, n] |- |n| <= |r| -> 2 + |n| <= |cons(b, r)|
  let (st', lid_norm_w2_step_le) := st.add [tyTwo, tyW2, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.norm (.var 1)))
          (.sub tyN1 tyN1 (.add (ktmNat 2) (.norm (.var 2))) (.norm (ktmCons tyTwo (.var 0) (.var 1)))))
    (let b := KTm.var 0; let r := KTm.var 1; let n := KTm.var 2
     .impI (.sub tyN1 tyN1 (.norm n) (.norm r))
       (let p1 := mkImpApp (.lemma lid_add_le_mono [ktmNat 2, ktmNat 5, .norm n, .norm r])
          [mkGroundLe 2 5, .hyp 0]
        mkRewriteSubR tyN1 tyN1 (.add (ktmNat 2) (.norm n)) (.add (ktmNat 5) (.norm r))
          (.norm (ktmCons tyTwo b r))
          (mkEqSym tyN1 (.norm (ktmCons tyTwo b r)) (.lemma lid_norm_cons_w2 [b, r])) p1))
  st := st'

  -- norm_count_ff_rhs_le : [b, acc] |- |_count_ff_rhs b acc| <= 2 + |acc|
  let (st', lid_norm_count_ff_rhs_le) := st.add [tyTwo, tyN1]
    (.sub tyN1 tyN1 (.norm (_count_ff_rhs (.var 0) (.var 1))) (.add (ktmNat 2) (.norm (.var 1))))
    (let acc := KTm.var 1
     let accS := KTm.var 2
     let motive := KFm.sub tyN1 tyN1 (.norm (_count_ff_rhs (.var 0) accS)) (.add (ktmNat 2) (.norm accS))
     let pFF :=
       let pBeta := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift acc)) (ktmShift acc))
       let pNorm1 := mkCong tyN1 (.norm (.var 0)) (_count_ff_rhs ktmFF acc) pBeta
       let pNorm2 := KProof.lemma lid_norm_succ_n1 [acc]
       let pEq := mkEqTrans tyN1 (.norm (_count_ff_rhs ktmFF acc)) pNorm1 pNorm2
       mkRewriteSubL tyN1 tyN1 (.add (ktmNat 2) (.norm acc)) (.norm (_count_ff_rhs ktmFF acc))
         (.add (ktmNat 2) (.norm acc))
         (mkEqSym tyN1 (.norm (_count_ff_rhs ktmFF acc)) pEq)
         ((mkSubReflOfTy tyN1 (.add (ktmNat 2) (.norm acc))).getD .topI)
     let pTT :=
       let pBeta := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift acc)) (ktmShift acc))
       let pNorm1 := mkCong tyN1 (.norm (.var 0)) (_count_ff_rhs ktmTT acc) pBeta
       let pLe := KProof.lemma lid_le_add_l [ktmNat 2, .norm acc]
       mkRewriteSubL tyN1 tyN1 (.norm acc) (.norm (_count_ff_rhs ktmTT acc))
         (.add (ktmNat 2) (.norm acc))
         (mkEqSym tyN1 (.norm (_count_ff_rhs ktmTT acc)) pNorm1) pLe
     mkTwoCases (.var 0) motive pFF pTT)
  st := st'

  -- --------------------------------------------------------------------------
  -- Part C: Unfolding Equations for w2_len and count_ff
  -- --------------------------------------------------------------------------

  -- _w2_len_at_nil : [cap] |- _w2_len_at cap nil = 0
  let (st', lid_w2_len_at_nil) := st.add [tyN1]
    (.eq tyN1 (_w2_len_at (.var 0) (ktmNil tyTwo)) ktmZeroN1)
    (let cap := KTm.var 0
     let pBound := mkRewriteSubL tyN1 tyN1 (ktmNat 3) (.norm ktmZeroN1) (.norm cap)
       (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma lid_norm_zero_n1 []))
       (.lemma lid_n1_three_le_norm [cap])
     mkListIterNilPrf tyTwo tyN1 ktmZeroN1 (ktmSucc (.snd (.var 0))) cap pBound)
  st := st'

  -- _w2_len_at_raw : [cap, b, r] |- |succ(_w2_len_at cap r)| <= |cap| -> _w2_len_at cap (cons b r) = succ(_w2_len_at cap r)
  let (st', lid_w2_len_at_raw) := st.add [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmSucc (_w2_len_at (.var 0) (.var 2)))) (.norm (.var 0)))
          (.eq tyN1 (_w2_len_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                    (ktmSucc (_w2_len_at (.var 0) (.var 2)))))
    (let cap := KTm.var 0; let b := KTm.var 1; let r := KTm.var 2
     .impI (.sub tyN1 tyN1 (.norm (ktmSucc (_w2_len_at cap r))) (.norm cap))
       (mkListIterConsRawPrf tyTwo tyN1 ktmZeroN1 (ktmSucc (.snd (.var 0))) cap b r
         (fun _ _hTm rTm => ktmSucc rTm) (.hyp 0)))
  st := st'

  -- _w2_len_at_norm_le : [cap, xs] |- |xs| <= cap -> |_w2_len_at cap xs| <= |xs|
  let (st', lid_w2_len_at_norm_le) := st.add [tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
          (.sub tyN1 tyN1 (.norm (_w2_len_at (.var 0) (.var 1))) (.norm (.var 1))))
    (let capS := KTm.var 1
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
                        (.sub tyN1 tyN1 (.norm (_w2_len_at capS (.var 0))) (.norm (.var 0)))
     let pNil :=
       let cap := KTm.var 0
       let nilW := ktmNil tyTwo
       .impI (.sub tyN1 tyN1 (.norm nilW) cap)
         (let pEq1 := mkCong tyN1 (.norm (.var 0)) (_w2_len_at cap nilW) (.lemma lid_w2_len_at_nil [cap])
          let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma lid_norm_zero_n1 [])
            (mkEqSym tyN1 (.norm nilW) (.lemma lid_norm_nil_w2 []))
          let pEq := mkEqTrans tyN1 (.norm (_w2_len_at cap nilW)) pEq1 pEq2
          mkRewriteSubL tyN1 tyN1 (.norm nilW) (.norm (_w2_len_at cap nilW)) (.norm nilW)
            (mkEqSym tyN1 (.norm (_w2_len_at cap nilW)) pEq)
            ((mkSubReflOfTy tyN1 (.norm nilW)).getD .topI))
     let pCons :=
       let r := KTm.var 0; let b := KTm.var 1; let cap := KTm.var 2
       let consBR := ktmCons tyTwo b r
       let recTm := _w2_len_at cap r
       .impI (.sub tyN1 tyN1 (.norm consBR) cap)
         (let pRLeCap := mkSubTrans (.norm r) (.norm consBR) cap (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 0)
          let pIH := KProof.impE (.hyp 1) pRLeCap
          let p2LeCons := KProof.impE (.lemma lid_norm_w2_step_le [b, r, recTm]) pIH
          let pSuccLeCons := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 2) (.norm recTm)) (.norm (ktmSucc recTm))
            (.norm consBR) (mkEqSym tyN1 (.norm (ktmSucc recTm)) (.lemma lid_norm_succ_n1 [recTm])) p2LeCons
          let pSuccLeNormCap := mkSubChain (.norm (ktmSucc recTm))
            [ (.norm consBR, pSuccLeCons)
            , (cap, .hyp 0)
            , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
          let pUnf := KProof.impE (.lemma lid_w2_len_at_raw [cap, b, r]) pSuccLeNormCap
          let pNormUnf := mkCong tyN1 (.norm (.var 0)) (_w2_len_at cap consBR) pUnf
          mkRewriteSubL tyN1 tyN1 (.norm (ktmSucc recTm)) (.norm (_w2_len_at cap consBR)) (.norm consBR)
            (mkEqSym tyN1 (.norm (_w2_len_at cap consBR)) pNormUnf) pSuccLeCons)
     (mkListInd tyTwo (.var 1) phi pNil pCons).getD .topI)
  st := st'

  -- _w2_len_at_cons : [cap, b, r] |- |cons b r| <= cap -> _w2_len_at cap (cons b r) = succ(_w2_len_at cap r)
  let (st', lid_w2_len_at_cons) := st.add [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (_w2_len_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                    (ktmSucc (_w2_len_at (.var 0) (.var 2)))))
    (let cap := KTm.var 0; let b := KTm.var 1; let r := KTm.var 2
     let consBR := ktmCons tyTwo b r
     let recTm := _w2_len_at cap r
     .impI (.sub tyN1 tyN1 (.norm consBR) cap)
       (let pRLeCap := mkSubTrans (.norm r) (.norm consBR) cap (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 0)
        let pNormLe := KProof.impE (.lemma lid_w2_len_at_norm_le [cap, r]) pRLeCap
        let p2LeCons := KProof.impE (.lemma lid_norm_w2_step_le [b, r, recTm]) pNormLe
        let pSuccLeCons := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 2) (.norm recTm)) (.norm (ktmSucc recTm))
          (.norm consBR) (mkEqSym tyN1 (.norm (ktmSucc recTm)) (.lemma lid_norm_succ_n1 [recTm])) p2LeCons
        let pSuccLeNormCap := mkSubChain (.norm (ktmSucc recTm))
          [ (.norm consBR, pSuccLeCons)
          , (cap, .hyp 0)
          , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
        .impE (.lemma lid_w2_len_at_raw [cap, b, r]) pSuccLeNormCap))
  st := st'

  -- _w2_len_at_cap_inv : [cap1, cap2, xs] |- |xs| <= cap1 -> |xs| <= cap2 -> _w2_len_at cap1 xs = _w2_len_at cap2 xs
  let (st', lid_w2_len_at_cap_inv) := st.add [tyN1, tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
      (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
            (.eq tyN1 (_w2_len_at (.var 0) (.var 2)) (_w2_len_at (.var 1) (.var 2)))))
    (let c1S := KTm.var 1; let c2S := KTm.var 2
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) c1S)
       (.imp (.sub tyN1 tyN1 (.norm (.var 0)) c2S)
             (.eq tyN1 (_w2_len_at c1S (.var 0)) (_w2_len_at c2S (.var 0))))
     let pNil :=
       let c1 := KTm.var 0; let c2 := KTm.var 1; let nilW := ktmNil tyTwo
       mkImpChain [.sub tyN1 tyN1 (.norm nilW) c1, .sub tyN1 tyN1 (.norm nilW) c2]
         (mkEqTrans tyN1 (_w2_len_at c1 nilW) (.lemma lid_w2_len_at_nil [c1])
           (mkEqSym tyN1 (_w2_len_at c2 nilW) (.lemma lid_w2_len_at_nil [c2])))
     let pCons :=
       let r := KTm.var 0; let b := KTm.var 1; let c1 := KTm.var 2; let c2 := KTm.var 3
       let consBR := ktmCons tyTwo b r
       mkImpChain [.sub tyN1 tyN1 (.norm consBR) c1, .sub tyN1 tyN1 (.norm consBR) c2]
         (let pR1 := mkSubTrans (.norm r) (.norm consBR) c1 (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 1)
          let pR2 := mkSubTrans (.norm r) (.norm consBR) c2 (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 0)
          let pIH := mkImpApp (.hyp 2) [pR1, pR2]
          let pU1 := KProof.impE (.lemma lid_w2_len_at_cons [c1, b, r]) (.hyp 1)
          let pU2 := KProof.impE (.lemma lid_w2_len_at_cons [c2, b, r]) (.hyp 0)
          mkEqChain tyN1
            [ (_w2_len_at c1 consBR, pU1)
            , (ktmSucc (_w2_len_at c1 r), mkCong tyN1 (ktmSucc (.var 0)) (_w2_len_at c1 r) pIH)
            , (ktmSucc (_w2_len_at c2 r), mkEqSym tyN1 (_w2_len_at c2 consBR) pU2) ]
            (_w2_len_at c2 consBR))
     (mkListInd tyTwo (.var 2) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: w2_len_nil
  let (st', idx_w2_len_nil) := st.add []
    (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)
    (.lemma lid_w2_len_at_nil [.norm (ktmNil tyTwo)])
  st := st'

  -- EXPORTED: w2_len_cons
  let (st', idx_w2_len_cons) := st.add [tyTwo, tyW2]
    (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))
    (let b := KTm.var 0; let r := KTm.var 1
     let consBR := ktmCons tyTwo b r
     let pUnf := KProof.impE (.lemma lid_w2_len_at_cons [.norm consBR, b, r])
       ((mkSubReflOfTy tyN1 (.norm consBR)).getD .topI)
     let pInv := mkImpApp (.lemma lid_w2_len_at_cap_inv [.norm consBR, .norm r, r])
       [.lemma lid_norm_tail_le_w2 [b, r], (mkSubReflOfTy tyN1 (.norm r)).getD .topI]
     mkEqTrans tyN1 (w2_len consBR) pUnf
       (mkCong tyN1 (ktmSucc (.var 0)) (_w2_len_at (.norm consBR) r) pInv))
  st := st'

  -- _count_ff_at_nil : [cap] |- _count_ff_at cap nil = 0
  let (st', lid_count_ff_at_nil) := st.add [tyN1]
    (.eq tyN1 (_count_ff_at (.var 0) (ktmNil tyTwo)) ktmZeroN1)
    (let cap := KTm.var 0
     let pBound := mkRewriteSubL tyN1 tyN1 (ktmNat 3) (.norm ktmZeroN1) (.norm cap)
       (mkEqSym tyN1 (.norm ktmZeroN1) (.lemma lid_norm_zero_n1 []))
       (.lemma lid_n1_three_le_norm [cap])
     mkListIterNilPrf tyTwo tyN1 ktmZeroN1 (_count_ff_rhs (.fst (.var 0)) (.snd (.var 0))) cap pBound)
  st := st'

  -- _count_ff_at_raw : [cap, b, r] |- |_count_ff_rhs b (_count_ff_at cap r)| <= |cap| -> ...
  let (st', lid_count_ff_at_raw) := st.add [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (_count_ff_rhs (.var 1) (_count_ff_at (.var 0) (.var 2)))) (.norm (.var 0)))
          (.eq tyN1 (_count_ff_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                    (_count_ff_rhs (.var 1) (_count_ff_at (.var 0) (.var 2)))))
    (let cap := KTm.var 0; let b := KTm.var 1; let r := KTm.var 2
     .impI (.sub tyN1 tyN1 (.norm (_count_ff_rhs b (_count_ff_at cap r))) (.norm cap))
       (mkListIterConsRawPrf tyTwo tyN1 ktmZeroN1 (_count_ff_rhs (.fst (.var 0)) (.snd (.var 0))) cap b r
         (fun _ hTm rTm => _count_ff_rhs hTm rTm) (.hyp 0)))
  st := st'

  -- _count_ff_at_norm_le : [cap, xs] |- |xs| <= cap -> |_count_ff_at cap xs| <= |xs|
  let (st', lid_count_ff_at_norm_le) := st.add [tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 0))
          (.sub tyN1 tyN1 (.norm (_count_ff_at (.var 0) (.var 1))) (.norm (.var 1))))
    (let capS := KTm.var 1
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
                        (.sub tyN1 tyN1 (.norm (_count_ff_at capS (.var 0))) (.norm (.var 0)))
     let pNil :=
       let cap := KTm.var 0
       let nilW := ktmNil tyTwo
       .impI (.sub tyN1 tyN1 (.norm nilW) cap)
         (let pEq1 := mkCong tyN1 (.norm (.var 0)) (_count_ff_at cap nilW) (.lemma lid_count_ff_at_nil [cap])
          let pEq2 := mkEqTrans tyN1 (.norm ktmZeroN1) (.lemma lid_norm_zero_n1 [])
            (mkEqSym tyN1 (.norm nilW) (.lemma lid_norm_nil_w2 []))
          let pEq := mkEqTrans tyN1 (.norm (_count_ff_at cap nilW)) pEq1 pEq2
          mkRewriteSubL tyN1 tyN1 (.norm nilW) (.norm (_count_ff_at cap nilW)) (.norm nilW)
            (mkEqSym tyN1 (.norm (_count_ff_at cap nilW)) pEq)
            ((mkSubReflOfTy tyN1 (.norm nilW)).getD .topI))
     let pCons :=
       let r := KTm.var 0; let b := KTm.var 1; let cap := KTm.var 2
       let consBR := ktmCons tyTwo b r
       let recTm := _count_ff_at cap r
       let rhsTm := _count_ff_rhs b recTm
       .impI (.sub tyN1 tyN1 (.norm consBR) cap)
         (let pRLeCap := mkSubTrans (.norm r) (.norm consBR) cap (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 0)
          let pIH := KProof.impE (.hyp 1) pRLeCap
          let p2LeCons := KProof.impE (.lemma lid_norm_w2_step_le [b, r, recTm]) pIH
          let pRhsLeCons := mkSubTrans (.norm rhsTm) (.add (ktmNat 2) (.norm recTm)) (.norm consBR)
            (.lemma lid_norm_count_ff_rhs_le [b, recTm]) p2LeCons
          let pRhsLeNormCap := mkSubChain (.norm rhsTm)
            [ (.norm consBR, pRhsLeCons)
            , (cap, .hyp 0)
            , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
          let pUnf := KProof.impE (.lemma lid_count_ff_at_raw [cap, b, r]) pRhsLeNormCap
          let pNormUnf := mkCong tyN1 (.norm (.var 0)) (_count_ff_at cap consBR) pUnf
          mkRewriteSubL tyN1 tyN1 (.norm rhsTm) (.norm (_count_ff_at cap consBR)) (.norm consBR)
            (mkEqSym tyN1 (.norm (_count_ff_at cap consBR)) pNormUnf) pRhsLeCons)
     (mkListInd tyTwo (.var 1) phi pNil pCons).getD .topI)
  st := st'

  -- _count_ff_at_cons : [cap, b, r] |- |cons b r| <= cap -> _count_ff_at cap (cons b r) = _count_ff_rhs b (_count_ff_at cap r)
  let (st', lid_count_ff_at_cons) := st.add [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (_count_ff_at (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
                    (_count_ff_rhs (.var 1) (_count_ff_at (.var 0) (.var 2)))))
    (let cap := KTm.var 0; let b := KTm.var 1; let r := KTm.var 2
     let consBR := ktmCons tyTwo b r
     let recTm := _count_ff_at cap r
     let rhsTm := _count_ff_rhs b recTm
     .impI (.sub tyN1 tyN1 (.norm consBR) cap)
       (let pRLeCap := mkSubTrans (.norm r) (.norm consBR) cap (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 0)
        let pNormLe := KProof.impE (.lemma lid_count_ff_at_norm_le [cap, r]) pRLeCap
        let p2LeCons := KProof.impE (.lemma lid_norm_w2_step_le [b, r, recTm]) pNormLe
        let pRhsLeCons := mkSubTrans (.norm rhsTm) (.add (ktmNat 2) (.norm recTm)) (.norm consBR)
          (.lemma lid_norm_count_ff_rhs_le [b, recTm]) p2LeCons
        let pRhsLeNormCap := mkSubChain (.norm rhsTm)
          [ (.norm consBR, pRhsLeCons)
          , (cap, .hyp 0)
          , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
        .impE (.lemma lid_count_ff_at_raw [cap, b, r]) pRhsLeNormCap))
  st := st'

  -- _count_ff_at_cap_inv : [cap1, cap2, xs] |- |xs| <= cap1 -> |xs| <= cap2 -> _count_ff_at cap1 xs = _count_ff_at cap2 xs
  let (st', lid_count_ff_at_cap_inv) := st.add [tyN1, tyN1, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
      (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 1))
            (.eq tyN1 (_count_ff_at (.var 0) (.var 2)) (_count_ff_at (.var 1) (.var 2)))))
    (let c1S := KTm.var 1; let c2S := KTm.var 2
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) c1S)
       (.imp (.sub tyN1 tyN1 (.norm (.var 0)) c2S)
             (.eq tyN1 (_count_ff_at c1S (.var 0)) (_count_ff_at c2S (.var 0))))
     let pNil :=
       let c1 := KTm.var 0; let c2 := KTm.var 1; let nilW := ktmNil tyTwo
       mkImpChain [.sub tyN1 tyN1 (.norm nilW) c1, .sub tyN1 tyN1 (.norm nilW) c2]
         (mkEqTrans tyN1 (_count_ff_at c1 nilW) (.lemma lid_count_ff_at_nil [c1])
           (mkEqSym tyN1 (_count_ff_at c2 nilW) (.lemma lid_count_ff_at_nil [c2])))
     let pCons :=
       let r := KTm.var 0; let b := KTm.var 1; let c1 := KTm.var 2; let c2 := KTm.var 3
       let consBR := ktmCons tyTwo b r
       mkImpChain [.sub tyN1 tyN1 (.norm consBR) c1, .sub tyN1 tyN1 (.norm consBR) c2]
         (let pR1 := mkSubTrans (.norm r) (.norm consBR) c1 (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 1)
          let pR2 := mkSubTrans (.norm r) (.norm consBR) c2 (.lemma lid_norm_tail_le_w2 [b, r]) (.hyp 0)
          let pIH := mkImpApp (.hyp 2) [pR1, pR2]
          let pU1 := KProof.impE (.lemma lid_count_ff_at_cons [c1, b, r]) (.hyp 1)
          let pU2 := KProof.impE (.lemma lid_count_ff_at_cons [c2, b, r]) (.hyp 0)
          let pCong := mkCong tyN1 (_count_ff_rhs (ktmShift b) (.var 0)) (_count_ff_at c1 r) pIH
          mkEqChain tyN1
            [ (_count_ff_at c1 consBR, pU1)
            , (_count_ff_rhs b (_count_ff_at c1 r), pCong)
            , (_count_ff_rhs b (_count_ff_at c2 r), mkEqSym tyN1 (_count_ff_at c2 consBR) pU2) ]
            (_count_ff_at c2 consBR))
     (mkListInd tyTwo (.var 2) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: count_ff_nil
  let (st', idx_count_ff_nil) := st.add []
    (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1)
    (.lemma lid_count_ff_at_nil [.norm (ktmNil tyTwo)])
  st := st'

  -- EXPORTED: count_ff_cons
  let (st', idx_count_ff_cons) := st.add [tyTwo, tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
              (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1)))))
    (let b := KTm.var 0; let r := KTm.var 1
     let consBR := ktmCons tyTwo b r
     let pUnf := KProof.impE (.lemma lid_count_ff_at_cons [.norm consBR, b, r])
       ((mkSubReflOfTy tyN1 (.norm consBR)).getD .topI)
     let pInv := mkImpApp (.lemma lid_count_ff_at_cap_inv [.norm consBR, .norm r, r])
       [.lemma lid_norm_tail_le_w2 [b, r], (mkSubReflOfTy tyN1 (.norm r)).getD .topI]
     mkEqTrans tyN1 (count_ff consBR) pUnf
       (mkCong tyN1 (_count_ff_rhs (ktmShift b) (.var 0)) (_count_ff_at (.norm consBR) r) pInv))
  st := st'

  -- count_ff_cons_ff : [r] |- count_ff (cons ff r) = succ (count_ff r)
  let (st', lid_count_ff_cons_ff) := st.add [tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo ktmFF (.var 0))) (ktmSucc (count_ff (.var 0))))
    (let r := KTm.var 0
     let p1 := KProof.lemma idx_count_ff_cons [ktmFF, r]
     let p2 := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift (count_ff r))) (ktmShift (count_ff r)))
     mkEqTrans tyN1 (count_ff (ktmCons tyTwo ktmFF r)) p1 p2)
  st := st'

  -- count_ff_cons_tt : [r] |- count_ff (cons tt r) = count_ff r
  let (st', lid_count_ff_cons_tt) := st.add [tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo ktmTT (.var 0))) (count_ff (.var 0)))
    (let r := KTm.var 0
     let p1 := KProof.lemma idx_count_ff_cons [ktmTT, r]
     let p2 := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift (count_ff r))) (ktmShift (count_ff r)))
     mkEqTrans tyN1 (count_ff (ktmCons tyTwo ktmTT r)) p1 p2)
  st := st'

  -- count_ff_le_cons : [b, r] |- count_ff r <= count_ff (cons b r)
  let (st', lid_count_ff_le_cons) := st.add [tyTwo, tyW2]
    (.sub tyN1 tyN1 (count_ff (.var 1)) (count_ff (ktmCons tyTwo (.var 0) (.var 1))))
    (let r := KTm.var 1
     let rS := KTm.var 2
     let motive := KFm.sub tyN1 tyN1 (count_ff rS) (count_ff (ktmCons tyTwo (.var 0) rS))
     let pFF :=
       mkRewriteSubR tyN1 tyN1 (count_ff r) (ktmSucc (count_ff r)) (count_ff (ktmCons tyTwo ktmFF r))
         (mkEqSym tyN1 (count_ff (ktmCons tyTwo ktmFF r)) (.lemma lid_count_ff_cons_ff [r]))
         (mkN1LeSuccInline (count_ff r))
     let pTT :=
       mkRewriteSubR tyN1 tyN1 (count_ff r) (count_ff r) (count_ff (ktmCons tyTwo ktmTT r))
         (mkEqSym tyN1 (count_ff (ktmCons tyTwo ktmTT r)) (.lemma lid_count_ff_cons_tt [r]))
         ((mkSubReflOfTy tyN1 (count_ff r)).getD .topI)
     mkTwoCases (.var 0) motive pFF pTT)
  st := st'

  -- count_ff_cons_eq_zero : [b, r] |- count_ff (cons b r) = 0 -> (b = tt /\ count_ff r = 0)
  let (st', lid_count_ff_cons_eq_zero) := st.add [tyTwo, tyW2]
    (.imp (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1))) ktmZeroN1)
          (.and (.eq tyTwo (.var 0) ktmTT) (.eq tyN1 (count_ff (.var 1)) ktmZeroN1)))
    (let b := KTm.var 0; let r := KTm.var 1
     let goalAnd := KFm.and (.eq tyTwo b ktmTT) (.eq tyN1 (count_ff r) ktmZeroN1)
     .impI (.eq tyN1 (count_ff (ktmCons tyTwo b r)) ktmZeroN1)
       (mkTwoCasesWithEq b goalAnd
         -- Hyp 0 : b = ff, Hyp 1 : count_ff (cons b r) = 0
         (let pConsEq := mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift r))) b (.hyp 0)
          let pSuccEq0 := mkEqChain tyN1
            [ (ktmSucc (count_ff r), mkEqSym tyN1 (count_ff (ktmCons tyTwo ktmFF r)) (.lemma lid_count_ff_cons_ff [r]))
            , (count_ff (ktmCons tyTwo ktmFF r), mkEqSym tyN1 (count_ff (ktmCons tyTwo b r)) pConsEq)
            , (count_ff (ktmCons tyTwo b r), .hyp 1) ] ktmZeroN1
          .botE goalAnd (.impE (.lemma lid_succ_ne_zero [count_ff r]) pSuccEq0))
         -- Hyp 0 : b = tt, Hyp 1 : count_ff (cons b r) = 0
         (let pConsEq := mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift r))) b (.hyp 0)
          let pREq0 := mkEqChain tyN1
            [ (count_ff r, mkEqSym tyN1 (count_ff (ktmCons tyTwo ktmTT r)) (.lemma lid_count_ff_cons_tt [r]))
            , (count_ff (ktmCons tyTwo ktmTT r), mkEqSym tyN1 (count_ff (ktmCons tyTwo b r)) pConsEq)
            , (count_ff (ktmCons tyTwo b r), .hyp 1) ] ktmZeroN1
          .andI (.hyp 0) pREq0)))
  st := st'

  -- --------------------------------------------------------------------------
  -- Part D: Unfolding Equations for eval_3cnf_at, arity_red_at, super_consistent
  -- --------------------------------------------------------------------------

  -- EXPORTED: eval_3cnf_at_nil : [cap, u] |- eval_3cnf_at cap u nil = nil
  let (st', idx_eval_3cnf_at_nil) := st.add [tyN1, tyW2]
    (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmNil tyIClause3)) (ktmNil tyTwo))
    (let cap := KTm.var 0; let u := KTm.var 1
     let uCons := ktmCons tyTwo (_evalClause3 (ktmShift (ktmShift u)) (.snd (.fst (.var 0)))) (.snd (.var 0))
     let pBound := mkRewriteSubL tyN1 tyN1 (ktmNat 3) (.norm (ktmNil tyTwo)) (.norm cap)
       (mkEqSym tyN1 (.norm (ktmNil tyTwo)) (.lemma lid_norm_nil_w2 []))
       (.lemma lid_n1_three_le_norm [cap])
     mkListIterNilPrf tyIClause3 tyW2 (ktmNil tyTwo) uCons cap pBound)
  st := st'

  -- eval_3cnf_at_raw : [cap, u, ic, rest] |- |cons (_evalClause3 u (snd ic)) (eval_3cnf_at cap u rest)| <= |cap| -> ...
  let (st', lid_eval_3cnf_at_raw) := st.add [tyN1, tyW2, tyIClause3, tyCNF3]
    (.imp (.sub tyN1 tyN1
            (.norm (ktmCons tyTwo (_evalClause3 (.var 1) (.snd (.var 2)))
                                  (eval_3cnf_at (.var 0) (.var 1) (.var 3))))
            (.norm (.var 0)))
          (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
                    (ktmCons tyTwo (_evalClause3 (.var 1) (.snd (.var 2)))
                                   (eval_3cnf_at (.var 0) (.var 1) (.var 3)))))
    (let cap := KTm.var 0; let u := KTm.var 1; let ic := KTm.var 2; let rest := KTm.var 3
     let uCons := ktmCons tyTwo (_evalClause3 (ktmShift (ktmShift u)) (.snd (.fst (.var 0)))) (.snd (.var 0))
     let rhs := ktmCons tyTwo (_evalClause3 u (.snd ic)) (eval_3cnf_at cap u rest)
     .impI (.sub tyN1 tyN1 (.norm rhs) (.norm cap))
       (mkListIterConsRawPrf tyIClause3 tyW2 (ktmNil tyTwo) uCons cap ic rest
         (fun sh icTm rTm => ktmCons tyTwo (_evalClause3 (ktmRen sh u) (.snd icTm)) rTm)
         (.hyp 0)))
  st := st'

  -- eval_3cnf_at_norm_le : [cap, u, xs] |- |xs| <= cap -> |eval_3cnf_at cap u xs| <= |xs|
  let (st', lid_eval_3cnf_at_norm_le) := st.add [tyN1, tyW2, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.var 0))
          (.sub tyN1 tyN1 (.norm (eval_3cnf_at (.var 0) (.var 1) (.var 2))) (.norm (.var 2))))
    (let capS := KTm.var 1; let uS := KTm.var 2
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
                        (.sub tyN1 tyN1 (.norm (eval_3cnf_at capS uS (.var 0))) (.norm (.var 0)))
     let pNil :=
       let cap := KTm.var 0; let u := KTm.var 1
       let nilC := ktmNil tyIClause3
       .impI (.sub tyN1 tyN1 (.norm nilC) cap)
         (let pEq1 := mkCong tyN1 (.norm (.var 0)) (eval_3cnf_at cap u nilC) (.lemma idx_eval_3cnf_at_nil [cap, u])
          let pEq2 := mkEqTrans tyN1 (.norm (ktmNil tyTwo)) (.lemma lid_norm_nil_w2 [])
            (mkEqSym tyN1 (.norm nilC) (.lemma lid_norm_nil_cnf3 []))
          let pEq := mkEqTrans tyN1 (.norm (eval_3cnf_at cap u nilC)) pEq1 pEq2
          mkRewriteSubL tyN1 tyN1 (.norm nilC) (.norm (eval_3cnf_at cap u nilC)) (.norm nilC)
            (mkEqSym tyN1 (.norm (eval_3cnf_at cap u nilC)) pEq)
            ((mkSubReflOfTy tyN1 (.norm nilC)).getD .topI))
     let pCons :=
       let rest := KTm.var 0; let ic := KTm.var 1; let cap := KTm.var 2; let u := KTm.var 3
       let consIC := ktmCons tyIClause3 ic rest
       let recTm := eval_3cnf_at cap u rest
       let b0 := _evalClause3 u (.snd ic)
       let rhsTm := ktmCons tyTwo b0 recTm
       .impI (.sub tyN1 tyN1 (.norm consIC) cap)
         (let pRestLeCap := mkSubTrans (.norm rest) (.norm consIC) cap
            (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 0)
          let pIH := KProof.impE (.hyp 1) pRestLeCap
          let p5LeCons := KProof.impE (.lemma lid_norm_cnf3_ge_5 [ic, rest, recTm]) pIH
          let pRhsLeCons := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 5) (.norm recTm)) (.norm rhsTm)
            (.norm consIC) (mkEqSym tyN1 (.norm rhsTm) (.lemma lid_norm_cons_w2 [b0, recTm])) p5LeCons
          let pRhsLeNormCap := mkSubChain (.norm rhsTm)
            [ (.norm consIC, pRhsLeCons)
            , (cap, .hyp 0)
            , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
          let pUnf := KProof.impE (.lemma lid_eval_3cnf_at_raw [cap, u, ic, rest]) pRhsLeNormCap
          let pNormUnf := mkCong tyN1 (.norm (.var 0)) (eval_3cnf_at cap u consIC) pUnf
          mkRewriteSubL tyN1 tyN1 (.norm rhsTm) (.norm (eval_3cnf_at cap u consIC)) (.norm consIC)
            (mkEqSym tyN1 (.norm (eval_3cnf_at cap u consIC)) pNormUnf) pRhsLeCons)
     (mkListInd tyIClause3 (.var 2) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: eval_3cnf_at_cons
  let (st', idx_eval_3cnf_at_cons) := st.add [tyN1, tyW2, tyIClause3, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyIClause3 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
                    (ktmCons tyTwo (_evalClause3 (.var 1) (.snd (.var 2)))
                                   (eval_3cnf_at (.var 0) (.var 1) (.var 3)))))
    (let cap := KTm.var 0; let u := KTm.var 1; let ic := KTm.var 2; let rest := KTm.var 3
     let consIC := ktmCons tyIClause3 ic rest
     let recTm := eval_3cnf_at cap u rest
     let b0 := _evalClause3 u (.snd ic)
     let rhsTm := ktmCons tyTwo b0 recTm
     .impI (.sub tyN1 tyN1 (.norm consIC) cap)
       (let pRestLeCap := mkSubTrans (.norm rest) (.norm consIC) cap
          (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 0)
        let pNormLe := KProof.impE (.lemma lid_eval_3cnf_at_norm_le [cap, u, rest]) pRestLeCap
        let p5LeCons := KProof.impE (.lemma lid_norm_cnf3_ge_5 [ic, rest, recTm]) pNormLe
        let pRhsLeCons := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 5) (.norm recTm)) (.norm rhsTm)
          (.norm consIC) (mkEqSym tyN1 (.norm rhsTm) (.lemma lid_norm_cons_w2 [b0, recTm])) p5LeCons
        let pRhsLeNormCap := mkSubChain (.norm rhsTm)
          [ (.norm consIC, pRhsLeCons)
          , (cap, .hyp 0)
          , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
        .impE (.lemma lid_eval_3cnf_at_raw [cap, u, ic, rest]) pRhsLeNormCap))
  st := st'

  -- EXPORTED: arity_red_at_nil : [cap, u, y] |- arity_red_at cap u y nil = nil
  let (st', idx_arity_red_at_nil) := st.add [tyN1, tyW2, tySuperAssign]
    (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmNil tyIClause3)) (ktmNil tyTwo))
    (let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2
     let u2 := ktmShift (ktmShift u); let y2 := ktmShift (ktmShift y)
     let uCons :=
       ktmCons tyTwo (_evalCon1 u2 y2 (.fst (.var 0)))
         (ktmCons tyTwo (_evalCon2 u2 y2 (.fst (.var 0)))
           (ktmCons tyTwo (_evalCon3 u2 y2 (.fst (.var 0))) (.snd (.var 0))))
     let pBound := mkRewriteSubL tyN1 tyN1 (ktmNat 3) (.norm (ktmNil tyTwo)) (.norm cap)
       (mkEqSym tyN1 (.norm (ktmNil tyTwo)) (.lemma lid_norm_nil_w2 []))
       (.lemma lid_n1_three_le_norm [cap])
     mkListIterNilPrf tyIClause3 tyW2 (ktmNil tyTwo) uCons cap pBound)
  st := st'

  -- arity_red_at_raw
  let (st', lid_arity_red_at_raw) := st.add [tyN1, tyW2, tySuperAssign, tyIClause3, tyCNF3]
    (.imp (.sub tyN1 tyN1
            (.norm (ktmCons tyTwo (_evalCon1 (.var 1) (.var 2) (.var 3))
                     (ktmCons tyTwo (_evalCon2 (.var 1) (.var 2) (.var 3))
                       (ktmCons tyTwo (_evalCon3 (.var 1) (.var 2) (.var 3))
                         (arity_red_at (.var 0) (.var 1) (.var 2) (.var 4))))))
            (.norm (.var 0)))
          (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmCons tyIClause3 (.var 3) (.var 4)))
                    (ktmCons tyTwo (_evalCon1 (.var 1) (.var 2) (.var 3))
                      (ktmCons tyTwo (_evalCon2 (.var 1) (.var 2) (.var 3))
                        (ktmCons tyTwo (_evalCon3 (.var 1) (.var 2) (.var 3))
                          (arity_red_at (.var 0) (.var 1) (.var 2) (.var 4)))))))
    (let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2; let ic := KTm.var 3; let rest := KTm.var 4
     let u2 := ktmShift (ktmShift u); let y2 := ktmShift (ktmShift y)
     let uCons :=
       ktmCons tyTwo (_evalCon1 u2 y2 (.fst (.var 0)))
         (ktmCons tyTwo (_evalCon2 u2 y2 (.fst (.var 0)))
           (ktmCons tyTwo (_evalCon3 u2 y2 (.fst (.var 0))) (.snd (.var 0))))
     let rhs :=
       ktmCons tyTwo (_evalCon1 u y ic)
         (ktmCons tyTwo (_evalCon2 u y ic)
           (ktmCons tyTwo (_evalCon3 u y ic) (arity_red_at cap u y rest)))
     .impI (.sub tyN1 tyN1 (.norm rhs) (.norm cap))
       (mkListIterConsRawPrf tyIClause3 tyW2 (ktmNil tyTwo) uCons cap ic rest
         (fun sh icTm rTm =>
           let uS := ktmRen sh u; let yS := ktmRen sh y
           ktmCons tyTwo (_evalCon1 uS yS icTm)
             (ktmCons tyTwo (_evalCon2 uS yS icTm)
               (ktmCons tyTwo (_evalCon3 uS yS icTm) rTm)))
         (.hyp 0)))
  st := st'

  -- arity_red_at_norm_le : [cap, u, y, xs] |- |xs| <= cap -> |arity_red_at cap u y xs| <= |xs|
  let (st', lid_arity_red_at_norm_le) := st.add [tyN1, tyW2, tySuperAssign, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 0))
          (.sub tyN1 tyN1 (.norm (arity_red_at (.var 0) (.var 1) (.var 2) (.var 3))) (.norm (.var 3))))
    (let capS := KTm.var 1; let uS := KTm.var 2; let yS := KTm.var 3
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
                        (.sub tyN1 tyN1 (.norm (arity_red_at capS uS yS (.var 0))) (.norm (.var 0)))
     let pNil :=
       let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2
       let nilC := ktmNil tyIClause3
       .impI (.sub tyN1 tyN1 (.norm nilC) cap)
         (let pEq1 := mkCong tyN1 (.norm (.var 0)) (arity_red_at cap u y nilC) (.lemma idx_arity_red_at_nil [cap, u, y])
          let pEq2 := mkEqTrans tyN1 (.norm (ktmNil tyTwo)) (.lemma lid_norm_nil_w2 [])
            (mkEqSym tyN1 (.norm nilC) (.lemma lid_norm_nil_cnf3 []))
          let pEq := mkEqTrans tyN1 (.norm (arity_red_at cap u y nilC)) pEq1 pEq2
          mkRewriteSubL tyN1 tyN1 (.norm nilC) (.norm (arity_red_at cap u y nilC)) (.norm nilC)
            (mkEqSym tyN1 (.norm (arity_red_at cap u y nilC)) pEq)
            ((mkSubReflOfTy tyN1 (.norm nilC)).getD .topI))
     let pCons :=
       let rest := KTm.var 0; let ic := KTm.var 1; let cap := KTm.var 2; let u := KTm.var 3; let y := KTm.var 4
       let consIC := ktmCons tyIClause3 ic rest
       let recTm := arity_red_at cap u y rest
       let c1 := _evalCon1 u y ic; let c2 := _evalCon2 u y ic; let c3 := _evalCon3 u y ic
       let rhsTm := ktmCons tyTwo c1 (ktmCons tyTwo c2 (ktmCons tyTwo c3 recTm))
       .impI (.sub tyN1 tyN1 (.norm consIC) cap)
         (let pRestLeCap := mkSubTrans (.norm rest) (.norm consIC) cap
            (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 0)
          let pIH := KProof.impE (.hyp 1) pRestLeCap
          let p15LeCons := KProof.impE (.lemma lid_norm_cnf3_ge_15 [ic, rest, recTm]) pIH
          let pRhsLeCons := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 15) (.norm recTm)) (.norm rhsTm)
            (.norm consIC) (mkEqSym tyN1 (.norm rhsTm) (.lemma lid_norm_cons_w2_3 [c1, c2, c3, recTm])) p15LeCons
          let pRhsLeNormCap := mkSubChain (.norm rhsTm)
            [ (.norm consIC, pRhsLeCons)
            , (cap, .hyp 0)
            , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
          let pUnf := KProof.impE (.lemma lid_arity_red_at_raw [cap, u, y, ic, rest]) pRhsLeNormCap
          let pNormUnf := mkCong tyN1 (.norm (.var 0)) (arity_red_at cap u y consIC) pUnf
          mkRewriteSubL tyN1 tyN1 (.norm rhsTm) (.norm (arity_red_at cap u y consIC)) (.norm consIC)
            (mkEqSym tyN1 (.norm (arity_red_at cap u y consIC)) pNormUnf) pRhsLeCons)
     (mkListInd tyIClause3 (.var 3) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: arity_red_at_cons
  let (st', idx_arity_red_at_cons) := st.add [tyN1, tyW2, tySuperAssign, tyIClause3, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyIClause3 (.var 3) (.var 4))) (.var 0))
          (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmCons tyIClause3 (.var 3) (.var 4)))
                    (ktmCons tyTwo (_evalCon1 (.var 1) (.var 2) (.var 3))
                      (ktmCons tyTwo (_evalCon2 (.var 1) (.var 2) (.var 3))
                        (ktmCons tyTwo (_evalCon3 (.var 1) (.var 2) (.var 3))
                          (arity_red_at (.var 0) (.var 1) (.var 2) (.var 4)))))))
    (let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2; let ic := KTm.var 3; let rest := KTm.var 4
     let consIC := ktmCons tyIClause3 ic rest
     let recTm := arity_red_at cap u y rest
     let c1 := _evalCon1 u y ic; let c2 := _evalCon2 u y ic; let c3 := _evalCon3 u y ic
     let rhsTm := ktmCons tyTwo c1 (ktmCons tyTwo c2 (ktmCons tyTwo c3 recTm))
     .impI (.sub tyN1 tyN1 (.norm consIC) cap)
       (let pRestLeCap := mkSubTrans (.norm rest) (.norm consIC) cap
          (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 0)
        let pNormLe := KProof.impE (.lemma lid_arity_red_at_norm_le [cap, u, y, rest]) pRestLeCap
        let p15LeCons := KProof.impE (.lemma lid_norm_cnf3_ge_15 [ic, rest, recTm]) pNormLe
        let pRhsLeCons := mkRewriteSubL tyN1 tyN1 (.add (ktmNat 15) (.norm recTm)) (.norm rhsTm)
          (.norm consIC) (mkEqSym tyN1 (.norm rhsTm) (.lemma lid_norm_cons_w2_3 [c1, c2, c3, recTm])) p15LeCons
        let pRhsLeNormCap := mkSubChain (.norm rhsTm)
          [ (.norm consIC, pRhsLeCons)
          , (cap, .hyp 0)
          , (.norm cap, .lemma lid_n1_le_norm [cap]) ]
        .impE (.lemma lid_arity_red_at_raw [cap, u, y, ic, rest]) pRhsLeNormCap))
  st := st'

  -- norm_two_le_tt : [b : tyTwo] |- |b| <= |tt|
  let (st', lid_norm_two_le_tt) := st.add [tyTwo]
    (.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT))
    (let b := KTm.var 0
     let pEq := mkEqTrans tyN1 (.norm b) (.lemma lid_norm_two [b])
       (mkEqSym tyN1 (.norm ktmTT) (.lemma lid_norm_two [ktmTT]))
     mkRewriteSubL tyN1 tyN1 (.norm ktmTT) (.norm b) (.norm ktmTT)
       (mkEqSym tyN1 (.norm b) pEq)
       ((mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI))
  st := st'

  -- EXPORTED: super_consistent_nil : [u, y] |- super_consistent u y nil = tt
  let (st', idx_super_consistent_nil) := st.add [tyW2, tySuperAssign]
    (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmNil tyIClause3)) ktmTT)
    (let u := KTm.var 0; let y := KTm.var 1
     let u2 := ktmShift (ktmShift u); let y2 := ktmShift (ktmShift y)
     let uCons := _band (_sym8Eq (_sym8Nth y2 (.fst (.fst (.var 0)))) (_clauseTuple u2 (.snd (.fst (.var 0))))) (.snd (.var 0))
     mkListIterNilPrf tyIClause3 tyTwo ktmTT uCons ktmTT ((mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI))
  st := st'

  -- EXPORTED: super_consistent_cons : [u, y, ic, rest] |- super_consistent u y (cons ic rest) = ...
  let (st', idx_super_consistent_cons) := st.add [tyW2, tySuperAssign, tyIClause3, tyCNF3]
    (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
               (_band (_sym8Eq (_sym8Nth (.var 1) (.fst (.var 2))) (_clauseTuple (.var 0) (.snd (.var 2))))
                      (super_consistent (.var 0) (.var 1) (.var 3))))
    (let u := KTm.var 0; let y := KTm.var 1; let ic := KTm.var 2; let rest := KTm.var 3
     let u2 := ktmShift (ktmShift u); let y2 := ktmShift (ktmShift y)
     let uCons := _band (_sym8Eq (_sym8Nth y2 (.fst (.fst (.var 0)))) (_clauseTuple u2 (.snd (.fst (.var 0))))) (.snd (.var 0))
     let rhs := _band (_sym8Eq (_sym8Nth y (.fst ic)) (_clauseTuple u (.snd ic))) (super_consistent u y rest)
     mkListIterConsRawPrf tyIClause3 tyTwo ktmTT uCons ktmTT ic rest
       (fun sh icTm rTm =>
         _band (_sym8Eq (_sym8Nth (ktmRen sh y) (.fst icTm)) (_clauseTuple (ktmRen sh u) (.snd icTm))) rTm)
       (.lemma lid_norm_two_le_tt [rhs]))
  st := st'

  -- --------------------------------------------------------------------------
  -- Part E: Boolean & Local Clause Lemmas in muIPV
  -- --------------------------------------------------------------------------

  -- band_tt_tt : [] |- _band tt tt = tt
  let (st', lid_band_tt_tt) := st.add []
    (.eq tyTwo (_band ktmTT ktmTT) ktmTT)
    (.ax (.d3BetaR .one .unit ktmFF ktmTT))
  st := st'

  -- band_eq_tt : [a, b] |- _band a b = tt -> (a = tt /\ b = tt)
  let (st', lid_band_eq_tt) := st.add [tyTwo, tyTwo]
    (.imp (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT)
          (.and (.eq tyTwo (.var 0) ktmTT) (.eq tyTwo (.var 1) ktmTT)))
    (let a := KTm.var 0; let b := KTm.var 1
     let goalAnd := KFm.and (.eq tyTwo a ktmTT) (.eq tyTwo b ktmTT)
     .impI (.eq tyTwo (_band a b) ktmTT)
       (mkTwoCasesWithEq a goalAnd
         -- Hyp 0 : a = ff, Hyp 1 : _band a b = tt
         (let pCong := mkCong tyTwo (_band (.var 0) (ktmShift b)) a (.hyp 0)
          let pBeta := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift b))
          let pFFEqTT := mkEqChain tyTwo
            [ (ktmFF, mkEqSym tyTwo (_band ktmFF b) pBeta)
            , (_band ktmFF b, mkEqSym tyTwo (_band a b) pCong)
            , (_band a b, .hyp 1) ] ktmTT
          .botE goalAnd (.impE (.ax (.d3Disj .unit .unit)) pFFEqTT))
         -- Hyp 0 : a = tt, Hyp 1 : _band a b = tt
         (let pCong := mkCong tyTwo (_band (.var 0) (ktmShift b)) a (.hyp 0)
          let pBeta := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift b))
          let pBEqTT := mkEqChain tyTwo
            [ (b, mkEqSym tyTwo (_band ktmTT b) pBeta)
            , (_band ktmTT b, mkEqSym tyTwo (_band a b) pCong)
            , (_band a b, .hyp 1) ] ktmTT
          .andI (.hyp 0) pBEqTT)))
  st := st'

  -- beq_eq_tt : [a, b] |- _beq a b = tt -> a = b
  let (st', lid_beq_eq_tt) := st.add [tyTwo, tyTwo]
    (.imp (.eq tyTwo (_beq (.var 0) (.var 1)) ktmTT) (.eq tyTwo (.var 0) (.var 1)))
    (let a := KTm.var 0; let b := KTm.var 1
     let motiveA := KFm.imp (.eq tyTwo (_beq (.var 0) (ktmShift b)) ktmTT) (.eq tyTwo (.var 0) (ktmShift b))
     let pA_FF :=
       let motiveB := KFm.imp (.eq tyTwo (_beq ktmFF (.var 0)) ktmTT) (.eq tyTwo ktmFF (.var 0))
       let pFF_FF := KProof.impI (.eq tyTwo (_beq ktmFF ktmFF) ktmTT) (.eqI ktmFF)
       let pFF_TT := KProof.impI (.eq tyTwo (_beq ktmFF ktmTT) ktmTT)
         (let pBeta1 := KProof.ax (.d3BetaL .one .unit (ktmShift (_bnot ktmTT)) ktmTT)
          let pBeta2 := KProof.ax (.d3BetaR .one .unit ktmTT ktmFF)
          let pFFEqTT := mkEqChain tyTwo
            [ (ktmFF, mkEqSym tyTwo (_bnot ktmTT) pBeta2)
            , (_bnot ktmTT, mkEqSym tyTwo (_beq ktmFF ktmTT) pBeta1)
            , (_beq ktmFF ktmTT, .hyp 0) ] ktmTT
          .botE (.eq tyTwo ktmFF ktmTT) (.impE (.ax (.d3Disj .unit .unit)) pFFEqTT))
       mkTwoCases b motiveB pFF_FF pFF_TT
     let pA_TT :=
       let motiveB := KFm.imp (.eq tyTwo (_beq ktmTT (.var 0)) ktmTT) (.eq tyTwo ktmTT (.var 0))
       let pTT_FF := KProof.impI (.eq tyTwo (_beq ktmTT ktmFF) ktmTT)
         (let pBeta := KProof.ax (.d3BetaR .one .unit (ktmShift (_bnot ktmFF)) ktmFF)
          let pFFEqTT := mkEqTrans tyTwo ktmFF (mkEqSym tyTwo (_beq ktmTT ktmFF) pBeta) (.hyp 0)
          .botE (.eq tyTwo ktmTT ktmFF) (.impE (.ax (.d3Disj .unit .unit)) pFFEqTT))
       let pTT_TT := KProof.impI (.eq tyTwo (_beq ktmTT ktmTT) ktmTT) (.eqI ktmTT)
       mkTwoCases b motiveB pTT_FF pTT_TT
     mkTwoCases a motiveA pA_FF pA_TT)
  st := st'

  -- evalClauseBits_cong_vals : [signs, v, w] |- fst v = fst w -> fst(snd v) = fst(snd w) -> snd(snd v) = snd(snd w) -> _evalClauseBits signs v = _evalClauseBits signs w
  let (st', lid_evalClauseBits_cong) := st.add [tySym8, tySym8, tySym8]
    (.imp (.eq tyTwo (.fst (.var 1)) (.fst (.var 2)))
      (.imp (.eq tyTwo (.fst (.snd (.var 1))) (.fst (.snd (.var 2))))
        (.imp (.eq tyTwo (.snd (.snd (.var 1))) (.snd (.snd (.var 2))))
              (.eq tyTwo (_evalClauseBits (.var 0) (.var 1)) (_evalClauseBits (.var 0) (.var 2))))))
    (let s := KTm.var 0; let v := KTm.var 1; let w := KTm.var 2
     mkImpChain
       [ .eq tyTwo (.fst v) (.fst w)
       , .eq tyTwo (.fst (.snd v)) (.fst (.snd w))
       , .eq tyTwo (.snd (.snd v)) (.snd (.snd w)) ]
       (let e1 := mkCong tyTwo (_beq (.var 0) (.fst (ktmShift s))) (.fst v) (.hyp 2)
        let e2 := mkCong tyTwo (_beq (.var 0) (.fst (.snd (ktmShift s)))) (.fst (.snd v)) (.hyp 1)
        let e3 := mkCong tyTwo (_beq (.var 0) (.snd (.snd (ktmShift s)))) (.snd (.snd v)) (.hyp 0)
        let e23 := mkCong2 tyTwo _bor
          (_beq (.fst (.snd v)) (.fst (.snd s))) (_beq (.fst (.snd w)) (.fst (.snd s)))
          (_beq (.snd (.snd v)) (.snd (.snd s))) (_beq (.snd (.snd w)) (.snd (.snd s)))
          e2 e3
        mkCong2 tyTwo _bor
          (_beq (.fst v) (.fst s)) (_beq (.fst w) (.fst s))
          (_bor (_beq (.fst (.snd v)) (.fst (.snd s))) (_beq (.snd (.snd v)) (.snd (.snd s))))
          (_bor (_beq (.fst (.snd w)) (.fst (.snd s))) (_beq (.snd (.snd w)) (.snd (.snd s))))
          e1 e23))
  st := st'

  -- clause_complete_local : [u, y, ic] |- _evalClause3 u (snd ic) = tt -> _sym8Eq (_sym8Nth y (fst ic)) (_clauseTuple u (snd ic)) = tt -> (con1 = tt /\ (con2 = tt /\ con3 = tt))
  let (st', lid_clause_complete_local) := st.add [tyW2, tySuperAssign, tyIClause3]
    (.imp (.eq tyTwo (_evalClause3 (.var 0) (.snd (.var 2))) ktmTT)
      (.imp (.eq tyTwo (_sym8Eq (_sym8Nth (.var 1) (.fst (.var 2))) (_clauseTuple (.var 0) (.snd (.var 2)))) ktmTT)
            (.and (.eq tyTwo (_evalCon1 (.var 0) (.var 1) (.var 2)) ktmTT)
                  (.and (.eq tyTwo (_evalCon2 (.var 0) (.var 1) (.var 2)) ktmTT)
                        (.eq tyTwo (_evalCon3 (.var 0) (.var 1) (.var 2)) ktmTT)))))
    (let u := KTm.var 0; let y := KTm.var 1; let ic := KTm.var 2
     let c := KTm.snd ic
     let S := _clauseSigns c
     let T := _clauseTuple u c
     let Y := _sym8Nth y (.fst ic)
     let t1 := _w2Nth u (.fst (.fst c))
     let t2 := _w2Nth u (.fst (.fst (.snd c)))
     let t3 := _w2Nth u (.fst (.snd (.snd c)))
     let beq1T := _beq (.fst Y) (.fst T)
     let beq2T := _beq (.fst (.snd Y)) (.fst (.snd T))
     let beq3T := _beq (.snd (.snd Y)) (.snd (.snd T))
     mkImpChain
       [ .eq tyTwo (_evalClause3 u c) ktmTT
       , .eq tyTwo (_sym8Eq Y T) ktmTT ]
       (let hSplit1 := KProof.impE (.lemma lid_band_eq_tt [beq1T, _band beq2T beq3T]) (.hyp 0)
        let hBeq1T := KProof.andE1 hSplit1
        let hSplit2 := KProof.impE (.lemma lid_band_eq_tt [beq2T, beq3T]) (.andE2 hSplit1)
        let hBeq2T := KProof.andE1 hSplit2
        let hBeq3T := KProof.andE2 hSplit2
        let hEq1 := KProof.impE (.lemma lid_beq_eq_tt [.fst Y, .fst T]) hBeq1T
        let hEq2 := KProof.impE (.lemma lid_beq_eq_tt [.fst (.snd Y), .fst (.snd T)]) hBeq2T
        let hEq3 := KProof.impE (.lemma lid_beq_eq_tt [.snd (.snd Y), .snd (.snd T)]) hBeq3T
        let hBitsEq := mkImpApp (.lemma lid_evalClauseBits_cong [S, Y, T]) [hEq1, hEq2, hEq3]
        let hBitsY := mkEqTrans tyTwo (_evalClauseBits S Y) hBitsEq (.hyp 1)
        let pFstT := KProof.ax (.d2Fst t1 (.pair t2 t3))
        let pSndT := KProof.ax (.d2Snd t1 (.pair t2 t3))
        let pFstSndT := mkEqTrans tyTwo (.fst (.snd T))
          (mkCong tyTwo (.fst (.var 0)) (.snd T) pSndT) (.ax (.d2Fst t2 t3))
        let pSndSndT := mkEqTrans tyTwo (.snd (.snd T))
          (mkCong tyTwo (.snd (.var 0)) (.snd T) pSndT) (.ax (.d2Snd t2 t3))
        let hBeq1 := mkRewriteEqL tyTwo beq1T (_beq (.fst Y) t1) ktmTT
          (mkCong tyTwo (_beq (ktmShift (.fst Y)) (.var 0)) (.fst T) pFstT) hBeq1T
        let hBeq2 := mkRewriteEqL tyTwo beq2T (_beq (.fst (.snd Y)) t2) ktmTT
          (mkCong tyTwo (_beq (ktmShift (.fst (.snd Y))) (.var 0)) (.fst (.snd T)) pFstSndT) hBeq2T
        let hBeq3 := mkRewriteEqL tyTwo beq3T (_beq (.snd (.snd Y)) t3) ktmTT
          (mkCong tyTwo (_beq (ktmShift (.snd (.snd Y))) (.var 0)) (.snd (.snd T)) pSndSndT) hBeq3T
        let mkConTT (bRhs : KTm) (hB : KProof) : KProof :=
          mkEqTrans tyTwo (_band (_evalClauseBits S Y) bRhs)
            (mkCong2 tyTwo _band (_evalClauseBits S Y) ktmTT bRhs ktmTT hBitsY hB)
            (.lemma lid_band_tt_tt [])
        .andI (mkConTT (_beq (.fst Y) t1) hBeq1)
          (.andI (mkConTT (_beq (.fst (.snd Y)) t2) hBeq2)
                 (mkConTT (_beq (.snd (.snd Y)) t3) hBeq3))))
  st := st'

  -- clause_sound_local : [u, y, ic] |- con1 = tt -> con2 = tt -> con3 = tt -> _evalClause3 u (snd ic) = tt
  let (st', lid_clause_sound_local) := st.add [tyW2, tySuperAssign, tyIClause3]
    (.imp (.eq tyTwo (_evalCon1 (.var 0) (.var 1) (.var 2)) ktmTT)
      (.imp (.eq tyTwo (_evalCon2 (.var 0) (.var 1) (.var 2)) ktmTT)
        (.imp (.eq tyTwo (_evalCon3 (.var 0) (.var 1) (.var 2)) ktmTT)
              (.eq tyTwo (_evalClause3 (.var 0) (.snd (.var 2))) ktmTT))))
    (let u := KTm.var 0; let y := KTm.var 1; let ic := KTm.var 2
     let c := KTm.snd ic
     let S := _clauseSigns c
     let T := _clauseTuple u c
     let Y := _sym8Nth y (.fst ic)
     let t1 := _w2Nth u (.fst (.fst c))
     let t2 := _w2Nth u (.fst (.fst (.snd c)))
     let t3 := _w2Nth u (.fst (.snd (.snd c)))
     mkImpChain
       [ .eq tyTwo (_evalCon1 u y ic) ktmTT
       , .eq tyTwo (_evalCon2 u y ic) ktmTT
       , .eq tyTwo (_evalCon3 u y ic) ktmTT ]
       (let hSp1 := KProof.impE (.lemma lid_band_eq_tt [_evalClauseBits S Y, _beq (.fst Y) t1]) (.hyp 2)
        let hSp2 := KProof.impE (.lemma lid_band_eq_tt [_evalClauseBits S Y, _beq (.fst (.snd Y)) t2]) (.hyp 1)
        let hSp3 := KProof.impE (.lemma lid_band_eq_tt [_evalClauseBits S Y, _beq (.snd (.snd Y)) t3]) (.hyp 0)
        let hBitsY := KProof.andE1 hSp1
        let hY1_t1 := KProof.impE (.lemma lid_beq_eq_tt [.fst Y, t1]) (.andE2 hSp1)
        let hY2_t2 := KProof.impE (.lemma lid_beq_eq_tt [.fst (.snd Y), t2]) (.andE2 hSp2)
        let hY3_t3 := KProof.impE (.lemma lid_beq_eq_tt [.snd (.snd Y), t3]) (.andE2 hSp3)
        let pFstT := KProof.ax (.d2Fst t1 (.pair t2 t3))
        let pSndT := KProof.ax (.d2Snd t1 (.pair t2 t3))
        let pFstSndT := mkEqTrans tyTwo (.fst (.snd T))
          (mkCong tyTwo (.fst (.var 0)) (.snd T) pSndT) (.ax (.d2Fst t2 t3))
        let pSndSndT := mkEqTrans tyTwo (.snd (.snd T))
          (mkCong tyTwo (.snd (.var 0)) (.snd T) pSndT) (.ax (.d2Snd t2 t3))
        let hEq1 := mkEqTrans tyTwo (.fst Y) hY1_t1 (mkEqSym tyTwo (.fst T) pFstT)
        let hEq2 := mkEqTrans tyTwo (.fst (.snd Y)) hY2_t2 (mkEqSym tyTwo (.fst (.snd T)) pFstSndT)
        let hEq3 := mkEqTrans tyTwo (.snd (.snd Y)) hY3_t3 (mkEqSym tyTwo (.snd (.snd T)) pSndSndT)
        let hBitsEq := mkImpApp (.lemma lid_evalClauseBits_cong [S, T, Y])
          [ mkEqSym tyTwo (.fst Y) hEq1
          , mkEqSym tyTwo (.fst (.snd Y)) hEq2
          , mkEqSym tyTwo (.snd (.snd Y)) hEq3 ]
        mkEqTrans tyTwo (_evalClauseBits S T) hBitsEq hBitsY))
  st := st'

  -- count_ff_3tt : [c1, c2, c3, r] |- c1 = tt -> c2 = tt -> c3 = tt -> count_ff r = 0 -> count_ff (cons c1 (cons c2 (cons c3 r))) = 0
  let (st', lid_count_ff_3tt) := st.add [tyTwo, tyTwo, tyTwo, tyW2]
    (.imp (.eq tyTwo (.var 0) ktmTT)
      (.imp (.eq tyTwo (.var 1) ktmTT)
        (.imp (.eq tyTwo (.var 2) ktmTT)
          (.imp (.eq tyN1 (count_ff (.var 3)) ktmZeroN1)
                (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 1) (ktmCons tyTwo (.var 2) (.var 3)))))
                          ktmZeroN1)))))
    (let c1 := KTm.var 0; let c2 := KTm.var 1; let c3 := KTm.var 2; let r := KTm.var 3
     let l1 := ktmCons tyTwo c3 r
     let l2 := ktmCons tyTwo c2 l1
     let l3 := ktmCons tyTwo c1 l2
     mkImpChain
       [ .eq tyTwo c1 ktmTT
       , .eq tyTwo c2 ktmTT
       , .eq tyTwo c3 ktmTT
       , .eq tyN1 (count_ff r) ktmZeroN1 ]
       (let p1 := mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift l2))) c1 (.hyp 3)
        let p2 := KProof.lemma lid_count_ff_cons_tt [l2]
        let p3 := mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift l1))) c2 (.hyp 2)
        let p4 := KProof.lemma lid_count_ff_cons_tt [l1]
        let p5 := mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift r))) c3 (.hyp 1)
        let p6 := KProof.lemma lid_count_ff_cons_tt [r]
        mkEqChain tyN1
          [ (count_ff l3, p1)
          , (count_ff (ktmCons tyTwo ktmTT l2), p2)
          , (count_ff l2, p3)
          , (count_ff (ktmCons tyTwo ktmTT l1), p4)
          , (count_ff l1, p5)
          , (count_ff (ktmCons tyTwo ktmTT r), p6)
          , (count_ff r, .hyp 0) ] ktmZeroN1))
  st := st'

  -- count_ff_3cons_has_ff : [c1, c2, c3, r] |- (c1 = ff \/ (c2 = ff \/ c3 = ff)) -> succ(count_ff r) <= count_ff (cons c1 (cons c2 (cons c3 r)))
  let (st', lid_count_ff_3cons_ge_succ) := st.add [tyTwo, tyTwo, tyTwo, tyW2]
    (.imp (.or (.eq tyTwo (.var 0) ktmFF)
               (.or (.eq tyTwo (.var 1) ktmFF) (.eq tyTwo (.var 2) ktmFF)))
          (.sub tyN1 tyN1 (ktmSucc (count_ff (.var 3)))
                          (count_ff (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 1) (ktmCons tyTwo (.var 2) (.var 3)))))))
    (let c1 := KTm.var 0; let c2 := KTm.var 1; let c3 := KTm.var 2; let r := KTm.var 3
     let l1 := ktmCons tyTwo c3 r
     let l2 := ktmCons tyTwo c2 l1
     let l3 := ktmCons tyTwo c1 l2
     .impI (.or (.eq tyTwo c1 ktmFF) (.or (.eq tyTwo c2 ktmFF) (.eq tyTwo c3 ktmFF)))
       (let br1 :=
          -- Hyp 0 : c1 = ff
          let pRLeL2 := mkSubTrans (count_ff r) (count_ff l1) (count_ff l2)
            (.lemma lid_count_ff_le_cons [c3, r]) (.lemma lid_count_ff_le_cons [c2, l1])
          let pSuccLe := KProof.impE (.lemma lid_succ_le_mono [count_ff r, count_ff l2]) pRLeL2
          let pEq := mkEqTrans tyN1 (count_ff l3)
            (mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift l2))) c1 (.hyp 0))
            (.lemma lid_count_ff_cons_ff [l2])
          mkRewriteSubR tyN1 tyN1 (ktmSucc (count_ff r)) (ktmSucc (count_ff l2)) (count_ff l3)
            (mkEqSym tyN1 (count_ff l3) pEq) pSuccLe
        let br2 :=
          -- Hyp 0 : c2 = ff
          let pSuccLeL1 := KProof.impE (.lemma lid_succ_le_mono [count_ff r, count_ff l1])
            (.lemma lid_count_ff_le_cons [c3, r])
          let pEqL2 := mkEqTrans tyN1 (count_ff l2)
            (mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift l1))) c2 (.hyp 0))
            (.lemma lid_count_ff_cons_ff [l1])
          let pLeL2 := mkRewriteSubR tyN1 tyN1 (ktmSucc (count_ff r)) (ktmSucc (count_ff l1)) (count_ff l2)
            (mkEqSym tyN1 (count_ff l2) pEqL2) pSuccLeL1
          mkSubTrans (ktmSucc (count_ff r)) (count_ff l2) (count_ff l3)
            pLeL2 (.lemma lid_count_ff_le_cons [c1, l2])
        let br3 :=
          -- Hyp 0 : c3 = ff
          let pEqL1 := mkEqTrans tyN1 (count_ff l1)
            (mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift r))) c3 (.hyp 0))
            (.lemma lid_count_ff_cons_ff [r])
          let pLeL1 := mkRewriteSubR tyN1 tyN1 (ktmSucc (count_ff r)) (ktmSucc (count_ff r)) (count_ff l1)
            (mkEqSym tyN1 (count_ff l1) pEqL1)
            ((mkSubReflOfTy tyN1 (ktmSucc (count_ff r))).getD .topI)
          mkSubChain (ktmSucc (count_ff r))
            [ (count_ff l1, pLeL1)
            , (count_ff l2, .lemma lid_count_ff_le_cons [c2, l1])
            , (count_ff l3, .lemma lid_count_ff_le_cons [c1, l2]) ]
        .orE (.hyp 0) br1 (.orE (.hyp 0) br2 br3)))
  st := st'

  -- clause_unsat_step : [u, y, ic, r1, r2] |- count_ff r1 <= count_ff r2 -> count_ff (cons c0 r1) <= count_ff (cons c1 (cons c2 (cons c3 r2)))
  let (st', lid_clause_unsat_step) := st.add [tyW2, tySuperAssign, tyIClause3, tyW2, tyW2]
    (.imp (.sub tyN1 tyN1 (count_ff (.var 3)) (count_ff (.var 4)))
          (.sub tyN1 tyN1 (count_ff (ktmCons tyTwo (_evalClause3 (.var 0) (.snd (.var 2))) (.var 3)))
                          (count_ff (ktmCons tyTwo (_evalCon1 (.var 0) (.var 1) (.var 2))
                            (ktmCons tyTwo (_evalCon2 (.var 0) (.var 1) (.var 2))
                              (ktmCons tyTwo (_evalCon3 (.var 0) (.var 1) (.var 2)) (.var 4)))))))
    (let u := KTm.var 0; let y := KTm.var 1; let ic := KTm.var 2; let r1 := KTm.var 3; let r2 := KTm.var 4
     let c0 := _evalClause3 u (.snd ic)
     let c1 := _evalCon1 u y ic; let c2 := _evalCon2 u y ic; let c3 := _evalCon3 u y ic
     let l1 := ktmCons tyTwo c3 r2
     let l2 := ktmCons tyTwo c2 l1
     let l3 := ktmCons tyTwo c1 l2
     let lhs := count_ff (ktmCons tyTwo c0 r1)
     let rhs := count_ff l3
     let goalSub := KFm.sub tyN1 tyN1 lhs rhs
     let or23Fm := KFm.or (.eq tyTwo c2 ktmFF) (.eq tyTwo c3 ktmFF)
     let or123Fm := KFm.or (.eq tyTwo c1 ktmFF) or23Fm
     .impI (.sub tyN1 tyN1 (count_ff r1) (count_ff r2))
       (mkTwoCasesWithEq c0 goalSub
         -- c0 = ff (Hyp 0 : c0 = ff, Hyp 1 : count_ff r1 <= count_ff r2)
         (let pLhsEq := mkEqTrans tyN1 lhs
            (mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift r1))) c0 (.hyp 0))
            (.lemma lid_count_ff_cons_ff [r1])
          let pSuccMono := KProof.impE (.lemma lid_succ_le_mono [count_ff r1, count_ff r2]) (.hyp 1)
          let pLhsLeSuccR2 := mkRewriteSubL tyN1 tyN1 (ktmSucc (count_ff r1)) lhs (ktmSucc (count_ff r2))
            (mkEqSym tyN1 lhs pLhsEq) pSuccMono
          -- Prove or123Fm or contradiction if c1 = c2 = c3 = tt
          let pOrOrBot : KProof :=
            mkTwoCasesWithEq c1 goalSub
              -- Hyp 0 : c1 = ff (note: pLhsLeSuccR2 uses .hyp 0/.hyp 1 so shift hyps by +1!)
              (let pSuccR2LeRhs := KProof.impE (.lemma lid_count_ff_3cons_ge_succ [c1, c2, c3, r2])
                 (.orI1 (.hyp 0) or23Fm)
               mkSubTrans lhs (ktmSucc (count_ff r2)) rhs (kproofShiftHyps 0 1 pLhsLeSuccR2) pSuccR2LeRhs)
              -- Hyp 0 : c1 = tt
              (mkTwoCasesWithEq c2 goalSub
                -- Hyp 0 : c2 = ff
                (let pSuccR2LeRhs := KProof.impE (.lemma lid_count_ff_3cons_ge_succ [c1, c2, c3, r2])
                   (.orI2 (.eq tyTwo c1 ktmFF) (.orI1 (.hyp 0) (.eq tyTwo c3 ktmFF)))
                 mkSubTrans lhs (ktmSucc (count_ff r2)) rhs (kproofShiftHyps 0 2 pLhsLeSuccR2) pSuccR2LeRhs)
                -- Hyp 0 : c2 = tt
                (mkTwoCasesWithEq c3 goalSub
                  -- Hyp 0 : c3 = ff
                  (let pSuccR2LeRhs := KProof.impE (.lemma lid_count_ff_3cons_ge_succ [c1, c2, c3, r2])
                     (.orI2 (.eq tyTwo c1 ktmFF) (.orI2 (.eq tyTwo c2 ktmFF) (.hyp 0)))
                   mkSubTrans lhs (ktmSucc (count_ff r2)) rhs (kproofShiftHyps 0 3 pLhsLeSuccR2) pSuccR2LeRhs)
                  -- Hyp 0 : c3 = tt, Hyp 1 : c2 = tt, Hyp 2 : c1 = tt, Hyp 3 : c0 = ff
                  (let pC0TT := mkImpApp (.lemma lid_clause_sound_local [u, y, ic]) [.hyp 2, .hyp 1, .hyp 0]
                   let pFFEqTT := mkEqTrans tyTwo ktmFF (mkEqSym tyTwo c0 (.hyp 3)) pC0TT
                   .botE goalSub (.impE (.ax (.d3Disj .unit .unit)) pFFEqTT))))
          pOrOrBot)
         -- c0 = tt (Hyp 0 : c0 = tt, Hyp 1 : count_ff r1 <= count_ff r2)
         (let pLhsEq := mkEqTrans tyN1 lhs
            (mkCong tyN1 (count_ff (ktmCons tyTwo (.var 0) (ktmShift r1))) c0 (.hyp 0))
            (.lemma lid_count_ff_cons_tt [r1])
          let pChain := mkSubChain (count_ff r1)
            [ (count_ff r2, .hyp 1)
            , (count_ff l1, .lemma lid_count_ff_le_cons [c3, r2])
            , (count_ff l2, .lemma lid_count_ff_le_cons [c2, l1])
            , (rhs, .lemma lid_count_ff_le_cons [c1, l2]) ]
          mkRewriteSubL tyN1 tyN1 (count_ff r1) lhs rhs (mkEqSym tyN1 lhs pLhsEq) pChain)))
  st := st'

  -- --------------------------------------------------------------------------
  -- Part F: Main Four Theorems (Fixed-Cap Induction + Instantiation)
  -- --------------------------------------------------------------------------

  -- arity_red_at_count : [cap, u, y, xs] |- |xs| <= cap -> w2_len (arity_red_at cap u y xs) = 3 * w2_len (eval_3cnf_at cap u xs)
  let (st', lid_arity_red_at_count) := st.add [tyN1, tyW2, tySuperAssign, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 0))
          (.eq tyN1 (w2_len (arity_red_at (.var 0) (.var 1) (.var 2) (.var 3)))
                    (.mul (ktmNat 3) (w2_len (eval_3cnf_at (.var 0) (.var 1) (.var 3))))))
    (let capS := KTm.var 1; let uS := KTm.var 2; let yS := KTm.var 3
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
       (.eq tyN1 (w2_len (arity_red_at capS uS yS (.var 0)))
                 (.mul (ktmNat 3) (w2_len (eval_3cnf_at capS uS (.var 0)))))
     let pNil :=
       let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2
       let nilC := ktmNil tyIClause3
       .impI (.sub tyN1 tyN1 (.norm nilC) cap)
         (let pL1 := mkCong tyN1 (w2_len (.var 0)) (arity_red_at cap u y nilC) (.lemma idx_arity_red_at_nil [cap, u, y])
          let pL2 := KProof.lemma idx_w2_len_nil []
          let pR1 := mkCong tyN1 (.mul (ktmNat 3) (w2_len (.var 0))) (eval_3cnf_at cap u nilC) (.lemma idx_eval_3cnf_at_nil [cap, u])
          let pR2 := mkCong tyN1 (.mul (ktmNat 3) (.var 0)) (w2_len (ktmNil tyTwo)) (.lemma idx_w2_len_nil [])
          let pR3 := KProof.lemma lid_mul_zero_r [ktmNat 3]
          let pR := mkEqChain tyN1
            [ (.mul (ktmNat 3) (w2_len (eval_3cnf_at cap u nilC)), pR1)
            , (.mul (ktmNat 3) (w2_len (ktmNil tyTwo)), pR2)
            , (.mul (ktmNat 3) ktmZeroN1, pR3) ] ktmZeroN1
          mkEqChain tyN1
            [ (w2_len (arity_red_at cap u y nilC), pL1)
            , (w2_len (ktmNil tyTwo), pL2)
            , (ktmZeroN1, mkEqSym tyN1 (.mul (ktmNat 3) (w2_len (eval_3cnf_at cap u nilC))) pR) ]
            (.mul (ktmNat 3) (w2_len (eval_3cnf_at cap u nilC))))
     let pCons :=
       let rest := KTm.var 0; let ic := KTm.var 1; let cap := KTm.var 2; let u := KTm.var 3; let y := KTm.var 4
       let consIC := ktmCons tyIClause3 ic rest
       let c0 := _evalClause3 u (.snd ic)
       let c1 := _evalCon1 u y ic; let c2 := _evalCon2 u y ic; let c3 := _evalCon3 u y ic
       let rRed := arity_red_at cap u y rest
       let rEval := eval_3cnf_at cap u rest
       let l1 := ktmCons tyTwo c3 rRed
       let l2 := ktmCons tyTwo c2 l1
       let l3 := ktmCons tyTwo c1 l2
       .impI (.sub tyN1 tyN1 (.norm consIC) cap)
         (let pRestLe := mkSubTrans (.norm rest) (.norm consIC) cap
            (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 0)
          let pIH := KProof.impE (.hyp 1) pRestLe
          let pUnfRed := KProof.impE (.lemma idx_arity_red_at_cons [cap, u, y, ic, rest]) (.hyp 0)
          let pUnfEval := KProof.impE (.lemma idx_eval_3cnf_at_cons [cap, u, ic, rest]) (.hyp 0)
          let pLenRed1 := mkCong tyN1 (w2_len (.var 0)) (arity_red_at cap u y consIC) pUnfRed
          let pLenRed2 := KProof.lemma idx_w2_len_cons [c1, l2]
          let pLenRed3 := mkCong tyN1 (ktmSucc (.var 0)) (w2_len l2) (.lemma idx_w2_len_cons [c2, l1])
          let pLenRed4 := mkCong tyN1 (ktmSucc (ktmSucc (.var 0))) (w2_len l1) (.lemma idx_w2_len_cons [c3, rRed])
          let pStepArith := KProof.impE (.lemma lid_count_step_arith [w2_len rRed, w2_len rEval]) pIH
          let pLenEval1 := mkCong tyN1 (.mul (ktmNat 3) (w2_len (.var 0))) (eval_3cnf_at cap u consIC) pUnfEval
          let pLenEval2 := mkCong tyN1 (.mul (ktmNat 3) (.var 0)) (w2_len (ktmCons tyTwo c0 rEval))
            (.lemma idx_w2_len_cons [c0, rEval])
          let pR := mkEqTrans tyN1 (.mul (ktmNat 3) (w2_len (eval_3cnf_at cap u consIC))) pLenEval1 pLenEval2
          mkEqChain tyN1
            [ (w2_len (arity_red_at cap u y consIC), pLenRed1)
            , (w2_len l3, pLenRed2)
            , (ktmSucc (w2_len l2), pLenRed3)
            , (ktmSucc (ktmSucc (w2_len l1)), pLenRed4)
            , (ktmSucc (ktmSucc (ktmSucc (w2_len rRed))), pStepArith)
            , (.mul (ktmNat 3) (ktmSucc (w2_len rEval)), mkEqSym tyN1 (.mul (ktmNat 3) (w2_len (eval_3cnf_at cap u consIC))) pR) ]
            (.mul (ktmNat 3) (w2_len (eval_3cnf_at cap u consIC))))
     (mkListInd tyIClause3 (.var 3) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: arity_red_count
  let (st', idx_arity_red_count) := st.add [tyW2, tySuperAssign, tyCNF3]
    (.eq tyN1 (w2_len (arity_red (.var 0) (.var 1) (.var 2)))
              (.mul (ktmNat 3) (w2_len (eval_3cnf (.var 0) (.var 2)))))
    (let u := KTm.var 0; let y := KTm.var 1; let phi := KTm.var 2
     .impE (.lemma lid_arity_red_at_count [.norm phi, u, y, phi])
       ((mkSubReflOfTy tyN1 (.norm phi)).getD .topI))
  st := st'

  -- arity_red_at_complete : [cap, u, y, xs] |- |xs| <= cap -> count_ff (eval_3cnf_at cap u xs) = 0 -> super_consistent u y xs = tt -> count_ff (arity_red_at cap u y xs) = 0
  let (st', lid_arity_red_at_complete) := st.add [tyN1, tyW2, tySuperAssign, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 0))
      (.imp (.eq tyN1 (count_ff (eval_3cnf_at (.var 0) (.var 1) (.var 3))) ktmZeroN1)
        (.imp (.eq tyTwo (super_consistent (.var 1) (.var 2) (.var 3)) ktmTT)
              (.eq tyN1 (count_ff (arity_red_at (.var 0) (.var 1) (.var 2) (.var 3))) ktmZeroN1))))
    (let capS := KTm.var 1; let uS := KTm.var 2; let yS := KTm.var 3
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
       (.imp (.eq tyN1 (count_ff (eval_3cnf_at capS uS (.var 0))) ktmZeroN1)
         (.imp (.eq tyTwo (super_consistent uS yS (.var 0)) ktmTT)
               (.eq tyN1 (count_ff (arity_red_at capS uS yS (.var 0))) ktmZeroN1)))
     let pNil :=
       let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2
       let nilC := ktmNil tyIClause3
       mkImpChain
         [ .sub tyN1 tyN1 (.norm nilC) cap
         , .eq tyN1 (count_ff (eval_3cnf_at cap u nilC)) ktmZeroN1
         , .eq tyTwo (super_consistent u y nilC) ktmTT ]
         (mkEqTrans tyN1 (count_ff (arity_red_at cap u y nilC))
           (mkCong tyN1 (count_ff (.var 0)) (arity_red_at cap u y nilC) (.lemma idx_arity_red_at_nil [cap, u, y]))
           (.lemma idx_count_ff_nil []))
     let pCons :=
       let rest := KTm.var 0; let ic := KTm.var 1; let cap := KTm.var 2; let u := KTm.var 3; let y := KTm.var 4
       let consIC := ktmCons tyIClause3 ic rest
       let c0 := _evalClause3 u (.snd ic)
       let c1 := _evalCon1 u y ic; let c2 := _evalCon2 u y ic; let c3 := _evalCon3 u y ic
       let rEval := eval_3cnf_at cap u rest
       let rRed := arity_red_at cap u y rest
       let symEqTm := _sym8Eq (_sym8Nth y (.fst ic)) (_clauseTuple u (.snd ic))
       mkImpChain
         [ .sub tyN1 tyN1 (.norm consIC) cap
         , .eq tyN1 (count_ff (eval_3cnf_at cap u consIC)) ktmZeroN1
         , .eq tyTwo (super_consistent u y consIC) ktmTT ]
         -- Hyp 3 : IH, Hyp 2 : |consIC| <= cap, Hyp 1 : count_ff (eval consIC) = 0, Hyp 0 : super_consistent consIC = tt
         (let pRestLe := mkSubTrans (.norm rest) (.norm consIC) cap
            (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 2)
          let pUnfEval := KProof.impE (.lemma idx_eval_3cnf_at_cons [cap, u, ic, rest]) (.hyp 2)
          let pEvalCons0 := mkRewriteEqL tyN1 (count_ff (eval_3cnf_at cap u consIC))
            (count_ff (ktmCons tyTwo c0 rEval)) ktmZeroN1
            (mkCong tyN1 (count_ff (.var 0)) (eval_3cnf_at cap u consIC) pUnfEval) (.hyp 1)
          let pEvalSplit := KProof.impE (.lemma lid_count_ff_cons_eq_zero [c0, rEval]) pEvalCons0
          let pC0TT := KProof.andE1 pEvalSplit
          let pRestEval0 := KProof.andE2 pEvalSplit
          let pScCons := mkRewriteEqL tyTwo (super_consistent u y consIC)
            (_band symEqTm (super_consistent u y rest)) ktmTT
            (.lemma idx_super_consistent_cons [u, y, ic, rest]) (.hyp 0)
          let pScSplit := KProof.impE (.lemma lid_band_eq_tt [symEqTm, super_consistent u y rest]) pScCons
          let pSymTT := KProof.andE1 pScSplit
          let pRestScTT := KProof.andE2 pScSplit
          let pRestRed0 := mkImpApp (.hyp 3) [pRestLe, pRestEval0, pRestScTT]
          let pConsTT := mkImpApp (.lemma lid_clause_complete_local [u, y, ic]) [pC0TT, pSymTT]
          let pC1TT := KProof.andE1 pConsTT
          let pC2TT := KProof.andE1 (.andE2 pConsTT)
          let pC3TT := KProof.andE2 (.andE2 pConsTT)
          let pUnfRed := KProof.impE (.lemma idx_arity_red_at_cons [cap, u, y, ic, rest]) (.hyp 2)
          let p3TT := mkImpApp (.lemma lid_count_ff_3tt [c1, c2, c3, rRed]) [pC1TT, pC2TT, pC3TT, pRestRed0]
          mkEqTrans tyN1 (count_ff (arity_red_at cap u y consIC))
            (mkCong tyN1 (count_ff (.var 0)) (arity_red_at cap u y consIC) pUnfRed) p3TT)
     (mkListInd tyIClause3 (.var 3) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: arity_red_complete
  let (st', idx_arity_red_complete) := st.add [tyW2, tySuperAssign, tyCNF3]
    (.imp (.eq tyN1 (count_ff (eval_3cnf (.var 0) (.var 2))) ktmZeroN1)
      (.imp (.eq tyTwo (super_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
            (.eq tyN1 (count_ff (arity_red (.var 0) (.var 1) (.var 2))) ktmZeroN1)))
    (let u := KTm.var 0; let y := KTm.var 1; let phi := KTm.var 2
     .impE (.lemma lid_arity_red_at_complete [.norm phi, u, y, phi])
       ((mkSubReflOfTy tyN1 (.norm phi)).getD .topI))
  st := st'

  -- arity_red_at_unsat_le : [cap, u, y, xs] |- |xs| <= cap -> count_ff (eval_3cnf_at cap u xs) <= count_ff (arity_red_at cap u y xs)
  let (st', lid_arity_red_at_unsat_le) := st.add [tyN1, tyW2, tySuperAssign, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (.var 3)) (.var 0))
          (.sub tyN1 tyN1 (count_ff (eval_3cnf_at (.var 0) (.var 1) (.var 3)))
                          (count_ff (arity_red_at (.var 0) (.var 1) (.var 2) (.var 3)))))
    (let capS := KTm.var 1; let uS := KTm.var 2; let yS := KTm.var 3
     let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) capS)
       (.sub tyN1 tyN1 (count_ff (eval_3cnf_at capS uS (.var 0)))
                       (count_ff (arity_red_at capS uS yS (.var 0))))
     let pNil :=
       let cap := KTm.var 0; let u := KTm.var 1; let y := KTm.var 2
       let nilC := ktmNil tyIClause3
       .impI (.sub tyN1 tyN1 (.norm nilC) cap)
         (let pL := mkEqTrans tyN1 (count_ff (eval_3cnf_at cap u nilC))
            (mkCong tyN1 (count_ff (.var 0)) (eval_3cnf_at cap u nilC) (.lemma idx_eval_3cnf_at_nil [cap, u]))
            (.lemma idx_count_ff_nil [])
          let pR := mkEqTrans tyN1 (count_ff (arity_red_at cap u y nilC))
            (mkCong tyN1 (count_ff (.var 0)) (arity_red_at cap u y nilC) (.lemma idx_arity_red_at_nil [cap, u, y]))
            (.lemma idx_count_ff_nil [])
          let q1 := mkRewriteSubL tyN1 tyN1 ktmZeroN1 (count_ff (eval_3cnf_at cap u nilC)) ktmZeroN1
            (mkEqSym tyN1 (count_ff (eval_3cnf_at cap u nilC)) pL)
            ((mkSubReflOfTy tyN1 ktmZeroN1).getD .topI)
          mkRewriteSubR tyN1 tyN1 (count_ff (eval_3cnf_at cap u nilC)) ktmZeroN1 (count_ff (arity_red_at cap u y nilC))
            (mkEqSym tyN1 (count_ff (arity_red_at cap u y nilC)) pR) q1)
     let pCons :=
       let rest := KTm.var 0; let ic := KTm.var 1; let cap := KTm.var 2; let u := KTm.var 3; let y := KTm.var 4
       let consIC := ktmCons tyIClause3 ic rest
       let c0 := _evalClause3 u (.snd ic)
       let c1 := _evalCon1 u y ic; let c2 := _evalCon2 u y ic; let c3 := _evalCon3 u y ic
       let rEval := eval_3cnf_at cap u rest
       let rRed := arity_red_at cap u y rest
       let rhsCons := ktmCons tyTwo c1 (ktmCons tyTwo c2 (ktmCons tyTwo c3 rRed))
       .impI (.sub tyN1 tyN1 (.norm consIC) cap)
         (let pRestLe := mkSubTrans (.norm rest) (.norm consIC) cap
            (.lemma lid_norm_tail_le_cnf3 [ic, rest]) (.hyp 0)
          let pIH := KProof.impE (.hyp 1) pRestLe
          let pStep := KProof.impE (.lemma lid_clause_unsat_step [u, y, ic, rEval, rRed]) pIH
          let pUnfEval := mkCong tyN1 (count_ff (.var 0)) (eval_3cnf_at cap u consIC)
            (.impE (.lemma idx_eval_3cnf_at_cons [cap, u, ic, rest]) (.hyp 0))
          let pUnfRed := mkCong tyN1 (count_ff (.var 0)) (arity_red_at cap u y consIC)
            (.impE (.lemma idx_arity_red_at_cons [cap, u, y, ic, rest]) (.hyp 0))
          let q1 := mkRewriteSubL tyN1 tyN1 (count_ff (ktmCons tyTwo c0 rEval))
            (count_ff (eval_3cnf_at cap u consIC)) (count_ff rhsCons)
            (mkEqSym tyN1 (count_ff (eval_3cnf_at cap u consIC)) pUnfEval) pStep
          mkRewriteSubR tyN1 tyN1 (count_ff (eval_3cnf_at cap u consIC))
            (count_ff rhsCons) (count_ff (arity_red_at cap u y consIC))
            (mkEqSym tyN1 (count_ff (arity_red_at cap u y consIC)) pUnfRed) q1)
     (mkListInd tyIClause3 (.var 3) phi pNil pCons).getD .topI)
  st := st'

  -- EXPORTED: arity_red_unsat_le
  let (st', idx_arity_red_unsat_le) := st.add [tyW2, tySuperAssign, tyCNF3]
    (.sub tyN1 tyN1 (count_ff (eval_3cnf (.var 0) (.var 2)))
                    (count_ff (arity_red (.var 0) (.var 1) (.var 2))))
    (let u := KTm.var 0; let y := KTm.var 1; let phi := KTm.var 2
     .impE (.lemma lid_arity_red_at_unsat_le [.norm phi, u, y, phi])
       ((mkSubReflOfTy tyN1 (.norm phi)).getD .topI))
  st := st'

  -- EXPORTED: arity_red_gap_preserve
  let (st', idx_arity_red_gap_preserve) := st.add [tyN1, tyN1, tyW2, tySuperAssign, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_3cnf (.var 2) (.var 4))))
                          (.mul (.var 1) (count_ff (eval_3cnf (.var 2) (.var 4)))))
          (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (arity_red (.var 2) (.var 3) (.var 4))))
                          (.mul (.mul (ktmNat 3) (.var 1)) (count_ff (arity_red (.var 2) (.var 3) (.var 4))))))
    (let a := KTm.var 0; let b := KTm.var 1; let u := KTm.var 2; let y := KTm.var 3; let phi := KTm.var 4
     let l1 := w2_len (eval_3cnf u phi)
     let l2 := w2_len (arity_red u y phi)
     let f1 := count_ff (eval_3cnf u phi)
     let f2 := count_ff (arity_red u y phi)
     .impI (.sub tyN1 tyN1 (.mul a l1) (.mul b f1))
       (mkImpApp (.lemma lid_gap_arith [a, b, l1, l2, f1, f2])
         [ .lemma idx_arity_red_count [u, y, phi]
         , .lemma idx_arity_red_unsat_le [u, y, phi]
         , .hyp 0 ]))
  st := st'

  return {
    entries := st.entries
    idx_w2_len_nil := idx_w2_len_nil
    idx_w2_len_cons := idx_w2_len_cons
    idx_count_ff_nil := idx_count_ff_nil
    idx_count_ff_cons := idx_count_ff_cons
    idx_eval_3cnf_at_nil := idx_eval_3cnf_at_nil
    idx_eval_3cnf_at_cons := idx_eval_3cnf_at_cons
    idx_arity_red_at_nil := idx_arity_red_at_nil
    idx_arity_red_at_cons := idx_arity_red_at_cons
    idx_super_consistent_nil := idx_super_consistent_nil
    idx_super_consistent_cons := idx_super_consistent_cons
    idx_arity_red_count := idx_arity_red_count
    idx_arity_red_complete := idx_arity_red_complete
    idx_arity_red_unsat_le := idx_arity_red_unsat_le
    idx_arity_red_gap_preserve := idx_arity_red_gap_preserve
  }

private def builtMod : BuiltModule := buildAllEntries

private def firstFailingEntry (env : List EnvEntry) (idx : Nat) : List KThmEntry → Nat
  | [] => 999999
  | e :: es =>
      match checkEntry env e with
      | some item => firstFailingEntry (env ++ [item]) (idx + 1) es
      | none => idx

private theorem allEntries_diag : firstFailingEntry [] 0 builtMod.entries = 999999 := rfl

private theorem allEntries_valid : ModuleValid builtMod.entries :=
  checkModule_sound builtMod.entries rfl

private theorem moduleValid_get :
    ∀ (es : List KThmEntry) (k : Nat) (ctx : Ctx) (goal : KFm) (b : Footprint),
      ModuleValid es →
      (match es[k]? with
       | some e => e.ctx == ctx && e.budget == some b && kfmEqErased e.goal goal
       | none => false) = true →
      NDPrv b ctx [] goal
  | [], _, _, _, _, _, hget => by simp at hget
  | _ :: _, 0, ctx, goal, b, hmv, hget => by
      simp only [List.getElem?_cons_zero, Bool.and_eq_true, beq_iff_eq] at hget
      rcases hget with ⟨⟨hctx, hbud⟩, hgoal⟩
      subst hctx
      have h0 := hmv.1
      simp only [hbud] at h0
      exact NDPrv.erasedEq hgoal h0.2.2
  | _ :: es, k + 1, ctx, goal, b, hmv, hget =>
      moduleValid_get es k ctx goal b hmv.2 hget

-- ============================================================================
-- Exported Theorems (All in Footprint.muIPV)
-- ============================================================================

theorem w2_len_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  moduleValid_get builtMod.entries builtMod.idx_w2_len_nil
    [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)
    Footprint.muIPV allEntries_valid rfl

theorem w2_len_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  moduleValid_get builtMod.entries builtMod.idx_w2_len_cons
    [tyTwo, tyW2] (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))
    Footprint.muIPV allEntries_valid rfl

theorem count_ff_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1) :=
  moduleValid_get builtMod.entries builtMod.idx_count_ff_nil
    [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1)
    Footprint.muIPV allEntries_valid rfl

theorem count_ff_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
                (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1))))) :=
  moduleValid_get builtMod.entries builtMod.idx_count_ff_cons
    [tyTwo, tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
              (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1)))))
    Footprint.muIPV allEntries_valid rfl

theorem eval_3cnf_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyW2] []
      (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmNil tyIClause3)) (ktmNil tyTwo)) :=
  moduleValid_get builtMod.entries builtMod.idx_eval_3cnf_at_nil
    [tyN1, tyW2] (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmNil tyIClause3)) (ktmNil tyTwo))
    Footprint.muIPV allEntries_valid rfl

theorem eval_3cnf_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyW2, tyIClause3, tyCNF3] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyIClause3 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
                      (ktmCons tyTwo (_evalClause3 (.var 1) (.snd (.var 2)))
                                     (eval_3cnf_at (.var 0) (.var 1) (.var 3))))) :=
  moduleValid_get builtMod.entries builtMod.idx_eval_3cnf_at_cons
    [tyN1, tyW2, tyIClause3, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyIClause3 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
                    (ktmCons tyTwo (_evalClause3 (.var 1) (.snd (.var 2)))
                                   (eval_3cnf_at (.var 0) (.var 1) (.var 3)))))
    Footprint.muIPV allEntries_valid rfl

theorem arity_red_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyW2, tySuperAssign] []
      (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmNil tyIClause3)) (ktmNil tyTwo)) :=
  moduleValid_get builtMod.entries builtMod.idx_arity_red_at_nil
    [tyN1, tyW2, tySuperAssign]
    (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmNil tyIClause3)) (ktmNil tyTwo))
    Footprint.muIPV allEntries_valid rfl

theorem arity_red_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyW2, tySuperAssign, tyIClause3, tyCNF3] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyIClause3 (.var 3) (.var 4))) (.var 0))
            (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmCons tyIClause3 (.var 3) (.var 4)))
                      (ktmCons tyTwo (_evalCon1 (.var 1) (.var 2) (.var 3))
                        (ktmCons tyTwo (_evalCon2 (.var 1) (.var 2) (.var 3))
                          (ktmCons tyTwo (_evalCon3 (.var 1) (.var 2) (.var 3))
                            (arity_red_at (.var 0) (.var 1) (.var 2) (.var 4))))))) :=
  moduleValid_get builtMod.entries builtMod.idx_arity_red_at_cons
    [tyN1, tyW2, tySuperAssign, tyIClause3, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyIClause3 (.var 3) (.var 4))) (.var 0))
          (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmCons tyIClause3 (.var 3) (.var 4)))
                    (ktmCons tyTwo (_evalCon1 (.var 1) (.var 2) (.var 3))
                      (ktmCons tyTwo (_evalCon2 (.var 1) (.var 2) (.var 3))
                        (ktmCons tyTwo (_evalCon3 (.var 1) (.var 2) (.var 3))
                          (arity_red_at (.var 0) (.var 1) (.var 2) (.var 4)))))))
    Footprint.muIPV allEntries_valid rfl

theorem super_consistent_nil :
    NDPrv Footprint.muIPV [tyW2, tySuperAssign] []
      (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmNil tyIClause3)) ktmTT) :=
  moduleValid_get builtMod.entries builtMod.idx_super_consistent_nil
    [tyW2, tySuperAssign]
    (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmNil tyIClause3)) ktmTT)
    Footprint.muIPV allEntries_valid rfl

theorem super_consistent_cons :
    NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyIClause3, tyCNF3] []
      (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
                 (_band (_sym8Eq (_sym8Nth (.var 1) (.fst (.var 2))) (_clauseTuple (.var 0) (.snd (.var 2))))
                        (super_consistent (.var 0) (.var 1) (.var 3)))) :=
  moduleValid_get builtMod.entries builtMod.idx_super_consistent_cons
    [tyW2, tySuperAssign, tyIClause3, tyCNF3]
    (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmCons tyIClause3 (.var 2) (.var 3)))
               (_band (_sym8Eq (_sym8Nth (.var 1) (.fst (.var 2))) (_clauseTuple (.var 0) (.snd (.var 2))))
                      (super_consistent (.var 0) (.var 1) (.var 3))))
    Footprint.muIPV allEntries_valid rfl

theorem arity_red_count :
    NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyCNF3] []
      (.eq tyN1 (w2_len (arity_red (.var 0) (.var 1) (.var 2)))
                (.mul (ktmNat 3) (w2_len (eval_3cnf (.var 0) (.var 2))))) :=
  moduleValid_get builtMod.entries builtMod.idx_arity_red_count
    [tyW2, tySuperAssign, tyCNF3]
    (.eq tyN1 (w2_len (arity_red (.var 0) (.var 1) (.var 2)))
              (.mul (ktmNat 3) (w2_len (eval_3cnf (.var 0) (.var 2)))))
    Footprint.muIPV allEntries_valid rfl

theorem arity_red_complete :
    NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyCNF3] []
      (.imp (.eq tyN1 (count_ff (eval_3cnf (.var 0) (.var 2))) ktmZeroN1)
            (.imp (.eq tyTwo (super_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
                  (.eq tyN1 (count_ff (arity_red (.var 0) (.var 1) (.var 2))) ktmZeroN1))) :=
  moduleValid_get builtMod.entries builtMod.idx_arity_red_complete
    [tyW2, tySuperAssign, tyCNF3]
    (.imp (.eq tyN1 (count_ff (eval_3cnf (.var 0) (.var 2))) ktmZeroN1)
          (.imp (.eq tyTwo (super_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
                (.eq tyN1 (count_ff (arity_red (.var 0) (.var 1) (.var 2))) ktmZeroN1)))
    Footprint.muIPV allEntries_valid rfl

theorem arity_red_unsat_le :
    NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyCNF3] []
      (.sub tyN1 tyN1 (count_ff (eval_3cnf (.var 0) (.var 2)))
                      (count_ff (arity_red (.var 0) (.var 1) (.var 2)))) :=
  moduleValid_get builtMod.entries builtMod.idx_arity_red_unsat_le
    [tyW2, tySuperAssign, tyCNF3]
    (.sub tyN1 tyN1 (count_ff (eval_3cnf (.var 0) (.var 2)))
                    (count_ff (arity_red (.var 0) (.var 1) (.var 2))))
    Footprint.muIPV allEntries_valid rfl

theorem arity_red_gap_preserve :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyW2, tySuperAssign, tyCNF3] []
      (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_3cnf (.var 2) (.var 4))))
                            (.mul (.var 1) (count_ff (eval_3cnf (.var 2) (.var 4)))))
            (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (arity_red (.var 2) (.var 3) (.var 4))))
                            (.mul (.mul (ktmNat 3) (.var 1)) (count_ff (arity_red (.var 2) (.var 3) (.var 4)))))) :=
  moduleValid_get builtMod.entries builtMod.idx_arity_red_gap_preserve
    [tyN1, tyN1, tyW2, tySuperAssign, tyCNF3]
    (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_3cnf (.var 2) (.var 4))))
                          (.mul (.var 1) (count_ff (eval_3cnf (.var 2) (.var 4)))))
          (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (arity_red (.var 2) (.var 3) (.var 4))))
                          (.mul (.mul (ktmNat 3) (.var 1)) (count_ff (arity_red (.var 2) (.var 3) (.var 4))))))
    Footprint.muIPV allEntries_valid rfl
