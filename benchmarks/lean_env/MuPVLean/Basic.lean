/-
  MuPVLean.Basic: Canonical object-level term constructors, derived ND/KProof
  combinators (substructure reflexivity, Two case split, structural induction
  on N1/List/PureTree), and Section 3.3 BasicTheory lemmas in muIPV.
  All object-level lemmas are checked kernel-sound via `checkModule_sound` with
  zero axioms and zero `sorry`.
-/

import MuPVLean.Kernel

namespace MuPVLean

-- ============================================================================
-- Part 1: Canonical Multi-Sorted Term Constructors
-- ============================================================================

def ktmFF : KTm := .inl .one .one .unit
def ktmTT : KTm := .inr .one .one .unit

def ktmZeroN1 : KTm := .in_ fN1 (.inl .one tyN1 .unit)
def ktmSucc (n : KTm) : KTm := .in_ fN1 (.inr .one tyN1 n)

def ktmNat : Nat → KTm
  | 0     => ktmZeroN1
  | k + 1 => ktmSucc (ktmNat k)

def fW2 : Ty := fList tyTwo

def ktmNil (α : Ty) : KTm :=
  .in_ (fList α) (.inl .one (.prod α (tyList α)) .unit)

def ktmCons (α : Ty) (h t : KTm) : KTm :=
  .in_ (fList α) (.inr .one (.prod α (tyList α)) (.pair h t))

def ktmLeaf : KTm :=
  .in_ fPureTree (.inl .one (.prod tyPureTree tyPureTree) .unit)

def ktmNode (l r : KTm) : KTm :=
  .in_ fPureTree (.inr .one (.prod tyPureTree tyPureTree) (.pair l r))

-- ============================================================================
-- Part 2: Kernel Theorem Bridge and Direct ND Combinators
-- ============================================================================

theorem checkSingle_sound (e : KThmEntry) (b : Footprint)
    (hb : e.budget = some b) (hchk : checkModule [e] = true) :
    NDPrv b e.ctx [] e.goal := by
  have hm := checkModule_sound [e] hchk
  simp only [ModuleValid, hb] at hm
  exact hm.1.2.2

theorem ndInstArgs {fp : Footprint} {G1 G2 : Ctx} {phi : KFm}
    (args : List KTm)
    (hctx1 : wfCtx G1 = true)
    (hwf : checkKFm G1 phi = true)
    (hprv : NDPrv fp G1 [] phi)
    (hctx2 : wfCtx G2 = true)
    (hargs : checkKArgs G2 args G1 = true) :
    NDPrv fp G2 [] (kfmInstArgs args phi) :=
  ndSubstGen G1 G2 (listKtmSubst args) phi hctx1 hwf hprv hctx2
    (checkKArgs_sound G2 args G1 hargs)

theorem ndFromNil {fp : Footprint} {G : Ctx} (Delta : List KFm) {phi : KFm}
    (hprv : NDPrv fp G [] phi) : NDPrv fp G Delta phi :=
  NDPrv.weakHyp (fun _ h => False.elim (List.not_mem_nil h)) hprv

-- ============================================================================
-- Part 3: KProof Renaming and Metaprogramming Combinators
-- ============================================================================

def kaxiomRen (vf : Nat → Nat) : KAxiom → KAxiom
  | .d1Zero t => .d1Zero (ktmRen vf t)
  | .d1One t => .d1One (ktmRen vf t)
  | .d2Fst s t => .d2Fst (ktmRen vf s) (ktmRen vf t)
  | .d2Snd s t => .d2Snd (ktmRen vf s) (ktmRen vf t)
  | .d2Eta z => .d2Eta (ktmRen vf z)
  | .d3BetaL tau s u v => .d3BetaL tau (ktmRen vf s) (ktmRen (upRen vf) u) (ktmRen (upRen vf) v)
  | .d3BetaR sig t u v => .d3BetaR sig (ktmRen vf t) (ktmRen (upRen vf) u) (ktmRen (upRen vf) v)
  | .d3Disj x y => .d3Disj (ktmRen vf x) (ktmRen vf y)
  | .d3Exhaust z => .d3Exhaust (ktmRen vf z)
  | .d4Beta f v => .d4Beta f (ktmRen vf v)
  | .d4Eta u => .d4Eta (ktmRen vf u)
  | .d5Var alphas bs i v => .d5Var alphas (bs.map (ktmRen (upRen vf))) i (ktmRen vf v)
  | .d5One alphas bs => .d5One alphas (bs.map (ktmRen (upRen vf)))
  | .d5Prod g1 g2 alphas bs v1 v2 =>
      .d5Prod g1 g2 alphas (bs.map (ktmRen (upRen vf))) (ktmRen vf v1) (ktmRen vf v2)
  | .d5SumL g1 g2 alphas bs v1 =>
      .d5SumL g1 g2 alphas (bs.map (ktmRen (upRen vf))) (ktmRen vf v1)
  | .d5SumR g1 g2 alphas bs v2 =>
      .d5SumR g1 g2 alphas (bs.map (ktmRen (upRen vf))) (ktmRen vf v2)
  | .d5Mu h alphas bs v =>
      .d5Mu h alphas (bs.map (ktmRen (upRen vf))) (ktmRen vf v)
  | .s1 x => .s1 (ktmRen vf x)
  | .s2 x y1 y2 => .s2 (ktmRen vf x) (ktmRen vf y1) (ktmRen vf y2)
  | .s3L tau2 x y1 => .s3L tau2 (ktmRen vf x) (ktmRen vf y1)
  | .s3R tau1 x y2 => .s3R tau1 (ktmRen vf x) (ktmRen vf y2)
  | .s4 f x z => .s4 f (ktmRen vf x) (ktmRen vf z)
  | .s5Trans x y z => .s5Trans (ktmRen vf x) (ktmRen vf y) (ktmRen vf z)
  | .s5NormMono x y => .s5NormMono (ktmRen vf x) (ktmRen vf y)
  | .n1AddZero n => .n1AddZero (ktmRen vf n)
  | .n1AddSucc m n => .n1AddSucc (ktmRen vf m) (ktmRen vf n)
  | .n1MulZero n => .n1MulZero (ktmRen vf n)
  | .n1MulSucc m n => .n1MulSucc (ktmRen vf m) (ktmRen vf n)
  | .n2Unit => .n2Unit
  | .n2Pair x y => .n2Pair (ktmRen vf x) (ktmRen vf y)
  | .n2Inl sig2 x => .n2Inl sig2 (ktmRen vf x)
  | .n2Inr sig1 x => .n2Inr sig1 (ktmRen vf x)
  | .n2In f z => .n2In f (ktmRen vf z)
  | .i1 f sig v step b => .i1 f sig (ktmRen vf v) (ktmRen (upRen vf) step) (ktmRen vf b)
  | .subInd m t u phi => .subInd m t (ktmRen vf u) (kfmRen (upRen vf) phi)
  | .si2Ind i t u phi => .si2Ind i t (ktmRen vf u) (kfmRen (upRen vf) phi)
  | .isi2Ind i t u phi => .isi2Ind i t (ktmRen vf u) (kfmRen (upRen vf) phi)

def kproofRen (vf hf : Nat → Nat) : KProof → KProof
  | .ax a => .ax (kaxiomRen vf a)
  | .hyp idx => .hyp (hf idx)
  | .lemma lid args => .lemma lid (args.map (ktmRen vf))
  | .topI => .topI
  | .botE phi p0 => .botE (kfmRen vf phi) (kproofRen vf hf p0)
  | .andI p1 p2 => .andI (kproofRen vf hf p1) (kproofRen vf hf p2)
  | .andE1 p0 => .andE1 (kproofRen vf hf p0)
  | .andE2 p0 => .andE2 (kproofRen vf hf p0)
  | .orI1 p0 psi => .orI1 (kproofRen vf hf p0) (kfmRen vf psi)
  | .orI2 phi p0 => .orI2 (kfmRen vf phi) (kproofRen vf hf p0)
  | .orE por pl pr => .orE (kproofRen vf hf por) (kproofRen vf (upRen hf) pl) (kproofRen vf (upRen hf) pr)
  | .impI phi p0 => .impI (kfmRen vf phi) (kproofRen vf (upRen hf) p0)
  | .impE p1 p2 => .impE (kproofRen vf hf p1) (kproofRen vf hf p2)
  | .forallI sig p0 => .forallI sig (kproofRen (upRen vf) hf p0)
  | .forallE p0 t => .forallE (kproofRen vf hf p0) (ktmRen vf t)
  | .existsI sig phi t p0 => .existsI sig (kfmRen (upRen vf) phi) (ktmRen vf t) (kproofRen vf hf p0)
  | .existsE psi pex pbody => .existsE (kfmRen vf psi) (kproofRen vf hf pex) (kproofRen (upRen vf) (upRen hf) pbody)
  | .eqI t => .eqI (ktmRen vf t)
  | .eqE phi peq psub => .eqE (kfmRen (upRen vf) phi) (kproofRen vf hf peq) (kproofRen vf hf psub)
  | .lem phi => .lem (kfmRen vf phi)

def kproofShiftHyps (depth byN : Nat) (p : KProof) : KProof :=
  kproofRen id (fun h => if h < depth then h else h + byN) p

def kfmLift1 (phi : KFm) : KFm :=
  kfmRen (upRen Nat.succ) phi

def kfmLiftN (phi : KFm) : Nat → KFm
  | 0     => phi
  | k + 1 => kfmLift1 (kfmLiftN phi k)

def mkEqSym (sig : Ty) (s : KTm) (pEq : KProof) : KProof :=
  .eqE (.eq sig (.var 0) (ktmShift s)) pEq (.eqI s)

def mkEqTrans (sig : Ty) (s : KTm) (p1 p2 : KProof) : KProof :=
  .eqE (.eq sig (ktmShift s) (.var 0)) p2 p1

def mkCong (rho : Ty) (template s : KTm) (pEq : KProof) : KProof :=
  let lhs := ktmSubst0 s template
  .eqE (.eq rho (ktmShift lhs) template) pEq (.eqI lhs)

/--
  Derived sum elimination in `G, Delta`:
  `scrut` has type `.sum sig tau`.
  `motive` is well-formed in `(.sum sig tau) :: G`.
  `leftBranch` proves `kfmSubst0 (.inl sig tau (.var 0)) (kfmLift1 motive)` in `sig :: G, Delta.map kfmShift`.
  `rightBranch` proves `kfmSubst0 (.inr sig tau (.var 0)) (kfmLift1 motive)` in `tau :: G, Delta.map kfmShift`.
  Result proves `kfmSubst0 scrut motive` in `G, Delta`.
-/
def mkSumCases (sig tau : Ty) (scrut : KTm) (motive : KFm)
    (leftBranch rightBranch : KProof) : KProof :=
  let sumTy := Ty.sum sig tau
  let goal := kfmSubst0 scrut motive
  let motiveLifted := kfmLift1 motive
  let scrutShift := ktmShift scrut
  let pEqL := mkEqSym sumTy scrutShift (.andE2 (.hyp 0))
  let bodyL := .eqE motiveLifted pEqL (kproofShiftHyps 0 2 leftBranch)
  let caseL := .existsE goal (.hyp 0) bodyL
  let pEqR := mkEqSym sumTy scrutShift (.andE2 (.hyp 0))
  let bodyR := .eqE motiveLifted pEqR (kproofShiftHyps 0 2 rightBranch)
  let caseR := .existsE goal (.hyp 0) bodyR
  .orE (.ax (.d3Exhaust scrut)) caseL caseR

/--
  Derived boolean case split for `scrut : tyTwo` in `G, Delta`:
  `pFF` proves `kfmSubst0 ktmFF motive` in `G, Delta`.
  `pTT` proves `kfmSubst0 ktmTT motive` in `G, Delta`.
  Result proves `kfmSubst0 scrut motive` in `G, Delta`.
-/
def mkTwoCases (scrut : KTm) (motive : KFm) (pFF pTT : KProof) : KProof :=
  let motiveLifted := kfmLift1 motive
  let motiveOneL := kfmSubst0 (.inl .one .one (.var 0)) (kfmRen (upRen (· + 1)) motiveLifted)
  let pUnitEqVar := mkEqSym .one (.var 0) (.ax (.d1One (.var 0)))
  let leftBranch := .eqE motiveOneL pUnitEqVar (kproofRen (· + 1) id pFF)
  let motiveOneR := kfmSubst0 (.inr .one .one (.var 0)) (kfmRen (upRen (· + 1)) motiveLifted)
  let rightBranch := .eqE motiveOneR pUnitEqVar (kproofRen (· + 1) id pTT)
  mkSumCases .one .one scrut motive leftBranch rightBranch

/--
  Constructive `muIPV` proof of `x <=_{sig, sig} x` given `x`'s closed sort `sig`.
-/
def mkSubReflOfTy (sig : Ty) (tm : KTm) : Option KProof :=
  match sig with
  | .zero =>
      some (.botE (.sub .zero .zero tm tm) (.ax (.d1Zero tm)))
  | .one =>
      let heq := KProof.ax (.d1One tm)
      let s1 := KProof.ax (.s1 tm)
      let tmSubUnit := KProof.impE (.andE2 s1) heq
      let unitEqTm := mkEqSym .one tm heq
      some (.eqE (.sub .one .one (ktmShift tm) (.var 0)) unitEqTm tmSubUnit)
  | .sum s1 s2 =>
      let sumTy := Ty.sum s1 s2
      let motive := KFm.sub sumTy sumTy (.var 0) (.var 0)
      let inl0 := KTm.inl s1 s2 (.var 0)
      let s3l := KProof.ax (.s3L s2 inl0 (.var 0))
      let orL := KProof.orI1 (.eqI inl0) (.sub sumTy s1 inl0 (.var 0))
      let leftBr := KProof.impE (.andE2 s3l) orL
      let inr0 := KTm.inr s1 s2 (.var 0)
      let s3r := KProof.ax (.s3R s1 inr0 (.var 0))
      let orR := KProof.orI1 (.eqI inr0) (.sub sumTy s2 inr0 (.var 0))
      let rightBr := KProof.impE (.andE2 s3r) orR
      some (mkSumCases s1 s2 tm motive leftBr rightBr)
  | .prod s1 s2 =>
      let prodTy := Ty.prod s1 s2
      let fstTm := KTm.fst tm
      let sndTm := KTm.snd tm
      let p := KTm.pair fstTm sndTm
      let heta := KProof.ax (.d2Eta tm)
      let s2Ax := KProof.ax (.s2 p fstTm sndTm)
      let orEq := KProof.orI1
        (.orI1 (.eqI p) (.sub prodTy s1 p fstTm))
        (.sub prodTy s2 p sndTm)
      let hpSub := KProof.impE (.andE2 s2Ax) orEq
      let pEqTm := mkEqSym prodTy tm heta
      let motive := KFm.sub prodTy prodTy (.var 0) (.var 0)
      some (.eqE motive pEqTm hpSub)
  | .mu fBody =>
      let muTy := Ty.mu fBody
      let outTm := KTm.out tm
      let io := KTm.in_ fBody outTm
      let heta := KProof.ax (.d4Eta tm)
      let s4Ax := KProof.ax (.s4 fBody io outTm)
      let orEq := KProof.orI1 (.eqI io) (.sub muTy (unfoldMu fBody) io outTm)
      let hioSub := KProof.impE (.andE2 s4Ax) orEq
      let motive := KFm.sub muTy muTy (.var 0) (.var 0)
      some (.eqE motive heta hioSub)
  | .var _ => none

def mkSubRefl (G : Ctx) (tm : KTm) : Option KProof := do
  let sig ← inferKType G tm
  if isClosed sig then mkSubReflOfTy sig tm else none

def fmQuantCount : KFm → Nat
  | .bot | .top | .eq _ _ _ | .sub _ _ _ _ => 0
  | .and a b | .or a b | .imp a b => fmQuantCount a + fmQuantCount b
  | .forall_ _ b | .exists_ _ b => 1 + fmQuantCount b

private def findSigmaPosTierGo (phi : KFm) (k maxTier : Nat) : Option Nat :=
  if k > maxTier then none
  else if isSigmaPrecPos k phi then some k
  else findSigmaPosTierGo phi (k + 1) maxTier
termination_by maxTier + 1 - k

def selectConstructiveIndAx (tau : Ty) (u : KTm) (phi : KFm) : Option KAxiom :=
  if isDelta0 phi then
    some (.subInd .intuitionistic tau u phi)
  else
    let maxT := Nat.max (fmQuantCount phi) 8
    match findSigmaPosTierGo phi 1 maxT with
    | some i => some (.isi2Ind i tau u phi)
    | none   => none

/--
  Derived Peano induction on `N1`:
  Given `u : tyN1` in `G`, motive `phi` valid in `tyN1 :: G`,
  `pBase` proving `kfmSubst0 ktmZeroN1 phi` in `(G, Delta)`,
  and `pStepBody` proving `kfmSubst0 (ktmSucc (.var 0)) (kfmRen (upRen (· + 1)) phi)`
  in `(tyN1 :: G, phi :: Delta.map kfmShift)`.
-/
def mkN1Ind (u : KTm) (phi : KFm) (pBase pStepBody : KProof) : Option KProof := do
  let indAx ← selectConstructiveIndAx tyN1 u phi
  let unfN1 := unfoldMu fN1
  let outX := KTm.out (.var 0)
  let eqMotiveSum := KFm.imp (.eq unfN1 (ktmShift outX) (.var 0)) (kfmShift phi)
  let phiMotiveG2 := kfmLiftN phi 2

  -- Zero branch in `g2L = [.one, tyN1] ++ G`:
  let eqGuardL := KFm.eq unfN1 (.out (.var 1)) (.inl .one tyN1 (.var 0))
  let pBaseG2 := kproofRen (· + 2) (· + 3) pBase
  let zeroEqInl := mkEqSym tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0)))
    (mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) (.var 0) (.ax (.d1One (.var 0))))
  let inlEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) (.inl .one tyN1 (.var 0))
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0))
  let inlEqX := mkEqTrans tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) inlEqOut (.ax (.d4Eta (.var 1)))
  let zeroEqX := mkEqTrans tyN1 ktmZeroN1 zeroEqInl inlEqX
  let leftBody := KProof.eqE phiMotiveG2 zeroEqX pBaseG2
  let leftBranch := KProof.impI eqGuardL leftBody

  -- Succ branch in `g2R = [tyN1, tyN1] ++ G`:
  let eqGuardR := KFm.eq unfN1 (.out (.var 1)) (.inr .one tyN1 (.var 0))
  let yG2 := KTm.var 0
  let inrY := KTm.inr .one tyN1 yG2
  let s3rAx := KProof.ax (.s3R .one yG2 yG2)
  let ySubRefl ← mkSubReflOfTy tyN1 yG2
  let ySubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot ySubRefl)
  let ySubOut := KProof.eqE (.sub tyN1 unfN1 (ktmShift yG2) (.var 0))
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0)) ySubInr
  let ihInstY := KProof.impE (.forallE (.hyp 1) yG2) ySubOut
  let phiYG2r := kfmRen (fun i => if i == 0 then 0 else i + 1) phi
  let pStepG2r := kproofRen (fun i => if i == 0 then 0 else i + 1) (fun h => if h == 0 then 0 else h + 3) pStepBody
  let phiSuccY := KProof.impE (.impI phiYG2r pStepG2r) ihInstY
  let inrEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) inrY
    (mkEqSym unfN1 (.out (.var 1)) (.hyp 0))
  let succEqX := mkEqTrans tyN1 (ktmSucc yG2) inrEqOut (.ax (.d4Eta (.var 1)))
  let rightBody := KProof.eqE phiMotiveG2 succEqX phiSuccY
  let rightBranch := KProof.impI eqGuardR rightBody

  let casesPrf := mkSumCases .one tyN1 outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := KProof.impE casesPrf (.eqI outX)
  let ihFm := indHypAnte .intuitionistic tyN1 phi
  let bndFm := KFm.sub tyN1 tyN1 (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI tyN1 (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax indAx) stepPrf
  let subReflU ← mkSubReflOfTy tyN1 u
  some (.impE (.forallE allSubPhi u) subReflU)

/--
  Derived list induction on `tyList elemTy` (with `elemTy` closed):
  `pNil` proves `kfmSubst0 (ktmNil elemTy) phi` in `(G, Delta)`.
  `pConsBody` proves `kfmSubst0 (ktmCons elemTy (.var 1) (.var 0)) (kfmRen (upRen (· + 2)) phi)`
  in `(tyList elemTy :: elemTy :: G, kfmRen (fun i => if i == 0 then 0 else i + 1) phi :: Delta.map (kfmRen (· + 2)))`.
  Note: Var(0) is tail `t`, Var(1) is head `h`, Hyp(0) is IH `phi[t]`.
-/
def mkListInd (elemTy : Ty) (u : KTm) (phi : KFm) (pNil pConsBody : KProof) : Option KProof := do
  if !isClosed elemTy then none
  let listTy := tyList elemTy
  let indAx ← selectConstructiveIndAx listTy u phi
  let nilTm := ktmNil elemTy
  let fLst := fList elemTy
  let unfLst := unfoldMu fLst
  let prodHL := Ty.prod elemTy listTy
  let outX := KTm.out (.var 0)
  let eqMotiveSum := KFm.imp (.eq unfLst (ktmShift outX) (.var 0)) (kfmShift phi)
  let phiMotiveG2 := kfmLiftN phi 2

  -- Nil branch in `[.one, listTy] ++ G`:
  let eqGuardL := KFm.eq unfLst (.out (.var 1)) (.inl .one prodHL (.var 0))
  let pNilG2 := kproofRen (· + 2) (· + 3) pNil
  let nilEqInl := mkEqSym listTy (.in_ fLst (.inl .one prodHL (.var 0)))
    (mkCong listTy (.in_ fLst (.inl .one prodHL (.var 0))) (.var 0) (.ax (.d1One (.var 0))))
  let inlEqOut := mkCong listTy (.in_ fLst (.var 0)) (.inl .one prodHL (.var 0))
    (mkEqSym unfLst (.out (.var 1)) (.hyp 0))
  let inlEqX := mkEqTrans listTy (.in_ fLst (.inl .one prodHL (.var 0))) inlEqOut (.ax (.d4Eta (.var 1)))
  let nilEqX := mkEqTrans listTy nilTm nilEqInl inlEqX
  let leftBody := KProof.eqE phiMotiveG2 nilEqX pNilG2
  let leftBranch := KProof.impI eqGuardL leftBody

  -- Cons branch in `[prodHL, listTy] ++ G`:
  let pG2 := KTm.var 0
  let hG2 := KTm.fst pG2
  let tG2 := KTm.snd pG2
  let pairHT := KTm.pair hG2 tG2
  let inrP := KTm.inr .one prodHL pG2
  let eqGuardR := KFm.eq unfLst (.out (.var 1)) inrP

  let s2Ax := KProof.ax (.s2 tG2 hG2 tG2)
  let tRefl ← mkSubReflOfTy listTy tG2
  let tSubPair := KProof.impE (.andE2 s2Ax)
    (.orI2 (.or .bot (.sub listTy elemTy tG2 hG2)) tRefl)
  let etaPSym := mkEqSym prodHL pG2 (.ax (.d2Eta pG2))
  let tSubP := KProof.eqE (.sub listTy prodHL (ktmShift tG2) (.var 0)) etaPSym tSubPair
  let s3rAx := KProof.ax (.s3R .one pG2 pG2)
  let pRefl ← mkSubReflOfTy prodHL pG2
  let pSubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot pRefl)
  let pSubOut := KProof.eqE (.sub prodHL unfLst (ktmShift pG2) (.var 0))
    (mkEqSym unfLst (.out (.var 1)) (.hyp 0)) pSubInr
  let tSubOut := KProof.impE (.ax (.s5Trans tG2 pG2 (.out (.var 1)))) (.andI tSubP pSubOut)
  let ihInstT := KProof.impE (.forallE (.hyp 1) tG2) tSubOut

  let phiT := kfmRen (fun i => if i == 0 then 0 else i + 3) phi
  let pConsG2r := kproofRen (fun i => if i < 2 then i else i + 2) (fun h => if h == 0 then 0 else h + 3) pConsBody
  let stepClosed := KProof.forallI elemTy (.forallI listTy (.impI phiT pConsG2r))
  let stepHT := KProof.forallE (.forallE stepClosed hG2) tG2
  let phiConsHT := KProof.impE stepHT ihInstT

  let consHT := ktmCons elemTy hG2 tG2
  let consEqInrP := mkCong listTy (.in_ fLst (.inr .one prodHL (.var 0))) pairHT etaPSym
  let inrPEqOut := mkCong listTy (.in_ fLst (.var 0)) inrP
    (mkEqSym unfLst (.out (.var 1)) (.hyp 0))
  let inrPEqX := mkEqTrans listTy (.in_ fLst inrP) inrPEqOut (.ax (.d4Eta (.var 1)))
  let consEqX := mkEqTrans listTy consHT consEqInrP inrPEqX
  let rightBody := KProof.eqE phiMotiveG2 consEqX phiConsHT
  let rightBranch := KProof.impI eqGuardR rightBody

  let casesPrf := mkSumCases .one prodHL outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := KProof.impE casesPrf (.eqI outX)
  let ihFm := indHypAnte .intuitionistic listTy phi
  let bndFm := KFm.sub listTy listTy (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI listTy (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax indAx) stepPrf
  let subReflU ← mkSubReflOfTy listTy u
  some (.impE (.forallE allSubPhi u) subReflU)

/--
  Derived binary tree induction on `tyPureTree`:
  `pLeaf` proves `kfmSubst0 ktmLeaf phi` in `(G, Delta)`.
  `pNodeBody` proves `kfmSubst0 (ktmNode (.var 1) (.var 0)) (kfmRen (upRen (· + 2)) phi)` in
  `(tyPureTree :: tyPureTree :: G, phi_r :: phi_l :: Delta.map (kfmRen (· + 2)))`
  where Var(1) = `l`, Var(0) = `r`, Hyp(1) = `phi[l]`, Hyp(0) = `phi[r]`.
-/
def mkPureTreeInd (u : KTm) (phi : KFm) (pLeaf pNodeBody : KProof) : Option KProof := do
  let pt := tyPureTree
  let indAx ← selectConstructiveIndAx pt u phi
  let fPt := fPureTree
  let unfPt := unfoldMu fPt
  let prodPt := Ty.prod pt pt
  let outX := KTm.out (.var 0)
  let eqMotiveSum := KFm.imp (.eq unfPt (ktmShift outX) (.var 0)) (kfmShift phi)
  let phiMotiveG2 := kfmLiftN phi 2

  -- Leaf branch in `[.one, pt] ++ G`:
  let eqGuardL := KFm.eq unfPt (.out (.var 1)) (.inl .one prodPt (.var 0))
  let pLeafG2 := kproofRen (· + 2) (· + 3) pLeaf
  let leafEqInl := mkEqSym pt (.in_ fPt (.inl .one prodPt (.var 0)))
    (mkCong pt (.in_ fPt (.inl .one prodPt (.var 0))) (.var 0) (.ax (.d1One (.var 0))))
  let inlEqOut := mkCong pt (.in_ fPt (.var 0)) (.inl .one prodPt (.var 0))
    (mkEqSym unfPt (.out (.var 1)) (.hyp 0))
  let inlEqX := mkEqTrans pt (.in_ fPt (.inl .one prodPt (.var 0))) inlEqOut (.ax (.d4Eta (.var 1)))
  let leafEqX := mkEqTrans pt ktmLeaf leafEqInl inlEqX
  let leftBody := KProof.eqE phiMotiveG2 leafEqX pLeafG2
  let leftBranch := KProof.impI eqGuardL leftBody

  -- Node branch in `[prodPt, pt] ++ G`:
  let pG2 := KTm.var 0
  let lG2 := KTm.fst pG2
  let rG2 := KTm.snd pG2
  let pairLR := KTm.pair lG2 rG2
  let inrP := KTm.inr .one prodPt pG2
  let eqGuardR := KFm.eq unfPt (.out (.var 1)) inrP

  let etaPSym := mkEqSym prodPt pG2 (.ax (.d2Eta pG2))
  let s3rAx := KProof.ax (.s3R .one pG2 pG2)
  let pRefl ← mkSubReflOfTy prodPt pG2
  let pSubInr := KProof.impE (.andE2 s3rAx) (.orI2 .bot pRefl)
  let pSubOut := KProof.eqE (.sub prodPt unfPt (ktmShift pG2) (.var 0))
    (mkEqSym unfPt (.out (.var 1)) (.hyp 0)) pSubInr

  let s2L := KProof.ax (.s2 lG2 lG2 rG2)
  let lRefl ← mkSubReflOfTy pt lG2
  let lSubPair := KProof.impE (.andE2 s2L)
    (.orI1 (.orI2 .bot lRefl) (.sub pt pt lG2 rG2))
  let lSubP := KProof.eqE (.sub pt prodPt (ktmShift lG2) (.var 0)) etaPSym lSubPair
  let lSubOut := KProof.impE (.ax (.s5Trans lG2 pG2 (.out (.var 1)))) (.andI lSubP pSubOut)

  let s2R := KProof.ax (.s2 rG2 lG2 rG2)
  let rRefl ← mkSubReflOfTy pt rG2
  let rSubPair := KProof.impE (.andE2 s2R)
    (.orI2 (.or .bot (.sub pt pt rG2 lG2)) rRefl)
  let rSubP := KProof.eqE (.sub pt prodPt (ktmShift rG2) (.var 0)) etaPSym rSubPair
  let rSubOut := KProof.impE (.ax (.s5Trans rG2 pG2 (.out (.var 1)))) (.andI rSubP pSubOut)

  let ihInstL := KProof.impE (.forallE (.hyp 1) lG2) lSubOut
  let ihInstR := KProof.impE (.forallE (.hyp 1) rG2) rSubOut

  let phiL := kfmRen (fun i => if i == 0 then 1 else i + 3) phi
  let phiR := kfmRen (fun i => if i == 0 then 0 else i + 3) phi
  let pNodeG2r := kproofRen (fun i => if i < 2 then i else i + 2) (fun h => if h < 2 then h else h + 3) pNodeBody
  let stepClosed := KProof.forallI pt (.forallI pt (.impI phiL (.impI phiR pNodeG2r)))
  let stepLR := KProof.forallE (.forallE stepClosed lG2) rG2
  let phiNodeLR := KProof.impE (.impE stepLR ihInstL) ihInstR

  let nodeLR := ktmNode lG2 rG2
  let nodeEqInrP := mkCong pt (.in_ fPt (.inr .one prodPt (.var 0))) pairLR etaPSym
  let inrPEqOut := mkCong pt (.in_ fPt (.var 0)) inrP
    (mkEqSym unfPt (.out (.var 1)) (.hyp 0))
  let inrPEqX := mkEqTrans pt (.in_ fPt inrP) inrPEqOut (.ax (.d4Eta (.var 1)))
  let nodeEqX := mkEqTrans pt nodeLR nodeEqInrP inrPEqX
  let rightBody := KProof.eqE phiMotiveG2 nodeEqX phiNodeLR
  let rightBranch := KProof.impI eqGuardR rightBody

  let casesPrf := mkSumCases .one prodPt outX eqMotiveSum leftBranch rightBranch
  let phiInG1 := KProof.impE casesPrf (.eqI outX)
  let ihFm := indHypAnte .intuitionistic pt phi
  let bndFm := KFm.sub pt pt (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI pt (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax indAx) stepPrf
  let subReflU ← mkSubReflOfTy pt u
  some (.impE (.forallE allSubPhi u) subReflU)

-- ============================================================================
-- Part 4: Section 3.3 BasicTheory Object-Level Lemmas (All Verified in muIPV)
-- ============================================================================

private def entryAddZeroR : KThmEntry where
  ctx := [tyN1]
  goal := .eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  budget := some Footprint.muIPV
  proof := .ax (.n1AddZero (.var 0))
  -- Wait: N1AddZero gives (0 + n = n), whereas (n + 0 = n) needs N1 induction!

private def mkEntryAddZeroR : KThmEntry :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let pBase := KProof.ax (.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc : KProof :=
    let axStep := KProof.ax (.n1AddSucc k ktmZeroN1) -- succ(k) + 0 = succ(k + 0)
    let congSucc := mkCong tyN1 (ktmSucc (.var 0)) (.add k ktmZeroN1) (.hyp 0) -- succ(k + 0) = succ(k)
    mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1) axStep congSucc
  let prf := (mkN1Ind m phi pBase pSucc).getD .topI
  { ctx := [tyN1], goal := kfmSubst0 m phi, budget := some Footprint.muIPV, proof := prf }

theorem n1_add_zero_r :
    NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)) :=
  checkSingle_sound mkEntryAddZeroR Footprint.muIPV rfl rfl

private def mkEntryAddSuccR : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  -- Induction on m (index 0) with n (index 1) free -> phi in [m:N1, m_outer:N1, n_outer:N1]:
  -- goal in [m:N1, n:N1] is m + succ(n) = succ(m + n)
  let nShifted := KTm.var 2 -- n shifted inside induction variable binder
  let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc nShifted)) (ktmSucc (.add (.var 0) nShifted))
  let pBase : KProof :=
    -- In [m_outer:N1, n_outer:N1]: prove 0 + succ(n) = succ(0 + n)
    let p1 := KProof.ax (.n1AddZero (ktmSucc (.var 1))) -- 0 + succ(n) = succ(n)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.var 1)
      (mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (.ax (.n1AddZero (.var 1)))) -- succ(n) = succ(0 + n)
    mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc (.var 1))) p1 p2
  let k := KTm.var 0
  let nInStep := KTm.var 2
  let pSucc : KProof :=
    -- In [k:N1, m_outer:N1, n_outer:N1], hyp 0 : k + succ(n) = succ(k + n)
    let p1 := KProof.ax (.n1AddSucc k (ktmSucc nInStep)) -- succ(k) + succ(n) = succ(k + succ(n))
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k (ktmSucc nInStep)) (.hyp 0) -- succ(k + succ(n)) = succ(succ(k + n))
    let p3 := mkCong tyN1 (ktmSucc (.var 0)) (ktmSucc (.add k nInStep))
      (mkEqSym tyN1 (.add (ktmSucc k) nInStep) (.ax (.n1AddSucc k nInStep))) -- succ(succ(k+n)) = succ(succ(k)+n)
    mkEqTrans tyN1 (.add (ktmSucc k) (ktmSucc nInStep)) p1 (mkEqTrans tyN1 (ktmSucc (.add k (ktmSucc nInStep))) p2 p3)
  let prf := (mkN1Ind m phi pBase pSucc).getD .topI
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n))
  , budget := some Footprint.muIPV
  , proof := prf }

theorem n1_add_succ_r :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1 (.add (.var 0) (ktmSucc (.var 1))) (ktmSucc (.add (.var 0) (.var 1)))) :=
  checkSingle_sound mkEntryAddSuccR Footprint.muIPV rfl rfl

private def mkEntryAddComm : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nShifted := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) nShifted) (.add nShifted (.var 0))
  let pBase : KProof :=
    let p1 := KProof.ax (.n1AddZero (.var 1)) -- 0 + n = n
    let p2 := mkEqSym tyN1 (.add (.var 1) ktmZeroN1) (.lemma 0 [.var 1]) -- n = n + 0
    mkEqTrans tyN1 (.add ktmZeroN1 (.var 1)) p1 p2
  let k := KTm.var 0
  let nInStep := KTm.var 2
  let pSucc : KProof :=
    let p1 := KProof.ax (.n1AddSucc k nInStep) -- succ(k) + n = succ(k + n)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k nInStep) (.hyp 0) -- succ(k + n) = succ(n + k)
    let p3 := mkEqSym tyN1 (.add nInStep (ktmSucc k)) (.lemma 1 [nInStep, k]) -- succ(n + k) = n + succ(k)
    mkEqTrans tyN1 (.add (ktmSucc k) nInStep) p1 (mkEqTrans tyN1 (ktmSucc (.add k nInStep)) p2 p3)
  let prf := (mkN1Ind m phi pBase pSucc).getD .topI
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m n) (.add n m)
  , budget := some Footprint.muIPV
  , proof := prf }

theorem n1_add_comm :
    NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq tyN1 (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))) := by
  have hm := checkModule_sound [mkEntryAddZeroR, mkEntryAddSuccR, mkEntryAddComm] rfl
  exact hm.2.2.1.2.2

private def mkEntryLeSucc : KThmEntry :=
  let x := KTm.var 0
  let s3r := KProof.ax (.s3R .one x x)
  let xRefl := (mkSubReflOfTy tyN1 x).getD .topI
  let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot xRefl)
  let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
  let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
  { ctx := [tyN1], goal := .sub tyN1 tyN1 x (ktmSucc x), budget := some Footprint.muIPV, proof := prf }

theorem n1_le_succ :
    NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0))) :=
  checkSingle_sound mkEntryLeSucc Footprint.muIPV rfl rfl

private def mkEntryLeZero : KThmEntry :=
  let n := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
  let k := KTm.var 0
  let pSucc : KProof :=
    let s3r := KProof.ax (.s3R .one k k)
    let kRefl := (mkSubReflOfTy tyN1 k).getD .topI
    let kSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot kRefl)
    let s4 := KProof.ax (.s4 fN1 k (.inr .one tyN1 k))
    let kLeSucc := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 k (ktmSucc k)) kSubInr)
    .impE (.ax (.s5Trans ktmZeroN1 k (ktmSucc k))) (.andI (.hyp 0) kLeSucc)
  let prf := (mkN1Ind n phi pBase pSucc).getD .topI
  { ctx := [tyN1], goal := phi, budget := some Footprint.muIPV, proof := prf }

theorem n1_le_zero :
    NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 ktmZeroN1 (.var 0)) :=
  checkSingle_sound mkEntryLeZero Footprint.muIPV rfl rfl

private def mkEntryLeTrans : KThmEntry :=
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.and (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (.var 1) (.var 2)))
                 (.sub tyN1 tyN1 (.var 0) (.var 2))
  , budget := some Footprint.muIPV
  , proof := .ax (.s5Trans (.var 0) (.var 1) (.var 2)) }

theorem n1_le_trans :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp (.and (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (.var 1) (.var 2)))
            (.sub tyN1 tyN1 (.var 0) (.var 2))) :=
  checkSingle_sound mkEntryLeTrans Footprint.muIPV rfl rfl

private def mkEntrySuccLeMono : KThmEntry :=
  -- Goal in [n:N1, m:N1]: m <= n -> succ(m) <= succ(n), proved by N1 ind on n (Var 0), then swapped.
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 2)) (ktmSucc (.var 0)))
  let pBase : KProof :=
    let m0 := KTm.var 1
    let s4 := KProof.ax (.s4 fN1 m0 (.inl .one tyN1 .unit))
    let hMSubInlOr := KProof.impE (.andE1 s4) (.hyp 0) -- (m0 = 0) \/ (m0 <= inl(unit))
    let refl0 := (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1)).getD .topI
    let eqCase := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1))
      (mkEqSym tyN1 m0 (.hyp 0)) refl0
    let hS3L := KProof.ax (.s3L tyN1 m0 .unit)
    let hS1 := KProof.ax (.s1 m0)
    let goalBase := KFm.sub tyN1 tyN1 (ktmSucc m0) (ktmSucc ktmZeroN1)
    let hBotOrSub1 := KProof.impE (.andE1 hS3L) (.hyp 0)
    let br1 := KProof.botE goalBase (.hyp 0)
    let br2 := KProof.botE goalBase (KProof.impE (.andE1 hS1) (.hyp 0))
    let subCase := KProof.orE hBotOrSub1 br1 br2
    .impI (.sub tyN1 tyN1 m0 ktmZeroN1) (.orE hMSubInlOr eqCase subCase)
  let pSucc : KProof :=
    let k := KTm.var 0
    let mS := KTm.var 2
    let goalS := KFm.sub tyN1 tyN1 (ktmSucc mS) (ktmSucc (ktmSucc k))
    let s4 := KProof.ax (.s4 fN1 mS (.inr .one tyN1 k))
    let hOr := KProof.impE (.andE1 s4) (.hyp 0) -- (m = succ(k)) \/ (m <= inr(k))
    let reflSucc := (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc k))).getD .topI
    let brEq := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k))))
      (mkEqSym tyN1 mS (.hyp 0)) reflSucc
    let s3r := KProof.ax (.s3R .one mS k)
    let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0) -- Bot \/ (m <= k)
    let brBot := KProof.botE goalS (.hyp 0)
    let succKLeSuccSuccK :=
      let s3 := KProof.ax (.s3R .one (ktmSucc k) (ktmSucc k))
      let rfl := (mkSubReflOfTy tyN1 (ktmSucc k)).getD .topI
      let subInr := KProof.impE (.andE2 s3) (.orI2 .bot rfl)
      let s4s := KProof.ax (.s4 fN1 (ktmSucc k) (.inr .one tyN1 (ktmSucc k)))
      .impE (.andE2 s4s) (.orI2 (.eq tyN1 (ktmSucc k) (ktmSucc (ktmSucc k))) subInr)
    let brSub := KProof.impE (.ax (.s5Trans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))))
      (.andI (.impE (.hyp 3) (.hyp 0)) succKLeSuccSuccK)
    let brSum := KProof.orE hOr2 brBot brSub
    .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq brSum)
  let prfSwapped := (mkN1Ind (.var 0) phi pBase pSucc).getD .topI
  let swappedGoal := KFm.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  { ctx := [tyN1, tyN1], goal := swappedGoal, budget := some Footprint.muIPV, proof := prfSwapped }

private def mkEntrySuccLeMonoFinal : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
  , budget := some Footprint.muIPV
  , proof := .lemma 0 [.var 1, .var 0] }

theorem n1_succ_le_mono :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp (.sub tyN1 tyN1 (.var 0) (.var 1))
            (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))) := by
  have hm := checkModule_sound [mkEntrySuccLeMono, mkEntrySuccLeMonoFinal] rfl
  exact hm.2.1.2.2

end MuPVLean
