import MuPVLean
open MuPVLean

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

-- ============================================================================
-- Part 1: Fixed Object-Level Types & Macros Matching Specification
-- ============================================================================

private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
private def _beq  (a b : KTm) : KTm := .case a (ktmShift (_bnot b)) (ktmShift b)

private def _listHead (_elt : Ty) (dflt xs : KTm) : KTm :=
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

private def tySym4 : Ty := .prod tyTwo tyTwo
private def tyWH4 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def tyAssign4 : Ty := tyList tySym4
private def tyProofWH : Ty := tyList tyWH4
private def tyCon2_4 : Ty := .prod (.prod tyN1 tyN1) tySym4
private def tyCSP2_4 : Ty := tyList tyCon2_4

private def _sym4Nth (u idx : KTm) : KTm := _listNth tySym4 (.pair ktmFF ktmFF) u idx
private def _wh4Nth (p idx : KTm) : KTm := _listNth tyWH4 (.pair (.pair ktmFF ktmFF) (.pair ktmFF ktmFF)) p idx
private def _whEncode (a : KTm) : KTm := .pair (.pair ktmFF (.snd a)) (.pair (.fst a) (_bxor (.fst a) (.snd a)))
private def _whDecode (t : KTm) : KTm := .pair (.fst (.snd t)) (.snd (.fst t))
private def _whIsLinear (t : KTm) : KTm :=
  _band (_beq (.fst (.fst t)) ktmFF) (_beq (_bxor (.fst (.snd t)) (.snd (.fst t))) (.snd (.snd t)))
private def _wh4Eq (a b : KTm) : KTm :=
  _band (_band (_beq (.fst (.fst a)) (.fst (.fst b))) (_beq (.snd (.fst a)) (.snd (.fst b))))
        (_band (_beq (.fst (.snd a)) (.fst (.snd b))) (_beq (.snd (.snd a)) (.snd (.snd b))))
private def _evalCon2_4Vals (a b d : KTm) : KTm :=
  _band (_beq (_bxor (.fst a) (.fst b)) (.fst d)) (_beq (_bxor (.snd a) (.snd b)) (.snd d))
private def _chkBLR0I (p c : KTm) : KTm := _beq (.fst (.fst (_wh4Nth p (.fst (.fst c))))) ktmFF
private def _chkBLR1I (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.fst (.fst c))))) (.snd (.fst (_wh4Nth p (.fst (.fst c)))))) (.snd (.snd (_wh4Nth p (.fst (.fst c)))))
private def _chkBLR0J (p c : KTm) : KTm := _beq (.fst (.fst (_wh4Nth p (.snd (.fst c))))) ktmFF
private def _chkBLR1J (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.snd (.fst c))))) (.snd (.fst (_wh4Nth p (.snd (.fst c)))))) (.snd (.snd (_wh4Nth p (.snd (.fst c)))))
private def _chkXorE1 (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.fst (.fst c))))) (.fst (.snd (_wh4Nth p (.snd (.fst c)))))) (.fst (.snd c))
private def _chkXorE12 (p c : KTm) : KTm :=
  _beq (_bxor (.snd (.snd (_wh4Nth p (.fst (.fst c))))) (.snd (.snd (_wh4Nth p (.snd (.fst c)))))) (_bxor (.fst (.snd c)) (.snd (.snd c)))

def eval_2csp4_at (cap u phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo
        (_evalCon2_4Vals (_sym4Nth (ktmShift (ktmShift u)) (.fst (.fst (.fst (.var 0)))))
                         (_sym4Nth (ktmShift (ktmShift u)) (.snd (.fst (.fst (.var 0)))))
                         (.snd (.fst (.var 0))))
        (.snd (.var 0))))
    cap
def eval_2csp4 (u phi : KTm) : KTm := eval_2csp4_at (.norm phi) u phi

def eval_2csp4_dec_at (cap p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo
        (_evalCon2_4Vals (_whDecode (_wh4Nth (ktmShift (ktmShift p)) (.fst (.fst (.fst (.var 0))))))
                         (_whDecode (_wh4Nth (ktmShift (ktmShift p)) (.snd (.fst (.fst (.var 0))))))
                         (.snd (.fst (.var 0))))
        (.snd (.var 0))))
    cap
def eval_2csp4_dec (p phi : KTm) : KTm := eval_2csp4_dec_at (.norm phi) p phi

def alpha_red_at (cap p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_chkBLR0I (ktmShift (ktmShift p)) (.fst (.var 0)))
        (ktmCons tyTwo (_chkBLR1I (ktmShift (ktmShift p)) (.fst (.var 0)))
          (ktmCons tyTwo (_chkBLR0J (ktmShift (ktmShift p)) (.fst (.var 0)))
            (ktmCons tyTwo (_chkBLR1J (ktmShift (ktmShift p)) (.fst (.var 0)))
              (ktmCons tyTwo (_chkXorE1 (ktmShift (ktmShift p)) (.fst (.var 0)))
                (ktmCons tyTwo (_chkXorE12 (ktmShift (ktmShift p)) (.fst (.var 0)))
                  (.snd (.var 0)))))))))
    cap
def alpha_red (p phi : KTm) : KTm := alpha_red_at (.add (.norm phi) (.norm phi)) p phi

def wh_consistent (u p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyTwo phi
    (.case (.var 0) ktmTT
      (_band
        (_band (_wh4Eq (_wh4Nth (ktmShift (ktmShift p)) (.fst (.fst (.fst (.var 0)))))
                       (_whEncode (_sym4Nth (ktmShift (ktmShift u)) (.fst (.fst (.fst (.var 0)))))))
               (_wh4Eq (_wh4Nth (ktmShift (ktmShift p)) (.snd (.fst (.fst (.var 0)))))
                       (_whEncode (_sym4Nth (ktmShift (ktmShift u)) (.snd (.fst (.fst (.var 0))))))))
        (.snd (.var 0))))
    ktmTT

private def _w2LenAt (cap w : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 w
    (.case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0))))
    cap

def w2_len (w : KTm) : KTm := _w2LenAt (.norm w) w

private def _countFFAt (cap w : KTm) : KTm :=
  .iter (fList tyTwo) tyN1 w
    (.case (.var 0) ktmZeroN1
      (.case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1))))
    cap

def count_ff (w : KTm) : KTm := _countFFAt (.norm w) w

-- ============================================================================
-- Part 2: Isolated Spec / Prop Proof Bridge (`SpecValid` + `proveSpec`)
-- ============================================================================

private def SpecValid (s : EnvEntry) : Prop :=
  wfCtx s.ctx = true ∧ checkKFm s.ctx s.goal = true ∧ NDPrv s.fp s.ctx [] s.goal

private def mkSpec (ctx : Ctx) (goal : KFm) : EnvEntry :=
  ⟨ctx, goal, Footprint.muIPV⟩

private theorem ev0 : EnvValid [] :=
  fun _ h => False.elim (List.not_mem_nil h)

private theorem evC {e : EnvEntry} {es : List EnvEntry}
    (he : SpecValid e) (hes : EnvValid es) : EnvValid (e :: es) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact he
  · exact hes x hmem

local infixr:67 " &> " => evC

private def checkSpec (env : List EnvEntry) (s : EnvEntry) (prf : KProof) : Bool :=
  match checkEntry env { ctx := s.ctx, goal := s.goal, budget := some Footprint.muIPV, proof := prf } with
  | some _ => true
  | none   => false

private theorem proveSpec {env : List EnvEntry} (henv : EnvValid env)
    (s : EnvEntry) (prf : KProof)
    (hfp : s.fp = Footprint.muIPV := by rfl)
    (hchk : checkSpec env s prf = true := by rfl) :
    SpecValid s := by
  unfold checkSpec at hchk
  cases he : checkEntry env { ctx := s.ctx, goal := s.goal, budget := some Footprint.muIPV, proof := prf } with
  | none => simp [he] at hchk
  | some item =>
      have ⟨_, hval⟩ := checkEntry_sound henv he
      unfold SpecValid
      rw [hfp]
      exact hval

-- ============================================================================
-- Part 3: Low-Overhead Single-Pass Proof & Induction Combinators
-- ============================================================================

private def mkEqChainGo (sig : Ty) (t0 : KTm) (acc : KProof) : List KProof → KProof
  | []      => acc
  | p :: ps => mkEqChainGo sig t0 (mkEqTrans sig t0 acc p) ps

private def mkEqChain (sig : Ty) (t0 : KTm) : List KProof → KProof
  | []      => .eqI t0
  | p :: ps => mkEqChainGo sig t0 p ps

private def mkCongClosed1 (rho : Ty) (f : KTm → KTm) (s : KTm) (pEq : KProof) : KProof :=
  mkCong rho (f (.var 0)) s pEq

private def mkCongClosed2 (rho : Ty) (op : KTm → KTm → KTm)
    (a1 a2 b1 _b2 : KTm) (pA pB : KProof) : KProof :=
  let p1 := mkCong rho (op (.var 0) (ktmShift b1)) a1 pA
  let p2 := mkCong rho (op (ktmShift a2) (.var 0)) b1 pB
  mkEqTrans rho (op a1 b1) p1 p2

private def mkRwLeL (_a1 b : KTm) (pEqA : KProof) (pLe : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift b)) pEqA pLe

private def mkRwLeR (a _b1 : KTm) (pEqB : KProof) (pLe : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (ktmShift a) (.var 0)) pEqB pLe

private def mkSubEqLe (a1 a2 b : KTm) (pA1EqA2 pA2LeB : KProof) : KProof :=
  mkRwLeL a2 b (mkEqSym tyN1 a1 pA1EqA2) pA2LeB

private def mkLeEqSub (a b1 _b2 : KTm) (pALeB1 pB1EqB2 : KProof) : KProof :=
  mkRwLeR a b1 pB1EqB2 pALeB1

private def mkLeTransI (ltIdx : Nat) (x y z : KTm) (pXY pYZ : KProof) : KProof :=
  .impE (.impE (.lemma ltIdx [x, y, z]) pXY) pYZ

private def abstractVar (k : Nat) (phi : KFm) : KFm :=
  kfmRen (fun i => if i == k then 0 else i + 1) phi

private def ktmAddConst : Nat → KTm → KTm
  | 0, x     => x
  | k + 1, x => ktmSucc (ktmAddConst k x)

private def mkNatPlusTmEq : (k : Nat) → (x : KTm) → KProof
  | 0, x => .ax (.n1AddZero x)
  | k + 1, x =>
      let p1 := KProof.ax (.n1AddSucc (ktmNat k) x)
      let p2 := mkCongClosed1 tyN1 ktmSucc (.add (ktmNat k) x) (mkNatPlusTmEq k x)
      mkEqTrans tyN1 (.add (ktmNat (k + 1)) x) p1 p2

private def mkLeAddConstI (ltIdx lsIdx : Nat) (x : KTm) : Nat → KProof
  | 0     => (mkSubReflOfTy tyN1 x).getD .topI
  | d + 1 =>
      let prev := ktmAddConst d x
      mkLeTransI ltIdx x prev (ktmSucc prev) (mkLeAddConstI ltIdx lsIdx x d) (.lemma lsIdx [prev])

private def mkFastTwoCases (scrut : KTm) (motive : KFm) (pFF pTT : KProof) : KProof :=
  let goal := kfmSubst0 scrut motive
  let scrut1 := ktmShift scrut
  let motive1 := kfmRen (upRen Nat.succ) motive
  let pUnit := KProof.ax (.d1One (.var 0))
  let pInlEqFF := mkCong tyTwo (.inl .one .one (.var 0)) (.var 0) pUnit
  let pFFEqScrut := mkEqSym tyTwo scrut1 (mkEqTrans tyTwo scrut1 (.andE2 (.hyp 0)) pInlEqFF)
  let bodyL := KProof.eqE motive1 pFFEqScrut (kproofRen Nat.succ (· + 2) pFF)
  let pInrEqTT := mkCong tyTwo (.inr .one .one (.var 0)) (.var 0) pUnit
  let pTTEqScrut := mkEqSym tyTwo scrut1 (mkEqTrans tyTwo scrut1 (.andE2 (.hyp 0)) pInrEqTT)
  let bodyR := KProof.eqE motive1 pTTEqScrut (kproofRen Nat.succ (· + 2) pTT)
  .orE (.ax (.d3Exhaust scrut)) (.existsE goal (.hyp 0) bodyL) (.existsE goal (.hyp 0) bodyR)

private def mkFastN1Ind (u : KTm) (phi : KFm) (pBase pStepBody : KProof) : KProof :=
  let unfN1 := unfoldMu fN1
  let outX := KTm.out (.var 0)
  let phiG2 := kfmRen (fun i => if i == 0 then 0 else i + 2) phi
  let zeroEqInl := mkEqSym tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0)))
    (mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) (.var 0) (.ax (.d1One (.var 0))))
  let inlEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) (.inl .one tyN1 (.var 0))
    (mkEqSym unfN1 (.out (.var 1)) (.andE2 (.hyp 0)))
  let zeroEqX := mkEqTrans tyN1 ktmZeroN1 zeroEqInl
    (mkEqTrans tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) inlEqOut (.ax (.d4Eta (.var 1))))
  let bodyL := KProof.eqE phiG2 zeroEqX (kproofRen (· + 2) (· + 4) pBase)
  let yG2 := KTm.var 0
  let ihInstY := KProof.impE (.forallE (.hyp 2) yG2) (.andE1 (.hyp 0))
  let phiYG2r := kfmRen (fun i => if i == 0 then 0 else i + 1) phi
  let pStepG2r := kproofRen (fun i => if i == 0 then 0 else i + 1) (fun h => if h == 0 then 0 else h + 4) pStepBody
  let phiSuccY := KProof.impE (.impI phiYG2r pStepG2r) ihInstY
  let inrEqOut := mkCong tyN1 (.in_ fN1 (.var 0)) (.inr .one tyN1 yG2)
    (mkEqSym unfN1 (.out (.var 1)) (.andE2 (.hyp 0)))
  let succEqX := mkEqTrans tyN1 (ktmSucc yG2) inrEqOut (.ax (.d4Eta (.var 1)))
  let bodyR := KProof.eqE phiG2 succEqX phiSuccY
  let phiInG1 := KProof.orE (.ax (.d3Exhaust outX))
    (.existsE phi (.hyp 0) bodyL) (.existsE phi (.hyp 0) bodyR)
  let ihFm := indHypAnte .intuitionistic tyN1 phi
  let bndFm := KFm.sub tyN1 tyN1 (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI tyN1 (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax (.subInd .intuitionistic tyN1 u phi)) stepPrf
  .impE (.forallE allSubPhi u) ((mkSubReflOfTy tyN1 u).getD .topI)

private def mkFastListInd (elemTy : Ty) (u : KTm) (phi : KFm) (pNil pConsBody : KProof) : KProof :=
  let listTy := tyList elemTy
  let fLst := fList elemTy
  let unfLst := unfoldMu fLst
  let prodHL := Ty.prod elemTy listTy
  let outX := KTm.out (.var 0)
  let phiG2 := kfmRen (fun i => if i == 0 then 0 else i + 2) phi
  let nilEqInl := mkEqSym listTy (.in_ fLst (.inl .one prodHL (.var 0)))
    (mkCong listTy (.in_ fLst (.inl .one prodHL (.var 0))) (.var 0) (.ax (.d1One (.var 0))))
  let inlEqOut := mkCong listTy (.in_ fLst (.var 0)) (.inl .one prodHL (.var 0))
    (mkEqSym unfLst (.out (.var 1)) (.andE2 (.hyp 0)))
  let nilEqX := mkEqTrans listTy (ktmNil elemTy) nilEqInl
    (mkEqTrans listTy (.in_ fLst (.inl .one prodHL (.var 0))) inlEqOut (.ax (.d4Eta (.var 1))))
  let bodyL := KProof.eqE phiG2 nilEqX (kproofRen (· + 2) (· + 4) pNil)
  let pG2 := KTm.var 0
  let hG2 := KTm.fst pG2
  let tG2 := KTm.snd pG2
  let tRefl := (mkSubReflOfTy listTy tG2).getD .topI
  let tSubPair := KProof.impE (.andE2 (.ax (.s2 tG2 hG2 tG2)))
    (.orI2 (.or .bot (.sub listTy elemTy tG2 hG2)) tRefl)
  let etaPSym := mkEqSym prodHL pG2 (.ax (.d2Eta pG2))
  let tSubP := KProof.eqE (.sub listTy prodHL (ktmShift tG2) (.var 0)) etaPSym tSubPair
  let tSubOut := KProof.impE (.ax (.s5Trans tG2 pG2 (.out (.var 1)))) (.andI tSubP (.andE1 (.hyp 0)))
  let ihInstT := KProof.impE (.forallE (.hyp 2) tG2) tSubOut
  let phiT := kfmRen (fun i => if i == 0 then 0 else i + 3) phi
  let pConsG2r := kproofRen (fun i => if i < 2 then i else i + 2) (fun h => if h == 0 then 0 else h + 4) pConsBody
  let stepClosed := KProof.forallI elemTy (.forallI listTy (.impI phiT pConsG2r))
  let phiConsHT := KProof.impE (.forallE (.forallE stepClosed hG2) tG2) ihInstT
  let consEqInrP := mkCong listTy (.in_ fLst (.inr .one prodHL (.var 0))) (.pair hG2 tG2) etaPSym
  let inrPEqOut := mkCong listTy (.in_ fLst (.var 0)) (.inr .one prodHL pG2)
    (mkEqSym unfLst (.out (.var 1)) (.andE2 (.hyp 0)))
  let consEqX := mkEqTrans listTy (ktmCons elemTy hG2 tG2) consEqInrP
    (mkEqTrans listTy (.in_ fLst (.inr .one prodHL pG2)) inrPEqOut (.ax (.d4Eta (.var 1))))
  let bodyR := KProof.eqE phiG2 consEqX phiConsHT
  let phiInG1 := KProof.orE (.ax (.d3Exhaust outX))
    (.existsE phi (.hyp 0) bodyL) (.existsE phi (.hyp 0) bodyR)
  let ihFm := indHypAnte .intuitionistic listTy phi
  let bndFm := KFm.sub listTy listTy (.var 0) (ktmShift u)
  let stepPrf := KProof.forallI listTy (.impI bndFm (.impI ihFm phiInG1))
  let allSubPhi := KProof.impE (.ax (.subInd .intuitionistic listTy u phi)) stepPrf
  .impE (.forallE allSubPhi u) ((mkSubReflOfTy listTy u).getD .topI)

-- ============================================================================
-- Part 4: O(1) Generic Assembly Lemmas & Polymorphic `NDPrv` Combinators
-- ============================================================================

private def mkI1FinishSpec (sig : Ty) : EnvEntry :=
  mkSpec [sig, sig, sig, tyN1]
    (.imp (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.norm (.var 3))) (.eq sig (.var 0) (.var 1)))
      (.imp (.eq sig (.var 1) (.var 2))
        (.imp (.sub tyN1 tyN1 (.norm (.var 2)) (.norm (.var 3)))
              (.eq sig (.var 0) (.var 2)))))

private def mkI1FinishPrf (sig : Ty) : KProof :=
  let it := KTm.var 0; let cand := KTm.var 1; let rhs := KTm.var 2; let bnd := KTm.var 3
  let pNormEq := mkCongClosed1 tyN1 .norm cand (.hyp 1)
  let pCandLe := mkSubEqLe (.norm cand) (.norm rhs) (.norm bnd) pNormEq (.hyp 0)
  let pI1 := KProof.impE (.hyp 2) pCandLe
  .impI (.imp (.sub tyN1 tyN1 (.norm cand) (.norm bnd)) (.eq sig it cand))
    (.impI (.eq sig cand rhs)
      (.impI (.sub tyN1 tyN1 (.norm rhs) (.norm bnd))
        (mkEqTrans sig it pI1 (.hyp 1))))

private def s_i1_finish_n1 : EnvEntry := mkI1FinishSpec tyN1
private theorem h_i1_finish_n1 : SpecValid s_i1_finish_n1 :=
  proveSpec ev0 s_i1_finish_n1 (mkI1FinishPrf tyN1)

private def mkEqNormLeSpec (sig : Ty) : EnvEntry :=
  mkSpec [sig, sig, tyN1]
    (.imp (.eq sig (.var 0) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.var 2))
            (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))))

private def mkEqNormLePrf (sig : Ty) : KProof :=
  let x := KTm.var 0; let y := KTm.var 1; let b := KTm.var 2
  .impI (.eq sig x y)
    (.impI (.sub tyN1 tyN1 (.norm y) b)
      (mkSubEqLe (.norm x) (.norm y) b (mkCongClosed1 tyN1 .norm x (.hyp 1)) (.hyp 0)))

private def s_eq_norm_le_n1 : EnvEntry := mkEqNormLeSpec tyN1
private theorem h_eq_norm_le_n1 : SpecValid s_eq_norm_le_n1 :=
  proveSpec ev0 s_eq_norm_le_n1 (mkEqNormLePrf tyN1)

private def s_eq_norm_le_w2 : EnvEntry := mkEqNormLeSpec tyW2
private theorem h_eq_norm_le_w2 : SpecValid s_eq_norm_le_w2 :=
  proveSpec ev0 s_eq_norm_le_w2 (mkEqNormLePrf tyW2)

private def mkSumLUnitSpec (elt sig : Ty) : EnvEntry :=
  let sumTy := Ty.sum .one (.prod elt sig)
  mkSpec [sumTy, .one]
    (.imp (.eq sumTy (.var 0) (.inl .one (.prod elt sig) (.var 1)))
      (.imp (.eq .one (.var 1) .unit)
            (.eq sumTy (.var 0) (.inl .one (.prod elt sig) .unit))))

private def mkSumLUnitPrf (elt sig : Ty) : KProof :=
  let sumTy := Ty.sum .one (.prod elt sig)
  let m := KTm.var 0; let u := KTm.var 1
  .impI (.eq sumTy m (.inl .one (.prod elt sig) u))
    (.impI (.eq .one u .unit)
      (mkEqTrans sumTy m (.hyp 1)
        (mkCong sumTy (.inl .one (.prod elt sig) (.var 0)) u (.hyp 0))))

private def s_suml_unit_two_n1 : EnvEntry := mkSumLUnitSpec tyTwo tyN1
private theorem h_suml_unit_two_n1 : SpecValid s_suml_unit_two_n1 :=
  proveSpec ev0 s_suml_unit_two_n1 (mkSumLUnitPrf tyTwo tyN1)

private def mkSumRPairSpec (elt sig : Ty) : EnvEntry :=
  let prodTy := Ty.prod elt sig
  let sumTy := Ty.sum .one prodTy
  mkSpec [sumTy, prodTy, elt, sig, elt, sig]
    (.imp (.eq sumTy (.var 0) (.inr .one prodTy (.var 1)))
      (.imp (.eq prodTy (.var 1) (.pair (.var 2) (.var 3)))
        (.imp (.eq elt (.var 2) (.var 4))
          (.imp (.eq sig (.var 3) (.var 5))
                (.eq sumTy (.var 0) (.inr .one prodTy (.pair (.var 4) (.var 5))))))))

private def mkSumRPairPrf (elt sig : Ty) : KProof :=
  let prodTy := Ty.prod elt sig
  let sumTy := Ty.sum .one prodTy
  let m := KTm.var 0; let pr := KTm.var 1; let mc := KTm.var 2; let mr := KTm.var 3
  let c := KTm.var 4; let r := KTm.var 5
  let pPair := mkCongClosed2 prodTy .pair mc c mr r (.hyp 1) (.hyp 0)
  let pPr := mkEqTrans prodTy pr (.hyp 2) pPair
  let pInr := mkCong sumTy (.inr .one prodTy (.var 0)) pr pPr
  .impI (.eq sumTy m (.inr .one prodTy pr))
    (.impI (.eq prodTy pr (.pair mc mr))
      (.impI (.eq elt mc c)
        (.impI (.eq sig mr r)
          (mkEqTrans sumTy m (.hyp 3) pInr))))

private def s_sumr_pair_two_n1 : EnvEntry := mkSumRPairSpec tyTwo tyN1
private theorem h_sumr_pair_two_n1 : SpecValid s_sumr_pair_two_n1 :=
  proveSpec ev0 s_sumr_pair_two_n1 (mkSumRPairPrf tyTwo tyN1)

private def s_map_two_ff : EnvEntry :=
  mkSpec [tyTwo, .one]
    (.imp (.eq tyTwo (.var 0) (.inl .one .one (.var 1)))
      (.imp (.eq .one (.var 1) .unit) (.eq tyTwo (.var 0) ktmFF)))
private theorem h_map_two_ff : SpecValid s_map_two_ff :=
  proveSpec ev0 s_map_two_ff
    (.impI (.eq tyTwo (.var 0) (.inl .one .one (.var 1)))
      (.impI (.eq .one (.var 1) .unit)
        (mkEqTrans tyTwo (.var 0) (.hyp 1)
          (mkCong tyTwo (.inl .one .one (.var 0)) (.var 1) (.hyp 0)))))

private def s_map_two_tt : EnvEntry :=
  mkSpec [tyTwo, .one]
    (.imp (.eq tyTwo (.var 0) (.inr .one .one (.var 1)))
      (.imp (.eq .one (.var 1) .unit) (.eq tyTwo (.var 0) ktmTT)))
private theorem h_map_two_tt : SpecValid s_map_two_tt :=
  proveSpec ev0 s_map_two_tt
    (.impI (.eq tyTwo (.var 0) (.inr .one .one (.var 1)))
      (.impI (.eq .one (.var 1) .unit)
        (mkEqTrans tyTwo (.var 0) (.hyp 1)
          (mkCong tyTwo (.inr .one .one (.var 0)) (.var 1) (.hyp 0)))))

private def s_map_n1_zero : EnvEntry :=
  let unf := Ty.sum .one tyN1
  mkSpec [tyN1, unf, .one]
    (.imp (.eq tyN1 (.var 0) (.in_ fN1 (.var 1)))
      (.imp (.eq unf (.var 1) (.inl .one tyN1 (.var 2)))
        (.imp (.eq .one (.var 2) .unit) (.eq tyN1 (.var 0) ktmZeroN1))))
private theorem h_map_n1_zero : SpecValid s_map_n1_zero :=
  let unf := Ty.sum .one tyN1
  let a := KTm.var 0; let b := KTm.var 1; let c := KTm.var 2
  let pInl := mkCong unf (.inl .one tyN1 (.var 0)) c (.hyp 0)
  let pIn := mkCong tyN1 (.in_ fN1 (.var 0)) b (mkEqTrans unf b (.hyp 1) pInl)
  proveSpec ev0 s_map_n1_zero
    (.impI (.eq tyN1 a (.in_ fN1 b))
      (.impI (.eq unf b (.inl .one tyN1 c))
        (.impI (.eq .one c .unit)
          (mkEqTrans tyN1 a (.hyp 2) pIn))))

private def s_map_n1_succ : EnvEntry :=
  let unf := Ty.sum .one tyN1
  mkSpec [tyN1, unf, tyN1, tyN1, tyN1]
    (.imp (.eq tyN1 (.var 0) (.in_ fN1 (.var 1)))
      (.imp (.eq unf (.var 1) (.inr .one tyN1 (.var 2)))
        (.imp (.eq tyN1 (.var 2) (.var 3))
          (.imp (.eq tyN1 (.var 3) (.var 4)) (.eq tyN1 (.var 0) (ktmSucc (.var 4)))))))
private theorem h_map_n1_succ : SpecValid s_map_n1_succ :=
  let unf := Ty.sum .one tyN1
  let a := KTm.var 0; let b := KTm.var 1; let c := KTm.var 2; let d := KTm.var 3; let k := KTm.var 4
  let pCK := mkEqTrans tyN1 c (.hyp 1) (.hyp 0)
  let pInr := mkCong unf (.inr .one tyN1 (.var 0)) c pCK
  let pIn := mkCong tyN1 (.in_ fN1 (.var 0)) b (mkEqTrans unf b (.hyp 2) pInr)
  proveSpec ev0 s_map_n1_succ
    (.impI (.eq tyN1 a (.in_ fN1 b))
      (.impI (.eq unf b (.inr .one tyN1 c))
        (.impI (.eq tyN1 c d)
          (.impI (.eq tyN1 d k)
            (mkEqTrans tyN1 a (.hyp 3) pIn)))))

private def s_con2_4_eta4 : EnvEntry :=
  let c := KTm.var 0
  mkSpec [tyCon2_4]
    (.eq tyCon2_4 c
      (.pair (.pair (.fst (.fst c)) (.snd (.fst c)))
             (.pair (.fst (.snd c)) (.snd (.snd c)))))
private theorem h_con2_4_eta4 : SpecValid s_con2_4_eta4 :=
  let c := KTm.var 0
  let ij := KTm.fst c; let dd := KTm.snd c
  proveSpec ev0 s_con2_4_eta4
    (mkEqTrans tyCon2_4 c (.ax (.d2Eta c))
      (mkCongClosed2 tyCon2_4 .pair ij (.pair (.fst ij) (.snd ij)) dd (.pair (.fst dd) (.snd dd))
        (.ax (.d2Eta ij)) (.ax (.d2Eta dd))))

private def s_con2_4_prod_eq : EnvEntry :=
  let tyN1P := Ty.prod tyN1 tyN1
  let mc4 := KTm.var 0; let ml := KTm.var 1; let mr := KTm.var 2
  let mi := KTm.var 3; let mj := KTm.var 4; let md1 := KTm.var 5; let md2 := KTm.var 6
  let i := KTm.var 7; let j := KTm.var 8; let d1 := KTm.var 9; let d2 := KTm.var 10
  mkSpec [tyCon2_4, tyN1P, tySym4, tyN1, tyN1, tyTwo, tyTwo, tyN1, tyN1, tyTwo, tyTwo]
    (.imp (.eq tyCon2_4 mc4 (.pair ml mr))
      (.imp (.eq tyN1P ml (.pair mi mj))
        (.imp (.eq tySym4 mr (.pair md1 md2))
          (.imp (.eq tyN1 mi i)
            (.imp (.eq tyN1 mj j)
              (.imp (.eq tyTwo md1 d1)
                (.imp (.eq tyTwo md2 d2)
                      (.eq tyCon2_4 mc4 (.pair (.pair i j) (.pair d1 d2))))))))))
private theorem h_con2_4_prod_eq : SpecValid s_con2_4_prod_eq :=
  let tyN1P := Ty.prod tyN1 tyN1
  let mc4 := KTm.var 0; let ml := KTm.var 1; let mr := KTm.var 2
  let mi := KTm.var 3; let mj := KTm.var 4; let md1 := KTm.var 5; let md2 := KTm.var 6
  let i := KTm.var 7; let j := KTm.var 8; let d1 := KTm.var 9; let d2 := KTm.var 10
  let pL := mkEqTrans tyN1P ml (.hyp 5) (mkCongClosed2 tyN1P .pair mi i mj j (.hyp 3) (.hyp 2))
  let pR := mkEqTrans tySym4 mr (.hyp 4) (mkCongClosed2 tySym4 .pair md1 d1 md2 d2 (.hyp 1) (.hyp 0))
  let pAll := mkEqTrans tyCon2_4 mc4 (.hyp 6)
    (mkCongClosed2 tyCon2_4 .pair ml (.pair i j) mr (.pair d1 d2) pL pR)
  proveSpec ev0 s_con2_4_prod_eq
    (.impI (.eq tyCon2_4 mc4 (.pair ml mr))
      (.impI (.eq tyN1P ml (.pair mi mj))
        (.impI (.eq tySym4 mr (.pair md1 md2))
          (.impI (.eq tyN1 mi i)
            (.impI (.eq tyN1 mj j)
              (.impI (.eq tyTwo md1 d1)
                (.impI (.eq tyTwo md2 d2) pAll)))))))

private def _cons6Bits (b1 b2 b3 b4 b5 b6 tailW : KTm) : KTm :=
  ktmCons tyTwo b1 (ktmCons tyTwo b2 (ktmCons tyTwo b3 (ktmCons tyTwo b4 (ktmCons tyTwo b5 (ktmCons tyTwo b6 tailW)))))

private def s_cons_w2_cong : EnvEntry :=
  mkSpec [tyTwo, tyW2, tyW2]
    (.imp (.eq tyW2 (.var 1) (.var 2))
          (.eq tyW2 (ktmCons tyTwo (.var 0) (.var 1)) (ktmCons tyTwo (.var 0) (.var 2))))
private theorem h_cons_w2_cong : SpecValid s_cons_w2_cong :=
  let b := KTm.var 0; let w1 := KTm.var 1; let w2 := KTm.var 2
  proveSpec ev0 s_cons_w2_cong
    (.impI (.eq tyW2 w1 w2) (mkCong tyW2 (ktmCons tyTwo (ktmShift b) (.var 0)) w1 (.hyp 0)))

private def s_cons6_w2_cong : EnvEntry :=
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2, tyW2]
    (.imp (.eq tyW2 (.var 6) (.var 7))
          (.eq tyW2 (_cons6Bits (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
                    (_cons6Bits (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 7))))
private theorem h_cons6_w2_cong : SpecValid s_cons6_w2_cong :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5
  let w1 := KTm.var 6; let w2 := KTm.var 7
  proveSpec ev0 s_cons6_w2_cong
    (.impI (.eq tyW2 w1 w2)
      (mkCong tyW2 (_cons6Bits (ktmShift b1) (ktmShift b2) (ktmShift b3) (ktmShift b4) (ktmShift b5) (ktmShift b6) (.var 0))
        w1 (.hyp 0)))

private def mkFastClosedMapIdTwo (alphas : List Ty) (bs : List KTm) (x : KTm) : KProof :=
  let bs1 := ktmRenList (upRen Nat.succ) bs
  let mot := KFm.eq tyTwo (.map tyTwo alphas (.var 0) bs1) (.var 0)
  let pFF := KProof.impE
    (.impE (.lemma 0 [.map tyTwo alphas ktmFF bs, .map .one alphas .unit bs])
      (.ax (.d5SumL .one .one alphas bs .unit)))
    (.ax (.d5One alphas bs))
  let pTT := KProof.impE
    (.impE (.lemma 1 [.map tyTwo alphas ktmTT bs, .map .one alphas .unit bs])
      (.ax (.d5SumR .one .one alphas bs .unit)))
    (.ax (.d5One alphas bs))
  mkFastTwoCases x mot pFF pTT

-- Tiny structural decomposition & reflexivity schemas for polymorphic NDPrv combinators
private def s_two_cases : EnvEntry :=
  mkSpec [tyTwo] (.or (.eq tyTwo (.var 0) ktmFF) (.eq tyTwo (.var 0) ktmTT))
private theorem h_two_cases : SpecValid s_two_cases :=
  proveSpec ev0 s_two_cases
    (mkFastTwoCases (.var 0) s_two_cases.goal
      (.orI1 (.eqI ktmFF) (.eq tyTwo ktmFF ktmTT))
      (.orI2 (.eq tyTwo ktmTT ktmFF) (.eqI ktmTT)))

private def s_n1_refl : EnvEntry :=
  mkSpec [tyN1] (.sub tyN1 tyN1 (.var 0) (.var 0))
private theorem h_n1_refl : SpecValid s_n1_refl :=
  proveSpec ev0 s_n1_refl ((mkSubReflOfTy tyN1 (.var 0)).getD .topI)

private def s_n1_cases : EnvEntry :=
  let unfN1 := unfoldMu fN1
  mkSpec [tyN1]
    (.or (.eq tyN1 (.var 0) ktmZeroN1)
         (.exists_ tyN1
           (.and (.sub tyN1 unfN1 (.var 0) (.out (.var 1)))
                 (.eq tyN1 (.var 1) (ktmSucc (.var 0))))))
private theorem h_n1_cases : SpecValid s_n1_cases :=
  let unfN1 := unfoldMu fN1
  let goal := s_n1_cases.goal
  let exR := KFm.exists_ tyN1
    (.and (.sub tyN1 unfN1 (.var 0) (.out (.var 1)))
          (.eq tyN1 (.var 1) (ktmSucc (.var 0))))
  let inlEqZero := mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0))) (.var 0) (.ax (.d1One (.var 0)))
  let xEqInl := mkEqTrans tyN1 (.var 1)
    (mkEqSym tyN1 (.in_ fN1 (.out (.var 1))) (.ax (.d4Eta (.var 1))))
    (mkCong tyN1 (.in_ fN1 (.var 0)) (.out (.var 1)) (.andE2 (.hyp 0)))
  let bodyL := KProof.orI1 (mkEqTrans tyN1 (.var 1) xEqInl inlEqZero) (kfmShift exR)
  let xEqSucc := mkEqTrans tyN1 (.var 1)
    (mkEqSym tyN1 (.in_ fN1 (.out (.var 1))) (.ax (.d4Eta (.var 1))))
    (mkCong tyN1 (.in_ fN1 (.var 0)) (.out (.var 1)) (.andE2 (.hyp 0)))
  let exBody1 := KFm.and (.sub tyN1 unfN1 (.var 0) (.out (.var 2)))
                         (.eq tyN1 (.var 2) (ktmSucc (.var 0)))
  let pEx := KProof.existsI tyN1 exBody1 (.var 0) (.andI (.andE1 (.hyp 0)) xEqSucc)
  let bodyR := KProof.orI2 (.eq tyN1 (.var 1) ktmZeroN1) pEx
  proveSpec ev0 s_n1_cases
    (.orE (.ax (.d3Exhaust (.out (.var 0)))) (.existsE goal (.hyp 0) bodyL) (.existsE goal (.hyp 0) bodyR))

private def s_csp_refl : EnvEntry :=
  mkSpec [tyCSP2_4] (.sub tyCSP2_4 tyCSP2_4 (.var 0) (.var 0))
private theorem h_csp_refl : SpecValid s_csp_refl :=
  proveSpec ev0 s_csp_refl ((mkSubReflOfTy tyCSP2_4 (.var 0)).getD .topI)

private def s_csp_cases : EnvEntry :=
  let prodHL := Ty.prod tyCon2_4 tyCSP2_4
  let unfLst := unfoldMu (fList tyCon2_4)
  mkSpec [tyCSP2_4]
    (.or (.eq tyCSP2_4 (.var 0) (ktmNil tyCon2_4))
         (.exists_ prodHL
           (.and (.sub tyCSP2_4 unfLst (.snd (.var 0)) (.out (.var 1)))
                 (.eq tyCSP2_4 (.var 1) (ktmCons tyCon2_4 (.fst (.var 0)) (.snd (.var 0)))))))
private theorem h_csp_cases : SpecValid s_csp_cases :=
  let fLst := fList tyCon2_4
  let prodHL := Ty.prod tyCon2_4 tyCSP2_4
  let unfLst := unfoldMu fLst
  let goal := s_csp_cases.goal
  let exR := KFm.exists_ prodHL
    (.and (.sub tyCSP2_4 unfLst (.snd (.var 0)) (.out (.var 1)))
          (.eq tyCSP2_4 (.var 1) (ktmCons tyCon2_4 (.fst (.var 0)) (.snd (.var 0)))))
  let inlEqNil := mkCong tyCSP2_4 (.in_ fLst (.inl .one prodHL (.var 0))) (.var 0) (.ax (.d1One (.var 0)))
  let xEqInl := mkEqTrans tyCSP2_4 (.var 1)
    (mkEqSym tyCSP2_4 (.in_ fLst (.out (.var 1))) (.ax (.d4Eta (.var 1))))
    (mkCong tyCSP2_4 (.in_ fLst (.var 0)) (.out (.var 1)) (.andE2 (.hyp 0)))
  let bodyL := KProof.orI1 (mkEqTrans tyCSP2_4 (.var 1) xEqInl inlEqNil) (kfmShift exR)
  let pG2 := KTm.var 0; let hG2 := KTm.fst pG2; let tG2 := KTm.snd pG2
  let tRefl := (mkSubReflOfTy tyCSP2_4 tG2).getD .topI
  let tSubPair := KProof.impE (.andE2 (.ax (.s2 tG2 hG2 tG2)))
    (.orI2 (.or .bot (.sub tyCSP2_4 tyCon2_4 tG2 hG2)) tRefl)
  let tSubP := KProof.eqE (.sub tyCSP2_4 prodHL (ktmShift tG2) (.var 0))
    (mkEqSym prodHL pG2 (.ax (.d2Eta pG2))) tSubPair
  let tSubOut := KProof.impE (.ax (.s5Trans tG2 pG2 (.out (.var 1)))) (.andI tSubP (.andE1 (.hyp 0)))
  let xEqInrP := mkEqTrans tyCSP2_4 (.var 1)
    (mkEqSym tyCSP2_4 (.in_ fLst (.out (.var 1))) (.ax (.d4Eta (.var 1))))
    (mkCong tyCSP2_4 (.in_ fLst (.var 0)) (.out (.var 1)) (.andE2 (.hyp 0)))
  let inrPEqCons := mkCong tyCSP2_4 (.in_ fLst (.inr .one prodHL (.var 0))) pG2 (.ax (.d2Eta pG2))
  let xEqCons := mkEqTrans tyCSP2_4 (.var 1) xEqInrP inrPEqCons
  let exBody1 := KFm.and (.sub tyCSP2_4 unfLst (.snd (.var 0)) (.out (.var 2)))
                         (.eq tyCSP2_4 (.var 2) (ktmCons tyCon2_4 (.fst (.var 0)) (.snd (.var 0))))
  let pEx := KProof.existsI prodHL exBody1 pG2 (.andI tSubOut xEqCons)
  let bodyR := KProof.orI2 (.eq tyCSP2_4 (.var 1) (ktmNil tyCon2_4)) pEx
  proveSpec ev0 s_csp_cases
    (.orE (.ax (.d3Exhaust (.out (.var 0)))) (.existsE goal (.hyp 0) bodyL) (.existsE goal (.hyp 0) bodyR))

-- ============================================================================
-- Part 4.5: Polymorphic Zero-Blowup Lean 4 `NDPrv` Metatheorems
-- ============================================================================

private theorem ktmEqErased_refl (t : KTm) : ktmEqErased t t = true := by
  refine ktmIndFull (fun t => ktmEqErased t t = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro _x; simp [ktmEqErased]
  · intro _s _r ih; simp [ktmEqErased, ih]
  · rfl
  · intro _a _b iha ihb; simp [ktmEqErased, iha, ihb]
  · intro _r ih; simp [ktmEqErased, ih]
  · intro _r ih; simp [ktmEqErased, ih]
  · intro _s _t0 _r ih; simp [ktmEqErased, ih]
  · intro _s _t0 _r ih; simp [ktmEqErased, ih]
  · intro _r _u _v ihr ihu ihv; simp [ktmEqErased, ihr, ihu, ihv]
  · intro _f _r ih; simp [ktmEqErased, ih]
  · intro _r ih; simp [ktmEqErased, ih]
  · intro _g _al _v bs ihv ihbs
    simp only [ktmEqErased, beq_self_eq_true, ihv, Bool.true_and]
    induction bs with
    | nil => rfl
    | cons b _bs' ih =>
        simp [ktmEqErasedList, ihbs b (List.Mem.head _), ih (fun x hx => ihbs x (List.Mem.tail _ hx))]
  · intro _r ih; simp [ktmEqErased, ih]
  · intro _a _b iha ihb; simp [ktmEqErased, iha, ihb]
  · intro _a _b iha ihb; simp [ktmEqErased, iha, ihb]
  · intro _f _s _u _t _b ihu iht ihb; simp [ktmEqErased, ihu, iht, ihb]

private theorem kfmEqErased_refl (phi : KFm) : kfmEqErased phi phi = true := by
  induction phi with
  | bot => rfl
  | top => rfl
  | eq _s _a _b => simp [kfmEqErased, ktmEqErased_refl]
  | sub _s _t _a _b => simp [kfmEqErased, ktmEqErased_refl]
  | and _a _b iha ihb => simp [kfmEqErased, iha, ihb]
  | or _a _b iha ihb => simp [kfmEqErased, iha, ihb]
  | imp _a _b iha ihb => simp [kfmEqErased, iha, ihb]
  | forall_ _s _a ih => simp [kfmEqErased, ih]
  | exists_ _s _a ih => simp [kfmEqErased, ih]

private theorem kfmSubst_id (phi : KFm) : kfmSubst KTm.var phi = phi := by
  induction phi with
  | bot => rfl
  | top => rfl
  | eq _s _a _b => simp [kfmSubst, ktmSubst_id]
  | sub _s _t _a _b => simp [kfmSubst, ktmSubst_id]
  | and _a _b iha ihb => simp [kfmSubst, iha, ihb]
  | or _a _b iha ihb => simp [kfmSubst, iha, ihb]
  | imp _a _b iha ihb => simp [kfmSubst, iha, ihb]
  | forall_ _s a ih =>
      simp only [kfmSubst]; congr 1
      rw [kfmSubst_ext a (upKtm KTm.var) KTm.var (fun i => by cases i <;> rfl), ih]
  | exists_ _s a ih =>
      simp only [kfmSubst]; congr 1
      rw [kfmSubst_ext a (upKtm KTm.var) KTm.var (fun i => by cases i <;> rfl), ih]

private theorem kfmSubst_ren (phi : KFm) (xi : Nat → Nat) (sigma : Nat → KTm) :
    kfmSubst sigma (kfmRen xi phi) = kfmSubst (fun i => sigma (xi i)) phi := by
  rw [kfmRen_as_subst, kfmSubst_comp]; rfl

private theorem kfmRen_subst (phi : KFm) (xi : Nat → Nat) (sigma : Nat → KTm) :
    kfmRen xi (kfmSubst sigma phi) = kfmSubst (fun i => ktmRen xi (sigma i)) phi := by
  rw [kfmRen_as_subst, kfmSubst_comp]
  apply kfmSubst_ext; intro i; rw [← ktmRen_as_subst]

private theorem ktmSubst_up_lift1 (u b : KTm) :
    ktmSubst (upKtm (scons u KTm.var)) (ktmRen (upRen Nat.succ) b) = b := by
  rw [ktmSubst_ren]
  calc ktmSubst (fun i => upKtm (scons u KTm.var) (upRen Nat.succ i)) b
      = ktmSubst KTm.var b := ktmSubst_ext b _ _ (fun i => by cases i <;> rfl)
    _ = b := ktmSubst_id b

private theorem isClosed_prod {a b : Ty} (ha : isClosed a = true) (hb : isClosed b = true) :
    isClosed (.prod a b) = true := by
  simp only [isClosed, wfTy] at ha hb ⊢
  simp [ha, hb]

private theorem ctx_cons_succ {G : Ctx} {rho : Ty} :
    ∀ i a, G[i]? = some a → (rho :: G)[Nat.succ i]? = some a :=
  fun _i _a hi => by simp only [List.getElem?_cons_succ]; exact hi

private theorem upRen_ctx {G1 G2 : Ctx} {xi : Nat → Nat} {rho : Ty}
    (hxi : ∀ i a, G1[i]? = some a → G2[xi i]? = some a) :
    ∀ i a, (rho :: G1)[i]? = some a → (rho :: G2)[upRen xi i]? = some a
  | 0, _a, h => by simp only [upRen, scons, List.getElem?_cons_zero] at h ⊢; exact h
  | i + 1, a, h => by
      simp only [upRen, scons, List.getElem?_cons_succ] at h ⊢
      exact hxi i a h

private theorem inferKType_ren (t : KTm) :
    ∀ (G1 G2 : Ctx) (xi : Nat → Nat) (sig : Ty),
      inferKType G1 t = some sig →
      (∀ i a, G1[i]? = some a → G2[xi i]? = some a) →
      inferKType G2 (ktmRen xi t) = some sig := by
  refine ktmIndFull
    (fun t => ∀ (G1 G2 : Ctx) (xi : Nat → Nat) (sig : Ty),
      inferKType G1 t = some sig →
      (∀ i a, G1[i]? = some a → G2[xi i]? = some a) →
      inferKType G2 (ktmRen xi t) = some sig)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x _G1 _G2 xi sig hinf hxi; exact hxi x sig hinf
  · intro _s r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hs : isClosed _s with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr =>
            simp only [hr] at hinf
            simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro _G1 _G2 _xi _sig hinf _; exact hinf
  · intro a b iha ihb G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases ha : inferKType G1 a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G1 b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp only [ha, hb] at hinf
            simp only [iha G1 G2 xi sa ha hxi, ihb G1 G2 xi sb hb hxi]; exact hinf
  · intro r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro _s _t0 r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hs : isClosed _t0 with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro _s _t0 r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hs : isClosed _s with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro r u v ihr ihu ihv G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr =>
        cases sr with
        | sum s1 s2 =>
            simp only [hr] at hinf
            cases hu : inferKType (s1 :: G1) u with
            | none => simp [hu] at hinf
            | some r1 =>
                cases hv : inferKType (s2 :: G1) v with
                | none => simp [hu, hv] at hinf
                | some r2 =>
                    simp only [hu, hv] at hinf
                    simp only [ihr G1 G2 xi (.sum s1 s2) hr hxi,
                      ihu (s1 :: G1) (s1 :: G2) (upRen xi) r1 hu (upRen_ctx hxi),
                      ihv (s2 :: G1) (s2 :: G2) (upRen xi) r2 hv (upRen_ctx hxi)]
                    exact hinf
        | _ => simp [hr] at hinf
  · intro _f r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hs : isClosed (.mu _f) with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro _g al v bs ihv ihbs G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hpre : (wfTy al.length _g && al.all isClosed) with
    | false => simp [hpre] at hinf
    | true =>
        simp only [hpre, ↓reduceIte] at hinf ⊢
        cases hv : inferKType G1 v with
        | none => simp [hv] at hinf
        | some vt =>
            cases hbs : inferKBranches G1 al bs with
            | none => simp [hv, hbs] at hinf
            | some betas =>
                have hbs2 : inferKBranches G2 al (ktmRenList (upRen xi) bs) = some betas := by
                  have hgo : ∀ (bs0 : List KTm) (al0 betas0 : List Ty),
                      inferKBranches G1 al0 bs0 = some betas0 →
                      (∀ b ∈ bs0, ∀ (C1 C2 : Ctx) (xi0 : Nat → Nat) (s0 : Ty),
                        inferKType C1 b = some s0 →
                        (∀ i a, C1[i]? = some a → C2[xi0 i]? = some a) →
                        inferKType C2 (ktmRen xi0 b) = some s0) →
                      inferKBranches G2 al0 (ktmRenList (upRen xi) bs0) = some betas0 := by
                    intro bs0
                    induction bs0 with
                    | nil =>
                        intro al0 _betas0 hbs0 _
                        cases al0 with
                        | nil => simp only [inferKBranches, ktmRenList] at hbs0 ⊢; exact hbs0
                        | cons _ _ => simp [inferKBranches] at hbs0
                    | cons b bt ih =>
                        intro al0 _betas0 hbs0 ihbs0
                        cases al0 with
                        | nil => simp [inferKBranches] at hbs0
                        | cons a at0 =>
                            simp only [inferKBranches] at hbs0
                            cases hb : inferKType (a :: G1) b with
                            | none => simp [hb] at hbs0
                            | some beta =>
                                cases hbt : inferKBranches G1 at0 bt with
                                | none => simp [hb, hbt] at hbs0
                                | some betast =>
                                    simp only [hb, hbt] at hbs0
                                    simp only [ktmRenList, inferKBranches,
                                      ihbs0 b (List.Mem.head _) (a :: G1) (a :: G2) (upRen xi) beta hb (upRen_ctx hxi),
                                      ih at0 betast hbt (fun x hx => ihbs0 x (List.Mem.tail _ hx))]
                                    exact hbs0
                  exact hgo bs al betas hbs ihbs
                simp only [hv, hbs] at hinf
                simp only [ihv G1 G2 xi vt hv hxi, hbs2]
                exact hinf
  · intro r ih G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 xi sr hr hxi]; exact hinf
  · intro a b iha ihb G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases ha : inferKType G1 a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G1 b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp only [ha, hb] at hinf
            simp only [iha G1 G2 xi sa ha hxi, ihb G1 G2 xi sb hb hxi]; exact hinf
  · intro a b iha ihb G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases ha : inferKType G1 a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G1 b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp only [ha, hb] at hinf
            simp only [iha G1 G2 xi sa ha hxi, ihb G1 G2 xi sb hb hxi]; exact hinf
  · intro f s u t0 b ihu iht ihb G1 G2 xi _sig hinf hxi
    simp only [inferKType, ktmRen] at hinf ⊢
    cases hs : isClosed s with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hu : inferKType G1 u with
        | none => simp [hu] at hinf
        | some su =>
            cases su with
            | mu f' =>
                simp only [hu] at hinf
                cases hf : (f == f') with
                | false => simp [hf] at hinf
                | true =>
                    simp only [hf, ↓reduceIte] at hinf
                    cases ht : inferKType (tySubst0 s f :: G1) t0 with
                    | none => simp [ht] at hinf
                    | some st =>
                        cases hb : inferKType G1 b with
                        | none => simp [ht, hb] at hinf
                        | some sb =>
                            simp only [ht, hb] at hinf
                            simp only [ihu G1 G2 xi (.mu f') hu hxi, hf, ↓reduceIte,
                              iht (tySubst0 s f :: G1) (tySubst0 s f :: G2) (upRen xi) st ht (upRen_ctx hxi),
                              ihb G1 G2 xi sb hb hxi]
                            exact hinf
            | _ => simp [hu] at hinf

private theorem checkKFm_ren (phi : KFm) :
    ∀ (G1 G2 : Ctx) (xi : Nat → Nat),
      checkKFm G1 phi = true →
      (∀ i a, G1[i]? = some a → G2[xi i]? = some a) →
      checkKFm G2 (kfmRen xi phi) = true := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq _sig s t =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen] at hchk ⊢
      cases hs : inferKType G1 s with
      | none => simp [hs] at hchk
      | some s1 =>
          cases ht : inferKType G1 t with
          | none => simp [hs, ht] at hchk
          | some t1 =>
              simp only [hs, ht] at hchk
              simp only [inferKType_ren s G1 G2 xi s1 hs hxi, inferKType_ren t G1 G2 xi t1 ht hxi]
              exact hchk
  | sub _sig _tau s t =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen] at hchk ⊢
      cases hs : inferKType G1 s with
      | none => simp [hs] at hchk
      | some s1 =>
          cases ht : inferKType G1 t with
          | none => simp [hs, ht] at hchk
          | some t1 =>
              simp only [hs, ht] at hchk
              simp only [inferKType_ren s G1 G2 xi s1 hs hxi, inferKType_ren t G1 G2 xi t1 ht hxi]
              exact hchk
  | and _a _b iha ihb =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen, Bool.and_eq_true] at hchk ⊢
      exact ⟨iha G1 G2 xi hchk.1 hxi, ihb G1 G2 xi hchk.2 hxi⟩
  | or _a _b iha ihb =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen, Bool.and_eq_true] at hchk ⊢
      exact ⟨iha G1 G2 xi hchk.1 hxi, ihb G1 G2 xi hchk.2 hxi⟩
  | imp _a _b iha ihb =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen, Bool.and_eq_true] at hchk ⊢
      exact ⟨iha G1 G2 xi hchk.1 hxi, ihb G1 G2 xi hchk.2 hxi⟩
  | forall_ sig _a ih =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen, Bool.and_eq_true] at hchk ⊢
      exact ⟨hchk.1, ih (sig :: G1) (sig :: G2) (upRen xi) hchk.2 (upRen_ctx hxi)⟩
  | exists_ sig _a ih =>
      intro G1 G2 xi hchk hxi
      simp only [checkKFm, kfmRen, Bool.and_eq_true] at hchk ⊢
      exact ⟨hchk.1, ih (sig :: G1) (sig :: G2) (upRen xi) hchk.2 (upRen_ctx hxi)⟩

private theorem upKtm_ctx {G1 G2 : Ctx} {sigma : Nat → KTm} {rho : Ty}
    (hsub : ∀ i a, G1[i]? = some a → inferKType G2 (sigma i) = some a) :
    ∀ i a, (rho :: G1)[i]? = some a → inferKType (rho :: G2) (upKtm sigma i) = some a
  | 0, _a, h => by simp only [upKtm, scons, inferKType, List.getElem?_cons_zero] at h ⊢; exact h
  | i + 1, a, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [upKtm, scons]
      exact inferKType_ren (sigma i) G2 (rho :: G2) Nat.succ a (hsub i a h) ctx_cons_succ

private theorem inferKType_subst (t : KTm) :
    ∀ (G1 G2 : Ctx) (sigma : Nat → KTm) (sig : Ty),
      inferKType G1 t = some sig →
      (∀ i a, G1[i]? = some a → inferKType G2 (sigma i) = some a) →
      inferKType G2 (ktmSubst sigma t) = some sig := by
  refine ktmIndFull
    (fun t => ∀ (G1 G2 : Ctx) (sigma : Nat → KTm) (sig : Ty),
      inferKType G1 t = some sig →
      (∀ i a, G1[i]? = some a → inferKType G2 (sigma i) = some a) →
      inferKType G2 (ktmSubst sigma t) = some sig)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x _G1 _G2 sigma sig hinf hsub; exact hsub x sig hinf
  · intro _s r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hs : isClosed _s with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro _G1 _G2 _sigma _sig hinf _; exact hinf
  · intro a b iha ihb G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases ha : inferKType G1 a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G1 b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp only [ha, hb] at hinf
            simp only [iha G1 G2 sigma sa ha hsub, ihb G1 G2 sigma sb hb hsub]; exact hinf
  · intro r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro _s _t0 r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hs : isClosed _t0 with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro _s _t0 r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hs : isClosed _s with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro r u v ihr ihu ihv G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr =>
        cases sr with
        | sum s1 s2 =>
            simp only [hr] at hinf
            cases hu : inferKType (s1 :: G1) u with
            | none => simp [hu] at hinf
            | some r1 =>
                cases hv : inferKType (s2 :: G1) v with
                | none => simp [hu, hv] at hinf
                | some r2 =>
                    simp only [hu, hv] at hinf
                    simp only [ihr G1 G2 sigma (.sum s1 s2) hr hsub,
                      ihu (s1 :: G1) (s1 :: G2) (upKtm sigma) r1 hu (upKtm_ctx hsub),
                      ihv (s2 :: G1) (s2 :: G2) (upKtm sigma) r2 hv (upKtm_ctx hsub)]
                    exact hinf
        | _ => simp [hr] at hinf
  · intro _f r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hs : isClosed (.mu _f) with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hr : inferKType G1 r with
        | none => simp [hr] at hinf
        | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro _g al v bs ihv ihbs G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hpre : (wfTy al.length _g && al.all isClosed) with
    | false => simp [hpre] at hinf
    | true =>
        simp only [hpre, ↓reduceIte] at hinf ⊢
        cases hv : inferKType G1 v with
        | none => simp [hv] at hinf
        | some vt =>
            cases hbs : inferKBranches G1 al bs with
            | none => simp [hv, hbs] at hinf
            | some betas =>
                have hbs2 : inferKBranches G2 al (ktmSubstList (upKtm sigma) bs) = some betas := by
                  have hgo : ∀ (bs0 : List KTm) (al0 betas0 : List Ty),
                      inferKBranches G1 al0 bs0 = some betas0 →
                      (∀ b ∈ bs0, ∀ (C1 C2 : Ctx) (sig0 : Nat → KTm) (s0 : Ty),
                        inferKType C1 b = some s0 →
                        (∀ i a, C1[i]? = some a → inferKType C2 (sig0 i) = some a) →
                        inferKType C2 (ktmSubst sig0 b) = some s0) →
                      inferKBranches G2 al0 (ktmSubstList (upKtm sigma) bs0) = some betas0 := by
                    intro bs0
                    induction bs0 with
                    | nil =>
                        intro al0 _betas0 hbs0 _
                        cases al0 with
                        | nil => simp only [inferKBranches, ktmSubstList] at hbs0 ⊢; exact hbs0
                        | cons _ _ => simp [inferKBranches] at hbs0
                    | cons b bt ih =>
                        intro al0 _betas0 hbs0 ihbs0
                        cases al0 with
                        | nil => simp [inferKBranches] at hbs0
                        | cons a at0 =>
                            simp only [inferKBranches] at hbs0
                            cases hb : inferKType (a :: G1) b with
                            | none => simp [hb] at hbs0
                            | some beta =>
                                cases hbt : inferKBranches G1 at0 bt with
                                | none => simp [hb, hbt] at hbs0
                                | some betast =>
                                    simp only [hb, hbt] at hbs0
                                    simp only [ktmSubstList, inferKBranches,
                                      ihbs0 b (List.Mem.head _) (a :: G1) (a :: G2) (upKtm sigma) beta hb (upKtm_ctx hsub),
                                      ih at0 betast hbt (fun x hx => ihbs0 x (List.Mem.tail _ hx))]
                                    exact hbs0
                  exact hgo bs al betas hbs ihbs
                simp only [hv, hbs] at hinf
                simp only [ihv G1 G2 sigma vt hv hsub, hbs2]
                exact hinf
  · intro r ih G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hr : inferKType G1 r with
    | none => simp [hr] at hinf
    | some sr => simp only [hr] at hinf; simp only [ih G1 G2 sigma sr hr hsub]; exact hinf
  · intro a b iha ihb G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases ha : inferKType G1 a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G1 b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp only [ha, hb] at hinf
            simp only [iha G1 G2 sigma sa ha hsub, ihb G1 G2 sigma sb hb hsub]; exact hinf
  · intro a b iha ihb G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases ha : inferKType G1 a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G1 b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp only [ha, hb] at hinf
            simp only [iha G1 G2 sigma sa ha hsub, ihb G1 G2 sigma sb hb hsub]; exact hinf
  · intro f s u t0 b ihu iht ihb G1 G2 sigma _sig hinf hsub
    simp only [inferKType, ktmSubst] at hinf ⊢
    cases hs : isClosed s with
    | false => simp [hs] at hinf
    | true =>
        simp only [hs, ↓reduceIte] at hinf ⊢
        cases hu : inferKType G1 u with
        | none => simp [hu] at hinf
        | some su =>
            cases su with
            | mu f' =>
                simp only [hu] at hinf
                cases hf : (f == f') with
                | false => simp [hf] at hinf
                | true =>
                    simp only [hf, ↓reduceIte] at hinf
                    cases ht : inferKType (tySubst0 s f :: G1) t0 with
                    | none => simp [ht] at hinf
                    | some st =>
                        cases hb : inferKType G1 b with
                        | none => simp [ht, hb] at hinf
                        | some sb =>
                            simp only [ht, hb] at hinf
                            simp only [ihu G1 G2 sigma (.mu f') hu hsub, hf, ↓reduceIte,
                              iht (tySubst0 s f :: G1) (tySubst0 s f :: G2) (upKtm sigma) st ht (upKtm_ctx hsub),
                              ihb G1 G2 sigma sb hb hsub]
                            exact hinf
            | _ => simp [hu] at hinf

private theorem checkKFm_subst (phi : KFm) :
    ∀ (G1 G2 : Ctx) (sigma : Nat → KTm),
      checkKFm G1 phi = true →
      (∀ i a, G1[i]? = some a → inferKType G2 (sigma i) = some a) →
      checkKFm G2 (kfmSubst sigma phi) = true := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq _sig s t =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst] at hchk ⊢
      cases hs : inferKType G1 s with
      | none => simp [hs] at hchk
      | some s1 =>
          cases ht : inferKType G1 t with
          | none => simp [hs, ht] at hchk
          | some t1 =>
              simp only [hs, ht] at hchk
              simp only [inferKType_subst s G1 G2 sigma s1 hs hsub, inferKType_subst t G1 G2 sigma t1 ht hsub]
              exact hchk
  | sub _sig _tau s t =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst] at hchk ⊢
      cases hs : inferKType G1 s with
      | none => simp [hs] at hchk
      | some s1 =>
          cases ht : inferKType G1 t with
          | none => simp [hs, ht] at hchk
          | some t1 =>
              simp only [hs, ht] at hchk
              simp only [inferKType_subst s G1 G2 sigma s1 hs hsub, inferKType_subst t G1 G2 sigma t1 ht hsub]
              exact hchk
  | and _a _b iha ihb =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst, Bool.and_eq_true] at hchk ⊢
      exact ⟨iha G1 G2 sigma hchk.1 hsub, ihb G1 G2 sigma hchk.2 hsub⟩
  | or _a _b iha ihb =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst, Bool.and_eq_true] at hchk ⊢
      exact ⟨iha G1 G2 sigma hchk.1 hsub, ihb G1 G2 sigma hchk.2 hsub⟩
  | imp _a _b iha ihb =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst, Bool.and_eq_true] at hchk ⊢
      exact ⟨iha G1 G2 sigma hchk.1 hsub, ihb G1 G2 sigma hchk.2 hsub⟩
  | forall_ sig _a ih =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst, Bool.and_eq_true] at hchk ⊢
      exact ⟨hchk.1, ih (sig :: G1) (sig :: G2) (upKtm sigma) hchk.2 (upKtm_ctx hsub)⟩
  | exists_ sig _a ih =>
      intro G1 G2 sigma hchk hsub
      simp only [checkKFm, kfmSubst, Bool.and_eq_true] at hchk ⊢
      exact ⟨hchk.1, ih (sig :: G1) (sig :: G2) (upKtm sigma) hchk.2 (upKtm_ctx hsub)⟩

-- Compositional O(1) typing & well-formedness helpers (immune to local `let` opacity)
private theorem inferKType_pair {G : Ctx} {s1 s2 : Ty} {a b : KTm}
    (hA : inferKType G a = some s1) (hB : inferKType G b = some s2) :
    inferKType G (.pair a b) = some (.prod s1 s2) := by
  simp only [inferKType, hA, hB]

private theorem inferKType_fst {G : Ctx} {s1 s2 : Ty} {p : KTm}
    (hP : inferKType G p = some (.prod s1 s2)) :
    inferKType G (.fst p) = some s1 := by
  simp only [inferKType, hP]

private theorem inferKType_snd {G : Ctx} {s1 s2 : Ty} {p : KTm}
    (hP : inferKType G p = some (.prod s1 s2)) :
    inferKType G (.snd p) = some s2 := by
  simp only [inferKType, hP]

private theorem inferKType_inl {G : Ctx} {s1 s2 : Ty} {a : KTm}
    (hC2 : isClosed s2 = true) (hA : inferKType G a = some s1) :
    inferKType G (.inl s1 s2 a) = some (.sum s1 s2) := by
  simp only [inferKType, hC2, ↓reduceIte, hA, beq_self_eq_true]

private theorem inferKType_inr {G : Ctx} {s1 s2 : Ty} {b : KTm}
    (hC1 : isClosed s1 = true) (hB : inferKType G b = some s2) :
    inferKType G (.inr s1 s2 b) = some (.sum s1 s2) := by
  simp only [inferKType, hC1, ↓reduceIte, hB, beq_self_eq_true]

private theorem inferKType_case {G : Ctx} {s1 s2 rho : Ty} {r u v : KTm}
    (hR : inferKType G r = some (.sum s1 s2))
    (hU : inferKType (s1 :: G) u = some rho)
    (hV : inferKType (s2 :: G) v = some rho) :
    inferKType G (.case r u v) = some rho := by
  simp only [inferKType, hR, hU, hV, beq_self_eq_true, ↓reduceIte]

private theorem inferKType_norm {G : Ctx} {s : Ty} {a : KTm}
    (hA : inferKType G a = some s) :
    inferKType G (.norm a) = some tyN1 := by
  simp only [inferKType, hA]

private theorem inferKType_iter {G : Ctx} {f sig bndTy : Ty} {u step bound : KTm}
    (hSig : isClosed sig = true)
    (hU : inferKType G u = some (.mu f))
    (hStep : inferKType (tySubst0 sig f :: G) step = some sig)
    (hBound : inferKType G bound = some bndTy) :
    inferKType G (.iter f sig u step bound) = some sig := by
  simp only [inferKType, hSig, ↓reduceIte, hU, beq_self_eq_true, hStep, hBound]

private theorem inferKBranches_1 {G : Ctx} {a b : Ty} {s : KTm}
    (hS : inferKType (a :: G) s = some b) :
    inferKBranches G [a] [s] = some [b] := by
  simp only [inferKBranches, hS]

private theorem inferKBranches_2 {G : Ctx} {a1 a2 b1 b2 : Ty} {s1 s2 : KTm}
    (h1 : inferKType (a1 :: G) s1 = some b1)
    (h2 : inferKType (a2 :: G) s2 = some b2) :
    inferKBranches G [a1, a2] [s1, s2] = some [b1, b2] := by
  simp only [inferKBranches, h1, h2]

private theorem inferKType_map1 {G : Ctx} {gTy alpha beta vTy resTy : Ty} {v b : KTm}
    (hPre : (wfTy [alpha].length gTy && [alpha].all isClosed) = true)
    (hV : inferKType G v = some vTy)
    (hB : inferKType (alpha :: G) b = some beta)
    (hIn : (vTy == tyInst [alpha] gTy) = true)
    (hOut : tyInst [beta] gTy = resTy) :
    inferKType G (.map gTy [alpha] v [b]) = some resTy := by
  simp only [inferKType, inferKBranches, hPre, ↓reduceIte, hV, hB, hIn]
  exact congrArg some hOut

private theorem inferKType_map2 {G : Ctx} {gTy a1 a2 b1 b2 vTy resTy : Ty} {v s1 s2 : KTm}
    (hPre : (wfTy [a1, a2].length gTy && [a1, a2].all isClosed) = true)
    (hV : inferKType G v = some vTy)
    (hB1 : inferKType (a1 :: G) s1 = some b1)
    (hB2 : inferKType (a2 :: G) s2 = some b2)
    (hIn : (vTy == tyInst [a1, a2] gTy) = true)
    (hOut : tyInst [b1, b2] gTy = resTy) :
    inferKType G (.map gTy [a1, a2] v [s1, s2]) = some resTy := by
  simp only [inferKType, inferKBranches, hPre, ↓reduceIte, hV, hB1, hB2, hIn]
  exact congrArg some hOut

private theorem checkKFm_eq {G : Ctx} {sig : Ty} {s t : KTm}
    (hS : inferKType G s = some sig)
    (hT : inferKType G t = some sig) :
    checkKFm G (.eq sig s t) = true := by
  simp only [checkKFm, hS, hT, beq_self_eq_true, Bool.and_self]

private theorem checkKFm_sub {G : Ctx} {sig tau : Ty} {s t : KTm}
    (hS : inferKType G s = some sig)
    (hT : inferKType G t = some tau) :
    checkKFm G (.sub sig tau s t) = true := by
  simp only [checkKFm, hS, hT, beq_self_eq_true, Bool.and_self]

private theorem checkKFm_imp {G : Ctx} {a b : KFm}
    (hA : checkKFm G a = true) (hB : checkKFm G b = true) :
    checkKFm G (.imp a b) = true := by
  simp only [checkKFm, hA, hB, Bool.and_self]

private theorem checkKFm_forall {G : Ctx} {sig : Ty} {a : KFm}
    (hC : isClosed sig = true) (hA : checkKFm (sig :: G) a = true) :
    checkKFm G (.forall_ sig a) = true := by
  simp only [checkKFm, hC, hA, Bool.and_self]

private theorem checkKArgs_cons {G : Ctx} {t : KTm} {ts : List KTm} {s : Ty} {ss : List Ty}
    (hT : inferKType G t = some s) (hTs : checkKArgs G ts ss = true) :
    checkKArgs G (t :: ts) (s :: ss) = true := by
  simp only [checkKArgs, hT, beq_self_eq_true, hTs, Bool.and_self]

private theorem ndImpE {G : Ctx} {Delta : List KFm} {a b : KFm}
    (h1 : NDPrv Footprint.muIPV G Delta (.imp a b))
    (h2 : NDPrv Footprint.muIPV G Delta a) :
    NDPrv Footprint.muIPV G Delta b :=
  NDPrv.impE h1 h2 (kfmEqErased_refl a)

private theorem ndInst {G : Ctx} {Delta : List KFm} {s : EnvEntry}
    (hs : SpecValid s) (args : List KTm)
    (hctx : wfCtx G = true := by rfl)
    (hargs : checkKArgs G args s.ctx = true := by rfl) :
    NDPrv s.fp G Delta (kfmInstArgs args s.goal) :=
  ndFromNil Delta (ndInstArgs args hs.1 hs.2.1 hs.2.2 hctx hargs)

private theorem ndInst0 (G : Ctx) {s : EnvEntry}
    (hs : SpecValid s) (args : List KTm)
    (hfp : s.fp = Footprint.muIPV := by rfl)
    (hctx : wfCtx G = true := by rfl)
    (hargs : checkKArgs G args s.ctx = true := by rfl) :
    NDPrv Footprint.muIPV G [] (kfmInstArgs args s.goal) := by
  rw [← hfp]
  exact ndInstArgs args hs.1 hs.2.1 hs.2.2 hctx hargs

private theorem ndEqRw {G : Ctx} {Delta : List KFm} {sig : Ty} {s t : KTm}
    (phi : KFm)
    (hPhi : checkKFm (sig :: G) phi = true)
    (hEq : NDPrv Footprint.muIPV G Delta (.eq sig s t))
    (hS : NDPrv Footprint.muIPV G Delta (kfmSubst0 s phi)) :
    NDPrv Footprint.muIPV G Delta (kfmSubst0 t phi) :=
  NDPrv.eqE hPhi hEq hS (kfmEqErased_refl (kfmSubst0 s phi))

private theorem ndEqSym {G : Ctx} {Delta : List KFm} {sig : Ty} {s t : KTm}
    (hCtx : wfCtx G = true)
    (hS : inferKType G s = some sig)
    (hEq : NDPrv Footprint.muIPV G Delta (.eq sig s t)) :
    NDPrv Footprint.muIPV G Delta (.eq sig t s) := by
  have hSs : inferKType (sig :: G) (ktmShift s) = some sig :=
    inferKType_ren s G (sig :: G) Nat.succ sig hS ctx_cons_succ
  have hMot : checkKFm (sig :: G) (.eq sig (.var 0) (ktmShift s)) = true :=
    checkKFm_eq rfl hSs
  have hSubS : kfmSubst0 s (.eq sig (.var 0) (ktmShift s)) = .eq sig s s := by
    change KFm.eq sig s (ktmSubst0 s (ktmShift s)) = .eq sig s s
    rw [ktmSubst0_ktmShift]
  have hSubT : kfmSubst0 t (.eq sig (.var 0) (ktmShift s)) = .eq sig t s := by
    change KFm.eq sig t (ktmSubst0 t (ktmShift s)) = .eq sig t s
    rw [ktmSubst0_ktmShift]
  have hRefl : NDPrv Footprint.muIPV G Delta (kfmSubst0 s (.eq sig (.var 0) (ktmShift s))) := by
    rw [hSubS]; exact NDPrv.eqI hCtx hS
  have hRes := ndEqRw (.eq sig (.var 0) (ktmShift s)) hMot hEq hRefl
  rwa [hSubT] at hRes

private theorem ndEqTrans {G : Ctx} {Delta : List KFm} {sig : Ty} {s t u : KTm}
    (hS : inferKType G s = some sig)
    (h1 : NDPrv Footprint.muIPV G Delta (.eq sig s t))
    (h2 : NDPrv Footprint.muIPV G Delta (.eq sig t u)) :
    NDPrv Footprint.muIPV G Delta (.eq sig s u) := by
  have hSs : inferKType (sig :: G) (ktmShift s) = some sig :=
    inferKType_ren s G (sig :: G) Nat.succ sig hS ctx_cons_succ
  have hMot : checkKFm (sig :: G) (.eq sig (ktmShift s) (.var 0)) = true :=
    checkKFm_eq hSs rfl
  have hSubT : kfmSubst0 t (.eq sig (ktmShift s) (.var 0)) = .eq sig s t := by
    change KFm.eq sig (ktmSubst0 t (ktmShift s)) t = .eq sig s t
    rw [ktmSubst0_ktmShift]
  have hSubU : kfmSubst0 u (.eq sig (ktmShift s) (.var 0)) = .eq sig s u := by
    change KFm.eq sig (ktmSubst0 u (ktmShift s)) u = .eq sig s u
    rw [ktmSubst0_ktmShift]
  have h1' : NDPrv Footprint.muIPV G Delta (kfmSubst0 t (.eq sig (ktmShift s) (.var 0))) := by
    rwa [hSubT]
  have hRes := ndEqRw (.eq sig (ktmShift s) (.var 0)) hMot h2 h1'
  rwa [hSubU] at hRes

private theorem ndCong1 {G : Ctx} {Delta : List KFm} {sig rho : Ty}
    (tpl : KTm) {s t : KTm}
    (hCtx : wfCtx G = true)
    (hTpl : inferKType (sig :: G) tpl = some rho)
    (hS : inferKType G s = some sig)
    (hEq : NDPrv Footprint.muIPV G Delta (.eq sig s t)) :
    NDPrv Footprint.muIPV G Delta (.eq rho (ktmSubst0 s tpl) (ktmSubst0 t tpl)) := by
  let lhs := ktmSubst0 s tpl
  have hLhs : inferKType G lhs = some rho :=
    inferKType_subst tpl (sig :: G) G (scons s KTm.var) rho hTpl (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; exact hS
      | succ _j =>
          simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢; exact hi)
  have hLhsS : inferKType (sig :: G) (ktmShift lhs) = some rho :=
    inferKType_ren lhs G (sig :: G) Nat.succ rho hLhs ctx_cons_succ
  have hMot : checkKFm (sig :: G) (.eq rho (ktmShift lhs) tpl) = true :=
    checkKFm_eq hLhsS hTpl
  have hSubS : kfmSubst0 s (.eq rho (ktmShift lhs) tpl) = .eq rho lhs lhs := by
    change KFm.eq rho (ktmSubst0 s (ktmShift lhs)) (ktmSubst0 s tpl) = .eq rho lhs lhs
    rw [ktmSubst0_ktmShift]
  have hSubT : kfmSubst0 t (.eq rho (ktmShift lhs) tpl) = .eq rho lhs (ktmSubst0 t tpl) := by
    change KFm.eq rho (ktmSubst0 t (ktmShift lhs)) (ktmSubst0 t tpl) = .eq rho lhs (ktmSubst0 t tpl)
    rw [ktmSubst0_ktmShift]
  have hRefl : NDPrv Footprint.muIPV G Delta (kfmSubst0 s (.eq rho (ktmShift lhs) tpl)) := by
    rw [hSubS]; exact NDPrv.eqI hCtx hLhs
  have hRes := ndEqRw (.eq rho (ktmShift lhs) tpl) hMot hEq hRefl
  rwa [hSubT] at hRes

private theorem ndTwoCases {G : Ctx} (x : KTm) (phi : KFm)
    (hCtx : wfCtx G = true)
    (hX : inferKType G x = some tyTwo)
    (hPhi : checkKFm (tyTwo :: G) phi = true)
    (hFF : NDPrv Footprint.muIPV G [] (kfmSubst0 ktmFF phi))
    (hTT : NDPrv Footprint.muIPV G [] (kfmSubst0 ktmTT phi)) :
    NDPrv Footprint.muIPV G [] (kfmSubst0 x phi) := by
  have hArgs : checkKArgs G [x] [tyTwo] = true := checkKArgs_cons hX rfl
  have hOr : NDPrv Footprint.muIPV G [] (.or (.eq tyTwo x ktmFF) (.eq tyTwo x ktmTT)) :=
    ndInst h_two_cases [x] hCtx hArgs
  have hL : NDPrv Footprint.muIPV G [.eq tyTwo x ktmFF] (kfmSubst0 x phi) :=
    ndEqRw phi hPhi (ndEqSym hCtx hX (NDPrv.hyp hCtx (idx := 0) rfl)) (ndFromNil _ hFF)
  have hR : NDPrv Footprint.muIPV G [.eq tyTwo x ktmTT] (kfmSubst0 x phi) :=
    ndEqRw phi hPhi (ndEqSym hCtx hX (NDPrv.hyp hCtx (idx := 0) rfl)) (ndFromNil _ hTT)
  exact NDPrv.orE hOr hL hR (kfmEqErased_refl _)

private theorem ndN1Ind {G : Ctx} (u : KTm) (phi : KFm)
    (hCtx : wfCtx G = true)
    (hU : inferKType G u = some tyN1)
    (hPhi : checkKFm (tyN1 :: G) phi = true)
    (hD0 : isDelta0 phi = true)
    (hBase : NDPrv Footprint.muIPV G [] (kfmSubst0 ktmZeroN1 phi))
    (hStep : NDPrv Footprint.muIPV (tyN1 :: G) []
               (.imp phi (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi))) :
    NDPrv Footprint.muIPV G [] (kfmSubst0 u phi) := by
  let G1 := tyN1 :: G
  have hN1C : isClosed tyN1 = true := rfl
  have hCtx1 : wfCtx G1 = true := by simp only [G1, wfCtx, List.all_cons, hN1C, hCtx, Bool.and_self]
  have hU1 : inferKType G1 (ktmShift u) = some tyN1 :=
    inferKType_ren u G G1 Nat.succ tyN1 hU ctx_cons_succ
  let bndFm := KFm.sub tyN1 tyN1 (.var 0) (ktmShift u)
  have hWfBnd : checkKFm G1 bndFm = true := checkKFm_sub rfl hU1
  let phi1 := kfmRen (upRen Nat.succ) phi
  have hPhi1 : checkKFm (tyN1 :: G1) phi1 = true :=
    checkKFm_ren phi G1 (tyN1 :: G1) (upRen Nat.succ) hPhi (upRen_ctx ctx_cons_succ)
  let ihFm := indHypAnte .intuitionistic tyN1 phi
  have hWfIh : checkKFm G1 ihFm = true :=
    checkKFm_forall hN1C (checkKFm_imp (checkKFm_sub rfl rfl) hPhi1)
  let Delta1 : List KFm := [ihFm, bndFm]
  have hCases : NDPrv Footprint.muIPV G1 Delta1 s_n1_cases.goal :=
    ndInst h_n1_cases [.var 0] hCtx1 rfl
  -- Base branch: .var 0 = 0
  have hLeft : NDPrv Footprint.muIPV G1 (.eq tyN1 (.var 0) ktmZeroN1 :: Delta1) phi := by
    have hBW : NDPrv Footprint.muIPV G1 [] (kfmShift (kfmSubst0 ktmZeroN1 phi)) :=
      NDPrv.weak hN1C hBase
    have hEq1 : kfmSubst0 ktmZeroN1 phi1 = kfmShift (kfmSubst0 ktmZeroN1 phi) := by
      unfold kfmSubst0 phi1 kfmShift
      rw [kfmSubst_ren, kfmRen_subst]
      apply kfmSubst_ext; intro i; cases i <;> rfl
    have hEq2 : kfmSubst0 (.var 0) phi1 = phi := by
      unfold kfmSubst0 phi1
      rw [kfmSubst_ren]
      calc kfmSubst (fun i => scons (.var 0) KTm.var (upRen Nat.succ i)) phi
          = kfmSubst KTm.var phi := kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
        _ = phi := kfmSubst_id phi
    have hBW' : NDPrv Footprint.muIPV G1 (.eq tyN1 (.var 0) ktmZeroN1 :: Delta1) (kfmSubst0 ktmZeroN1 phi1) := by
      rw [hEq1]; exact ndFromNil _ hBW
    have hRes := ndEqRw phi1 hPhi1 (ndEqSym hCtx1 rfl (NDPrv.hyp hCtx1 (idx := 0) rfl)) hBW'
    rwa [hEq2] at hRes
  -- Step branch: exists y, y <= out(.var 1) /\ .var 1 = succ(y)
  let exBody := KFm.and (.sub tyN1 (unfoldMu fN1) (.var 0) (.out (.var 1)))
                        (.eq tyN1 (.var 1) (ktmSucc (.var 0)))
  have hRight : NDPrv Footprint.muIPV G1 (.exists_ tyN1 exBody :: Delta1) phi := by
    let G2 := tyN1 :: G1
    have hCtx2 : wfCtx G2 = true := by simp only [G2, wfCtx, List.all_cons, hN1C, hCtx1, Bool.and_self]
    let Delta2 : List KFm := exBody :: (.exists_ tyN1 exBody :: Delta1).map kfmShift
    have hHypIh : NDPrv Footprint.muIPV G2 Delta2 (kfmShift ihFm) :=
      NDPrv.hyp hCtx2 (idx := 2) rfl
    have hForallY := NDPrv.forallE (t := .var 0) rfl hHypIh
    have hForallYEq :
        kfmSubst0 (.var 0) (.imp (.sub tyN1 (unfoldMu fN1) (.var 0) (.out (.var 2))) (kfmRen (upRen Nat.succ) phi1))
        = .imp (.sub tyN1 (unfoldMu fN1) (.var 0) (.out (.var 1))) phi1 := by
      have hC : kfmSubst0 (.var 0) (kfmRen (upRen Nat.succ) phi1) = phi1 := by
        unfold kfmSubst0
        rw [kfmSubst_ren]
        calc kfmSubst (fun i => scons (.var 0) KTm.var (upRen Nat.succ i)) phi1
            = kfmSubst KTm.var phi1 := kfmSubst_ext phi1 _ _ (fun i => by cases i <;> rfl)
          _ = phi1 := kfmSubst_id phi1
      change KFm.imp (.sub tyN1 (unfoldMu fN1) (.var 0) (.out (.var 1)))
                     (kfmSubst0 (.var 0) (kfmRen (upRen Nat.succ) phi1)) = _
      rw [hC]
    have hForallY' : NDPrv Footprint.muIPV G2 Delta2 (.imp (.sub tyN1 (unfoldMu fN1) (.var 0) (.out (.var 1))) phi1) := by
      rwa [← hForallYEq]
    have hIH : NDPrv Footprint.muIPV G2 Delta2 phi1 :=
      ndImpE hForallY' (NDPrv.andE1 (NDPrv.hyp hCtx2 (idx := 0) rfl))
    have hWfStep : checkKFm G1 (.imp phi (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi)) = true := by
      have h2 : checkKFm G1 (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi) = true :=
        checkKFm_subst phi G1 G1 _ hPhi (fun i _a hi => by
          cases i with
          | zero =>
              simp only [G1, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; rfl
          | succ _j =>
              simp only [G1, scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
      exact checkKFm_imp hPhi h2
    let sub2 : Nat → KTm := scons (.var 0) (fun i => .var (i + 2))
    have hStep2 := ndSubstGen G1 G2 sub2 _ hCtx1 hWfStep hStep hCtx2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [G1, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; rfl
      | succ _j =>
          simp only [G1, G2, sub2, scons, inferKType, List.getElem?_cons_succ] at hi ⊢
          exact hi)
    have hStep2Eq :
        kfmSubst sub2 (.imp phi (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi))
        = .imp phi1 (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 2))) phi) := by
      have hA : kfmSubst sub2 phi = phi1 := by
        unfold phi1; rw [kfmRen_as_subst]
        exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
      have hB : kfmSubst sub2 (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi)
          = kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 2))) phi := by
        rw [kfmSubst_comp]
        exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
      simp only [kfmSubst, hA, hB]
    have hStep2' : NDPrv Footprint.muIPV G2 Delta2
        (.imp phi1 (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 2))) phi)) := by
      rw [← hStep2Eq]; exact ndFromNil _ hStep2
    have hSuccY := ndImpE hStep2' hIH
    let phi2 := kfmRen (scons 0 (fun i => i + 2)) phi
    have hPhi2 : checkKFm (tyN1 :: G2) phi2 = true :=
      checkKFm_ren phi G1 (tyN1 :: G2) (scons 0 (fun i => i + 2)) hPhi (fun i _a hi => by
        cases i with
        | zero =>
            simp only [G1, scons, List.getElem?_cons_zero] at hi ⊢
            exact hi
        | succ _j =>
            simp only [G1, G2, scons, List.getElem?_cons_succ] at hi ⊢
            exact hi)
    have hP2A : kfmSubst0 (ktmSucc (.var 0)) phi2 = kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 2))) phi := by
      unfold kfmSubst0 phi2; rw [kfmSubst_ren]
      exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
    have hP2B : kfmSubst0 (.var 1) phi2 = kfmShift phi := by
      unfold kfmSubst0 phi2 kfmShift; rw [kfmSubst_ren, kfmRen_as_subst]
      exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
    have hSuccY' : NDPrv Footprint.muIPV G2 Delta2 (kfmSubst0 (ktmSucc (.var 0)) phi2) := by
      rwa [hP2A]
    have hBodyR := ndEqRw phi2 hPhi2 (ndEqSym hCtx2 rfl (NDPrv.andE2 (NDPrv.hyp hCtx2 (idx := 0) rfl))) hSuccY'
    rw [hP2B] at hBodyR
    exact NDPrv.existsE hN1C hPhi (NDPrv.hyp hCtx1 (idx := 0) rfl) hBodyR (kfmEqErased_refl _)
  have hStepAll : NDPrv Footprint.muIPV G [] (kfmBForallSub tyN1 tyN1 u (.imp ihFm phi)) :=
    NDPrv.forallI hN1C (NDPrv.impI hWfBnd (NDPrv.impI hWfIh (NDPrv.orE hCases hLeft hRight (kfmEqErased_refl _))))
  have hIndAx : NDPrv Footprint.muIPV G [] (mkSubIndFm .intuitionistic tyN1 tyN1 u phi) :=
    NDPrv.ax hCtx (a := .subInd .intuitionistic tyN1 u phi)
      (by simp only [checkKAxiom, hN1C, ↓reduceIte, hU, hPhi, hD0, Bool.and_self]; rfl)
  have hAll := ndImpE hIndAx hStepAll
  have hAtU := NDPrv.forallE hU hAll
  have hAtUEq : kfmSubst0 u (.imp (.sub tyN1 tyN1 (.var 0) (ktmShift u)) phi)
      = .imp (.sub tyN1 tyN1 u u) (kfmSubst0 u phi) := by
    change KFm.imp (.sub tyN1 tyN1 u (ktmSubst0 u (ktmShift u))) (kfmSubst0 u phi) = _
    rw [ktmSubst0_ktmShift]
  rw [hAtUEq] at hAtU
  exact ndImpE hAtU (ndInst h_n1_refl [u] hCtx (checkKArgs_cons hU rfl))

private theorem inferKType_cons_con {C : Ctx} {h t : KTm}
    (hh : inferKType C h = some tyCon2_4) (ht : inferKType C t = some tyCSP2_4) :
    inferKType C (ktmCons tyCon2_4 h t) = some tyCSP2_4 := by
  have hInr : inferKType C (.inr .one (.prod tyCon2_4 tyCSP2_4) (.pair h t)) =
      some (.sum .one (.prod tyCon2_4 tyCSP2_4)) :=
    inferKType_inr rfl (inferKType_pair hh ht)
  simp only [ktmCons, inferKType, hInr]
  rfl

private theorem ndCSPInd {G : Ctx} (u : KTm) (phi : KFm)
    (hCtx : wfCtx G = true)
    (hU : inferKType G u = some tyCSP2_4)
    (hPhi : checkKFm (tyCSP2_4 :: G) phi = true)
    (hD0 : isDelta0 phi = true)
    (hNil : NDPrv Footprint.muIPV G [] (kfmSubst0 (ktmNil tyCon2_4) phi))
    (hCons : NDPrv Footprint.muIPV (tyCSP2_4 :: tyCon2_4 :: G) []
               (.imp (kfmRen (upRen Nat.succ) phi)
                     (kfmSubst (scons (ktmCons tyCon2_4 (.var 1) (.var 0)) (fun i => .var (i + 2))) phi))) :
    NDPrv Footprint.muIPV G [] (kfmSubst0 u phi) := by
  let listTy := tyCSP2_4
  let elemTy := tyCon2_4
  let prodHL := Ty.prod elemTy listTy
  let unfLst := unfoldMu (fList elemTy)
  let G1 := listTy :: G
  have hLC : isClosed tyCSP2_4 = true := rfl
  have hEC : isClosed elemTy = true := rfl
  have hPC : isClosed prodHL = true := rfl
  have hCtx1 : wfCtx G1 = true := by simp only [G1, listTy, wfCtx, List.all_cons, hLC, hCtx, Bool.and_self]
  have hU1 : inferKType G1 (ktmShift u) = some listTy :=
    inferKType_ren u G G1 Nat.succ listTy hU ctx_cons_succ
  let bndFm := KFm.sub listTy listTy (.var 0) (ktmShift u)
  have hWfBnd : checkKFm G1 bndFm = true := checkKFm_sub rfl hU1
  let phi1 := kfmRen (upRen Nat.succ) phi
  have hPhi1 : checkKFm (listTy :: G1) phi1 = true :=
    checkKFm_ren phi G1 (listTy :: G1) (upRen Nat.succ) hPhi (upRen_ctx ctx_cons_succ)
  let ihFm := indHypAnte .intuitionistic listTy phi
  have hWfIh : checkKFm G1 ihFm = true :=
    checkKFm_forall hLC (checkKFm_imp (checkKFm_sub rfl rfl) hPhi1)
  let Delta1 : List KFm := [ihFm, bndFm]
  have hCases : NDPrv Footprint.muIPV G1 Delta1 s_csp_cases.goal :=
    ndInst h_csp_cases [.var 0] hCtx1 rfl
  -- Nil branch: .var 0 = nil
  have hLeft : NDPrv Footprint.muIPV G1 (.eq listTy (.var 0) (ktmNil elemTy) :: Delta1) phi := by
    have hNW : NDPrv Footprint.muIPV G1 [] (kfmShift (kfmSubst0 (ktmNil elemTy) phi)) :=
      NDPrv.weak hLC hNil
    have hEq1 : kfmSubst0 (ktmNil elemTy) phi1 = kfmShift (kfmSubst0 (ktmNil elemTy) phi) := by
      unfold kfmSubst0 phi1 kfmShift
      rw [kfmSubst_ren, kfmRen_subst]
      apply kfmSubst_ext; intro i; cases i <;> rfl
    have hEq2 : kfmSubst0 (.var 0) phi1 = phi := by
      unfold kfmSubst0 phi1
      rw [kfmSubst_ren]
      calc kfmSubst (fun i => scons (.var 0) KTm.var (upRen Nat.succ i)) phi
          = kfmSubst KTm.var phi := kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
        _ = phi := kfmSubst_id phi
    have hNW' : NDPrv Footprint.muIPV G1 (.eq listTy (.var 0) (ktmNil elemTy) :: Delta1)
        (kfmSubst0 (ktmNil elemTy) phi1) := by
      rw [hEq1]; exact ndFromNil _ hNW
    have hRes := ndEqRw phi1 hPhi1 (ndEqSym hCtx1 rfl (NDPrv.hyp hCtx1 (idx := 0) rfl)) hNW'
    rwa [hEq2] at hRes
  -- Cons branch: exists p : prodHL, snd p <= out(.var 1) /\ .var 1 = cons(fst p, snd p)
  let exBody := KFm.and (.sub listTy unfLst (.snd (.var 0)) (.out (.var 1)))
                        (.eq listTy (.var 1) (ktmCons elemTy (.fst (.var 0)) (.snd (.var 0))))
  have hRight : NDPrv Footprint.muIPV G1 (.exists_ prodHL exBody :: Delta1) phi := by
    let G2 := prodHL :: G1
    have hCtx2 : wfCtx G2 = true := by simp only [G2, wfCtx, List.all_cons, hPC, hCtx1, Bool.and_self]
    let Delta2 : List KFm := exBody :: (.exists_ prodHL exBody :: Delta1).map kfmShift
    have hHypIh : NDPrv Footprint.muIPV G2 Delta2 (kfmShift ihFm) :=
      NDPrv.hyp hCtx2 (idx := 2) rfl
    have hForallT := NDPrv.forallE (t := .snd (.var 0)) rfl hHypIh
    let phiSnd := kfmSubst (scons (.snd (.var 0)) (fun i => .var (i + 2))) phi
    have hForallTEq :
        kfmSubst0 (.snd (.var 0)) (.imp (.sub listTy unfLst (.var 0) (.out (.var 2))) (kfmRen (upRen Nat.succ) phi1))
        = .imp (.sub listTy unfLst (.snd (.var 0)) (.out (.var 1))) phiSnd := by
      have hC : kfmSubst0 (.snd (.var 0)) (kfmRen (upRen Nat.succ) phi1) = phiSnd := by
        unfold kfmSubst0 phi1 phiSnd
        rw [kfmRen_comp, kfmSubst_ren]
        exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
      change KFm.imp (.sub listTy unfLst (.snd (.var 0)) (.out (.var 1)))
                     (kfmSubst0 (.snd (.var 0)) (kfmRen (upRen Nat.succ) phi1)) = _
      rw [hC]
    have hForallT' : NDPrv Footprint.muIPV G2 Delta2
        (.imp (.sub listTy unfLst (.snd (.var 0)) (.out (.var 1))) phiSnd) := by
      rwa [← hForallTEq]
    have hIH : NDPrv Footprint.muIPV G2 Delta2 phiSnd :=
      ndImpE hForallT' (NDPrv.andE1 (NDPrv.hyp hCtx2 (idx := 0) rfl))
    let Gc := listTy :: elemTy :: G
    have hCtxC : wfCtx Gc = true := by
      simp only [Gc, listTy, wfCtx, List.all_cons, hLC, hEC, hCtx, Bool.and_self]
    have hWfCons : checkKFm Gc
        (.imp phi1 (kfmSubst (scons (ktmCons elemTy (.var 1) (.var 0)) (fun i => .var (i + 2))) phi)) = true := by
      have h1 : checkKFm Gc phi1 = true :=
        checkKFm_ren phi G1 Gc (upRen Nat.succ) hPhi (upRen_ctx ctx_cons_succ)
      have h2 : checkKFm Gc (kfmSubst (scons (ktmCons elemTy (.var 1) (.var 0)) (fun i => .var (i + 2))) phi) = true :=
        checkKFm_subst phi G1 Gc _ hPhi (fun i _a hi => by
          cases i with
          | zero =>
              simp only [G1, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              exact inferKType_cons_con rfl rfl
          | succ _j =>
              simp only [G1, Gc, scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
      exact checkKFm_imp h1 h2
    let sub2 : Nat → KTm := scons (.snd (.var 0)) (scons (.fst (.var 0)) (fun i => .var (i + 2)))
    have hCons2 := ndSubstGen Gc G2 sub2 _ hCtxC hWfCons hCons hCtx2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [Gc, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; rfl
      | succ j =>
          cases j with
          | zero =>
              simp only [Gc, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; rfl
          | succ _k =>
              simp only [Gc, G2, G1, sub2, scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
    let consP := ktmCons elemTy (.fst (.var 0)) (.snd (.var 0))
    have hCons2Eq :
        kfmSubst sub2 (.imp phi1 (kfmSubst (scons (ktmCons elemTy (.var 1) (.var 0)) (fun i => .var (i + 2))) phi))
        = .imp phiSnd (kfmSubst (scons consP (fun i => .var (i + 2))) phi) := by
      have hA : kfmSubst sub2 phi1 = phiSnd := by
        unfold phi1 phiSnd; rw [kfmSubst_ren]
        exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
      have hB : kfmSubst sub2 (kfmSubst (scons (ktmCons elemTy (.var 1) (.var 0)) (fun i => .var (i + 2))) phi)
          = kfmSubst (scons consP (fun i => .var (i + 2))) phi := by
        rw [kfmSubst_comp]
        exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
      simp only [kfmSubst, hA, hB]
    have hCons2' : NDPrv Footprint.muIPV G2 Delta2
        (.imp phiSnd (kfmSubst (scons consP (fun i => .var (i + 2))) phi)) := by
      rw [← hCons2Eq]; exact ndFromNil _ hCons2
    have hPhiConsP := ndImpE hCons2' hIH
    let phi2 := kfmRen (scons 0 (fun i => i + 2)) phi
    have hPhi2 : checkKFm (listTy :: G2) phi2 = true :=
      checkKFm_ren phi G1 (listTy :: G2) (scons 0 (fun i => i + 2)) hPhi (fun i _a hi => by
        cases i with
        | zero =>
            simp only [G1, scons, List.getElem?_cons_zero] at hi ⊢
            exact hi
        | succ _j =>
            simp only [G1, G2, scons, List.getElem?_cons_succ] at hi ⊢
            exact hi)
    have hP2A : kfmSubst0 consP phi2 = kfmSubst (scons consP (fun i => .var (i + 2))) phi := by
      unfold kfmSubst0 phi2; rw [kfmSubst_ren]
      exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
    have hP2B : kfmSubst0 (.var 1) phi2 = kfmShift phi := by
      unfold kfmSubst0 phi2 kfmShift; rw [kfmSubst_ren, kfmRen_as_subst]
      exact kfmSubst_ext phi _ _ (fun i => by cases i <;> rfl)
    have hPhiConsP' : NDPrv Footprint.muIPV G2 Delta2 (kfmSubst0 consP phi2) := by
      rwa [hP2A]
    have hBodyR := ndEqRw phi2 hPhi2 (ndEqSym hCtx2 rfl (NDPrv.andE2 (NDPrv.hyp hCtx2 (idx := 0) rfl))) hPhiConsP'
    rw [hP2B] at hBodyR
    exact NDPrv.existsE hPC hPhi (NDPrv.hyp hCtx1 (idx := 0) rfl) hBodyR (kfmEqErased_refl _)
  have hStepAll : NDPrv Footprint.muIPV G [] (kfmBForallSub listTy listTy u (.imp ihFm phi)) :=
    NDPrv.forallI hLC (NDPrv.impI hWfBnd (NDPrv.impI hWfIh (NDPrv.orE hCases hLeft hRight (kfmEqErased_refl _))))
  have hIndAx : NDPrv Footprint.muIPV G [] (mkSubIndFm .intuitionistic listTy listTy u phi) :=
    NDPrv.ax hCtx (a := .subInd .intuitionistic tyCSP2_4 u phi)
      (by simp only [checkKAxiom, hLC, ↓reduceIte, hU, hPhi, hD0, Bool.and_self]; rfl)
  have hAll := ndImpE hIndAx hStepAll
  have hAtU := NDPrv.forallE hU hAll
  have hAtUEq : kfmSubst0 u (.imp (.sub listTy listTy (.var 0) (ktmShift u)) phi)
      = .imp (.sub listTy listTy u u) (kfmSubst0 u phi) := by
    change KFm.imp (.sub listTy listTy u (ktmSubst0 u (ktmShift u))) (kfmSubst0 u phi) = _
    rw [ktmSubst0_ktmShift]
  rw [hAtUEq] at hAtU
  exact ndImpE hAtU (ndInst h_csp_refl [u] hCtx (checkKArgs_cons hU rfl))

-- Polymorphic map-identity on `tyTwo`, `tyN1`, `tyCon2_4` and O(1) `tyCSP2_4` iterator unfolding
private theorem ndMapIdTwo {G : Ctx} (beta : Ty) (b x : KTm)
    (hCtx : wfCtx G = true)
    (hB : inferKType (tyCSP2_4 :: G) b = some beta)
    (hX : inferKType G x = some tyTwo) :
    NDPrv Footprint.muIPV G [] (.eq tyTwo (.map tyTwo [tyCSP2_4] x [b]) x) := by
  let b1 := ktmRen (upRen Nat.succ) b
  have hB1 : inferKType (tyCSP2_4 :: tyTwo :: G) b1 = some beta :=
    inferKType_ren b (tyCSP2_4 :: G) (tyCSP2_4 :: tyTwo :: G) (upRen Nat.succ) beta hB
      (upRen_ctx ctx_cons_succ)
  let phi := KFm.eq tyTwo (.map tyTwo [tyCSP2_4] (.var 0) [b1]) (.var 0)
  have hPhi : checkKFm (tyTwo :: G) phi = true :=
    checkKFm_eq (inferKType_map1 rfl rfl hB1 rfl rfl) rfl
  have hBr : inferKBranches G [tyCSP2_4] [b] = some [beta] := inferKBranches_1 hB
  have hSubPhi : ∀ u, kfmSubst0 u phi = .eq tyTwo (.map tyTwo [tyCSP2_4] u [b]) u := by
    intro u
    change KFm.eq tyTwo (.map tyTwo [tyCSP2_4] u [ktmSubst (upKtm (scons u KTm.var)) b1]) u = _
    rw [ktmSubst_up_lift1]
  have hMapOneTy : inferKType G (.map .one [tyCSP2_4] .unit [b]) = some .one :=
    inferKType_map1 rfl rfl hB rfl rfl
  have hOne : NDPrv Footprint.muIPV G [] (.eq .one (.map .one [tyCSP2_4] .unit [b]) .unit) :=
    NDPrv.ax hCtx (a := .d5One [tyCSP2_4] [b]) (by simp only [checkKAxiom, hBr]; rfl)
  have hFF0 : NDPrv Footprint.muIPV G [] (.eq tyTwo (.map tyTwo [tyCSP2_4] ktmFF [b]) ktmFF) := by
    have hMapFFTy : inferKType G (.map tyTwo [tyCSP2_4] ktmFF [b]) = some tyTwo :=
      inferKType_map1 rfl rfl hB rfl rfl
    have hSumL : NDPrv Footprint.muIPV G []
        (.eq tyTwo (.map tyTwo [tyCSP2_4] ktmFF [b]) (.inl .one .one (.map .one [tyCSP2_4] .unit [b]))) :=
      NDPrv.ax hCtx (a := .d5SumL .one .one [tyCSP2_4] [b] .unit) (by simp only [checkKAxiom, hBr]; rfl)
    exact ndImpE
      (ndImpE (ndInst h_map_two_ff [.map tyTwo [tyCSP2_4] ktmFF [b], .map .one [tyCSP2_4] .unit [b]] hCtx
                (checkKArgs_cons hMapFFTy (checkKArgs_cons hMapOneTy rfl))) hSumL) hOne
  have hTT0 : NDPrv Footprint.muIPV G [] (.eq tyTwo (.map tyTwo [tyCSP2_4] ktmTT [b]) ktmTT) := by
    have hMapTTTy : inferKType G (.map tyTwo [tyCSP2_4] ktmTT [b]) = some tyTwo :=
      inferKType_map1 rfl rfl hB rfl rfl
    have hSumR : NDPrv Footprint.muIPV G []
        (.eq tyTwo (.map tyTwo [tyCSP2_4] ktmTT [b]) (.inr .one .one (.map .one [tyCSP2_4] .unit [b]))) :=
      NDPrv.ax hCtx (a := .d5SumR .one .one [tyCSP2_4] [b] .unit) (by simp only [checkKAxiom, hBr]; rfl)
    exact ndImpE
      (ndImpE (ndInst h_map_two_tt [.map tyTwo [tyCSP2_4] ktmTT [b], .map .one [tyCSP2_4] .unit [b]] hCtx
                (checkKArgs_cons hMapTTTy (checkKArgs_cons hMapOneTy rfl))) hSumR) hOne
  have hFF : NDPrv Footprint.muIPV G [] (kfmSubst0 ktmFF phi) := by rw [hSubPhi]; exact hFF0
  have hTT : NDPrv Footprint.muIPV G [] (kfmSubst0 ktmTT phi) := by rw [hSubPhi]; exact hTT0
  have hRes := ndTwoCases x phi hCtx hX hPhi hFF hTT
  rwa [hSubPhi] at hRes

private theorem ndMapIdN1 {G : Ctx} (beta : Ty) (b x : KTm)
    (hCtx : wfCtx G = true)
    (hB : inferKType (tyCSP2_4 :: G) b = some beta)
    (hX : inferKType G x = some tyN1) :
    NDPrv Footprint.muIPV G [] (.eq tyN1 (.map tyN1 [tyCSP2_4] x [b]) x) := by
  let b1 := ktmRen (upRen Nat.succ) b
  have hB1 : inferKType (tyCSP2_4 :: tyN1 :: G) b1 = some beta :=
    inferKType_ren b (tyCSP2_4 :: G) (tyCSP2_4 :: tyN1 :: G) (upRen Nat.succ) beta hB
      (upRen_ctx ctx_cons_succ)
  let phi := KFm.eq tyN1 (.map tyN1 [tyCSP2_4] (.var 0) [b1]) (.var 0)
  have hMapVar0_0 : inferKType (tyN1 :: G) (.map tyN1 [tyCSP2_4] (.var 0) [b1]) = some tyN1 :=
    inferKType_map1 rfl rfl hB1 rfl rfl
  have hPhi : checkKFm (tyN1 :: G) phi = true := checkKFm_eq hMapVar0_0 rfl
  have hSubPhi : ∀ u, kfmSubst0 u phi = .eq tyN1 (.map tyN1 [tyCSP2_4] u [b]) u := by
    intro u
    change KFm.eq tyN1 (.map tyN1 [tyCSP2_4] u [ktmSubst (upKtm (scons u KTm.var)) b1]) u = _
    rw [ktmSubst_up_lift1]
  have hBr : inferKBranches G [tyCSP2_4] [b] = some [beta] := inferKBranches_1 hB
  let oAlphas : List Ty := [tyN1, tyCSP2_4]
  let oBs0 : List KTm := [.map tyN1 [tyCSP2_4] (.var 0) [b1], b]
  have hOBr0 : inferKBranches G oAlphas oBs0 = some [tyN1, beta] :=
    inferKBranches_2 hMapVar0_0 hB
  let v0 := KTm.inl .one tyN1 .unit
  have hBase0 : NDPrv Footprint.muIPV G [] (.eq tyN1 (.map tyN1 [tyCSP2_4] ktmZeroN1 [b]) ktmZeroN1) := by
    have hMu : NDPrv Footprint.muIPV G []
        (.eq tyN1 (.map tyN1 [tyCSP2_4] ktmZeroN1 [b]) (.in_ fN1 (.map fN1 oAlphas v0 oBs0))) :=
      NDPrv.ax hCtx (a := .d5Mu fN1 [tyCSP2_4] [b] v0) (by simp only [checkKAxiom, hBr]; rfl)
    have hSumL : NDPrv Footprint.muIPV G []
        (.eq (.sum .one tyN1) (.map fN1 oAlphas v0 oBs0) (.inl .one tyN1 (.map .one oAlphas .unit oBs0))) :=
      NDPrv.ax hCtx (a := .d5SumL .one (.var 0) oAlphas oBs0 .unit) (by simp only [checkKAxiom, hOBr0]; rfl)
    have hOne : NDPrv Footprint.muIPV G [] (.eq .one (.map .one oAlphas .unit oBs0) .unit) :=
      NDPrv.ax hCtx (a := .d5One oAlphas oBs0) (by simp only [checkKAxiom, hOBr0]; rfl)
    have hT1 : inferKType G (.map tyN1 [tyCSP2_4] ktmZeroN1 [b]) = some tyN1 :=
      inferKType_map1 rfl rfl hB rfl rfl
    have hT2 : inferKType G (.map fN1 oAlphas v0 oBs0) = some (.sum .one tyN1) :=
      inferKType_map2 rfl rfl hMapVar0_0 hB rfl rfl
    have hT3 : inferKType G (.map .one oAlphas .unit oBs0) = some .one :=
      inferKType_map2 rfl rfl hMapVar0_0 hB rfl rfl
    exact ndImpE
      (ndImpE
        (ndImpE (ndInst h_map_n1_zero
                  [.map tyN1 [tyCSP2_4] ktmZeroN1 [b], .map fN1 oAlphas v0 oBs0, .map .one oAlphas .unit oBs0]
                  hCtx (checkKArgs_cons hT1 (checkKArgs_cons hT2 (checkKArgs_cons hT3 rfl)))) hMu) hSumL) hOne
  have hBase : NDPrv Footprint.muIPV G [] (kfmSubst0 ktmZeroN1 phi) := by rw [hSubPhi]; exact hBase0
  let G1 := tyN1 :: G
  have hN1C : isClosed tyN1 = true := rfl
  have hCtx1 : wfCtx G1 = true := by simp only [G1, wfCtx, List.all_cons, hN1C, hCtx, Bool.and_self]
  let b2 := ktmRen (upRen Nat.succ) b1
  have hB2 : inferKType (tyCSP2_4 :: tyN1 :: G1) b2 = some beta :=
    inferKType_ren b1 (tyCSP2_4 :: G1) (tyCSP2_4 :: tyN1 :: G1) (upRen Nat.succ) beta hB1
      (upRen_ctx ctx_cons_succ)
  have hBr1 : inferKBranches G1 [tyCSP2_4] [b1] = some [beta] := inferKBranches_1 hB1
  have hMapVar0_1 : inferKType (tyN1 :: G1) (.map tyN1 [tyCSP2_4] (.var 0) [b2]) = some tyN1 :=
    inferKType_map1 rfl rfl hB2 rfl rfl
  let oBs1 : List KTm := [.map tyN1 [tyCSP2_4] (.var 0) [b2], b1]
  have hOBr1 : inferKBranches G1 oAlphas oBs1 = some [tyN1, beta] :=
    inferKBranches_2 hMapVar0_1 hB1
  let vk := KTm.inr .one tyN1 (.var 0)
  have hStep0 : NDPrv Footprint.muIPV G1 []
      (.imp phi (.eq tyN1 (.map tyN1 [tyCSP2_4] (ktmSucc (.var 0)) [b1]) (ktmSucc (.var 0)))) := by
    have hMu : NDPrv Footprint.muIPV G1 [phi]
        (.eq tyN1 (.map tyN1 [tyCSP2_4] (ktmSucc (.var 0)) [b1]) (.in_ fN1 (.map fN1 oAlphas vk oBs1))) :=
      NDPrv.ax hCtx1 (a := .d5Mu fN1 [tyCSP2_4] [b1] vk) (by simp only [checkKAxiom, hBr1]; rfl)
    have hSumR : NDPrv Footprint.muIPV G1 [phi]
        (.eq (.sum .one tyN1) (.map fN1 oAlphas vk oBs1) (.inr .one tyN1 (.map (.var 0) oAlphas (.var 0) oBs1))) :=
      NDPrv.ax hCtx1 (a := .d5SumR .one (.var 0) oAlphas oBs1 (.var 0)) (by simp only [checkKAxiom, hOBr1]; rfl)
    have hVarEq : ktmSubst0 (.var 0) (.map tyN1 [tyCSP2_4] (.var 0) [b2]) = .map tyN1 [tyCSP2_4] (.var 0) [b1] := by
      change KTm.map tyN1 [tyCSP2_4] (.var 0) [ktmSubst (upKtm (scons (.var 0) KTm.var)) b2] = _
      rw [ktmSubst_up_lift1]
    have hVar : NDPrv Footprint.muIPV G1 [phi]
        (.eq tyN1 (.map (.var 0) oAlphas (.var 0) oBs1) (.map tyN1 [tyCSP2_4] (.var 0) [b1])) := by
      rw [← hVarEq]
      exact NDPrv.ax hCtx1 (a := .d5Var oAlphas oBs1 0 (.var 0)) (by simp only [checkKAxiom, hOBr1]; rfl)
    have hT1 : inferKType G1 (.map tyN1 [tyCSP2_4] (ktmSucc (.var 0)) [b1]) = some tyN1 :=
      inferKType_map1 rfl rfl hB1 rfl rfl
    have hT2 : inferKType G1 (.map fN1 oAlphas vk oBs1) = some (.sum .one tyN1) :=
      inferKType_map2 rfl rfl hMapVar0_1 hB1 rfl rfl
    have hT3 : inferKType G1 (.map (.var 0) oAlphas (.var 0) oBs1) = some tyN1 :=
      inferKType_map2 rfl rfl hMapVar0_1 hB1 rfl rfl
    have hT4 : inferKType G1 (.map tyN1 [tyCSP2_4] (.var 0) [b1]) = some tyN1 := hMapVar0_0
    have hBody :=
      ndImpE
        (ndImpE
          (ndImpE
            (ndImpE (ndInst h_map_n1_succ
                      [.map tyN1 [tyCSP2_4] (ktmSucc (.var 0)) [b1], .map fN1 oAlphas vk oBs1,
                       .map (.var 0) oAlphas (.var 0) oBs1, .map tyN1 [tyCSP2_4] (.var 0) [b1], .var 0]
                      hCtx1 (checkKArgs_cons hT1 (checkKArgs_cons hT2 (checkKArgs_cons hT3 (checkKArgs_cons hT4 rfl)))))
                    hMu) hSumR) hVar)
        (NDPrv.hyp hCtx1 (idx := 0) rfl)
    exact NDPrv.impI hPhi hBody
  have hStepGoalEq :
      kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi
      = .eq tyN1 (.map tyN1 [tyCSP2_4] (ktmSucc (.var 0)) [b1]) (ktmSucc (.var 0)) := by
    have hb1 : ktmSubst (upKtm (scons (ktmSucc (.var 0)) (fun i => .var (i + 1)))) b1 = b1 := by
      unfold b1
      rw [ktmSubst_ren, ktmRen_as_subst]
      exact ktmSubst_ext b _ _ (fun i => by cases i <;> rfl)
    change KFm.eq tyN1 (.map tyN1 [tyCSP2_4] (ktmSucc (.var 0))
              [ktmSubst (upKtm (scons (ktmSucc (.var 0)) (fun i => .var (i + 1)))) b1]) (ktmSucc (.var 0)) = _
    rw [hb1]
  have hStep : NDPrv Footprint.muIPV G1 []
      (.imp phi (kfmSubst (scons (ktmSucc (.var 0)) (fun i => .var (i + 1))) phi)) := by
    rwa [hStepGoalEq]
  have hRes := ndN1Ind x phi hCtx hX hPhi rfl hBase hStep
  rwa [hSubPhi] at hRes

private theorem ndMapIdCon2_4 {G : Ctx} (beta : Ty) (b c : KTm)
    (hCtx : wfCtx G = true)
    (hB : inferKType (tyCSP2_4 :: G) b = some beta)
    (hC : inferKType G c = some tyCon2_4) :
    NDPrv Footprint.muIPV G [] (.eq tyCon2_4 (.map tyCon2_4 [tyCSP2_4] c [b]) c) := by
  let tyN1P := Ty.prod tyN1 tyN1
  let ij := KTm.fst c; let dd := KTm.snd c
  let i := KTm.fst ij; let j := KTm.snd ij
  let d1 := KTm.fst dd; let d2 := KTm.snd dd
  let c4 := KTm.pair (.pair i j) (.pair d1 d2)
  have hIJ : inferKType G ij = some tyN1P := inferKType_fst hC
  have hDD : inferKType G dd = some tySym4 := inferKType_snd hC
  have hI : inferKType G i = some tyN1 := inferKType_fst hIJ
  have hJ : inferKType G j = some tyN1 := inferKType_snd hIJ
  have hD1 : inferKType G d1 = some tyTwo := inferKType_fst hDD
  have hD2 : inferKType G d2 = some tyTwo := inferKType_snd hDD
  have hIJ4 : inferKType G (.pair i j) = some tyN1P := inferKType_pair hI hJ
  have hDD4 : inferKType G (.pair d1 d2) = some tySym4 := inferKType_pair hD1 hD2
  have hC4 : inferKType G c4 = some tyCon2_4 := inferKType_pair hIJ4 hDD4
  have hBr : inferKBranches G [tyCSP2_4] [b] = some [beta] := inferKBranches_1 hB
  have hTop : NDPrv Footprint.muIPV G []
      (.eq tyCon2_4 (.map tyCon2_4 [tyCSP2_4] c4 [b])
           (.pair (.map tyN1P [tyCSP2_4] (.pair i j) [b]) (.map tySym4 [tyCSP2_4] (.pair d1 d2) [b]))) :=
    NDPrv.ax hCtx (a := .d5Prod tyN1P tySym4 [tyCSP2_4] [b] (.pair i j) (.pair d1 d2))
      (by simp only [checkKAxiom, hIJ4, hDD4, hBr]; rfl)
  have hLeft : NDPrv Footprint.muIPV G []
      (.eq tyN1P (.map tyN1P [tyCSP2_4] (.pair i j) [b])
           (.pair (.map tyN1 [tyCSP2_4] i [b]) (.map tyN1 [tyCSP2_4] j [b]))) :=
    NDPrv.ax hCtx (a := .d5Prod tyN1 tyN1 [tyCSP2_4] [b] i j)
      (by simp only [checkKAxiom, hI, hJ, hBr]; rfl)
  have hRight : NDPrv Footprint.muIPV G []
      (.eq tySym4 (.map tySym4 [tyCSP2_4] (.pair d1 d2) [b])
           (.pair (.map tyTwo [tyCSP2_4] d1 [b]) (.map tyTwo [tyCSP2_4] d2 [b]))) :=
    NDPrv.ax hCtx (a := .d5Prod tyTwo tyTwo [tyCSP2_4] [b] d1 d2)
      (by simp only [checkKAxiom, hD1, hD2, hBr]; rfl)
  have hMI := ndMapIdN1 beta b i hCtx hB hI
  have hMJ := ndMapIdN1 beta b j hCtx hB hJ
  have hMD1 := ndMapIdTwo beta b d1 hCtx hB hD1
  have hMD2 := ndMapIdTwo beta b d2 hCtx hB hD2
  have hT0 : inferKType G (.map tyCon2_4 [tyCSP2_4] c4 [b]) = some tyCon2_4 :=
    inferKType_map1 rfl hC4 hB rfl rfl
  have hT1 : inferKType G (.map tyN1P [tyCSP2_4] (.pair i j) [b]) = some tyN1P :=
    inferKType_map1 rfl hIJ4 hB rfl rfl
  have hT2 : inferKType G (.map tySym4 [tyCSP2_4] (.pair d1 d2) [b]) = some tySym4 :=
    inferKType_map1 rfl hDD4 hB rfl rfl
  have hT3 : inferKType G (.map tyN1 [tyCSP2_4] i [b]) = some tyN1 :=
    inferKType_map1 rfl hI hB rfl rfl
  have hT4 : inferKType G (.map tyN1 [tyCSP2_4] j [b]) = some tyN1 :=
    inferKType_map1 rfl hJ hB rfl rfl
  have hT5 : inferKType G (.map tyTwo [tyCSP2_4] d1 [b]) = some tyTwo :=
    inferKType_map1 rfl hD1 hB rfl rfl
  have hT6 : inferKType G (.map tyTwo [tyCSP2_4] d2 [b]) = some tyTwo :=
    inferKType_map1 rfl hD2 hB rfl rfl
  have hC4Eq : NDPrv Footprint.muIPV G [] (.eq tyCon2_4 (.map tyCon2_4 [tyCSP2_4] c4 [b]) c4) :=
    ndImpE (ndImpE (ndImpE (ndImpE (ndImpE (ndImpE (ndImpE
      (ndInst h_con2_4_prod_eq
        [.map tyCon2_4 [tyCSP2_4] c4 [b], .map tyN1P [tyCSP2_4] (.pair i j) [b],
         .map tySym4 [tyCSP2_4] (.pair d1 d2) [b], .map tyN1 [tyCSP2_4] i [b],
         .map tyN1 [tyCSP2_4] j [b], .map tyTwo [tyCSP2_4] d1 [b],
         .map tyTwo [tyCSP2_4] d2 [b], i, j, d1, d2]
        hCtx
        (checkKArgs_cons hT0 (checkKArgs_cons hT1 (checkKArgs_cons hT2
          (checkKArgs_cons hT3 (checkKArgs_cons hT4 (checkKArgs_cons hT5
            (checkKArgs_cons hT6 (checkKArgs_cons hI (checkKArgs_cons hJ
              (checkKArgs_cons hD1 (checkKArgs_cons hD2 rfl))))))))))))
      hTop) hLeft) hRight) hMI) hMJ) hMD1) hMD2
  let b1 := ktmRen (upRen Nat.succ) b
  have hB1 : inferKType (tyCSP2_4 :: tyCon2_4 :: G) b1 = some beta :=
    inferKType_ren b (tyCSP2_4 :: G) (tyCSP2_4 :: tyCon2_4 :: G) (upRen Nat.succ) beta hB
      (upRen_ctx ctx_cons_succ)
  let mot := KFm.eq tyCon2_4 (.map tyCon2_4 [tyCSP2_4] (.var 0) [b1]) (.var 0)
  have hMot : checkKFm (tyCon2_4 :: G) mot = true :=
    checkKFm_eq (inferKType_map1 rfl rfl hB1 rfl rfl) rfl
  have hSubMot : ∀ u, kfmSubst0 u mot = .eq tyCon2_4 (.map tyCon2_4 [tyCSP2_4] u [b]) u := by
    intro u
    change KFm.eq tyCon2_4 (.map tyCon2_4 [tyCSP2_4] u [ktmSubst (upKtm (scons u KTm.var)) b1]) u = _
    rw [ktmSubst_up_lift1]
  have hEta : NDPrv Footprint.muIPV G [] (.eq tyCon2_4 c c4) :=
    ndInst h_con2_4_eta4 [c] hCtx (checkKArgs_cons hC rfl)
  have hC4Eq' : NDPrv Footprint.muIPV G [] (kfmSubst0 c4 mot) := by rw [hSubMot]; exact hC4Eq
  have hRes := ndEqRw mot hMot (ndEqSym hCtx hC hEta) hC4Eq'
  rwa [hSubMot] at hRes

private def mkCSPConsBr (fBody2 : KTm) : KTm :=
  ktmSubst (scons (.snd (.var 0)) (scons (.fst (.var 0)) (fun i => .var (i + 2)))) fBody2

private theorem ndCSPIterNil {G : Ctx} {bndTy : Ty} (sig : Ty) (nilVal consBr bound : KTm)
    (hCtx : wfCtx G = true)
    (hSig : isClosed sig = true)
    (hNilSub : ∀ sigma, ktmSubst sigma nilVal = nilVal)
    (hNilTy : ∀ C, inferKType C nilVal = some sig)
    (hConsBr : inferKType (.prod tyCon2_4 sig :: .sum .one (.prod tyCon2_4 sig) :: G) consBr = some sig)
    (hBound : inferKType G bound = some bndTy)
    (hLe : NDPrv Footprint.muIPV G [] (.sub tyN1 tyN1 (.norm nilVal) (.norm bound))) :
    NDPrv Footprint.muIPV G []
      (.eq sig (.iter (fList tyCon2_4) sig (ktmNil tyCon2_4) (.case (.var 0) nilVal consBr) bound) nilVal) := by
  let fBody := fList tyCon2_4
  let prodSig := Ty.prod tyCon2_4 sig
  let sumSig := Ty.sum .one prodSig
  let step := KTm.case (.var 0) nilVal consBr
  have hProdClosed : isClosed prodSig = true := isClosed_prod rfl hSig
  have hStep : inferKType (sumSig :: G) step = some sig :=
    inferKType_case rfl (hNilTy _) hConsBr
  have hStep1 : inferKType (sumSig :: tyCSP2_4 :: G) (ktmRen (upRen Nat.succ) step) = some sig :=
    inferKType_ren step (sumSig :: G) (sumSig :: tyCSP2_4 :: G) (upRen Nat.succ) sig hStep
      (upRen_ctx ctx_cons_succ)
  have hBound1 : inferKType (tyCSP2_4 :: G) (ktmShift bound) = some bndTy :=
    inferKType_ren bound G (tyCSP2_4 :: G) Nat.succ bndTy hBound ctx_cons_succ
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  have hIterBr : inferKType (tyCSP2_4 :: G) iterBranch = some sig :=
    inferKType_iter hSig rfl hStep1 hBound1
  have hBr : inferKBranches G [tyCSP2_4] [iterBranch] = some [sig] :=
    inferKBranches_1 hIterBr
  let v := KTm.inl .one (.prod tyCon2_4 tyCSP2_4) .unit
  have hV : inferKType G v = some (unfoldMu fBody) := rfl
  let mapped := KTm.map fBody [tyCSP2_4] v [iterBranch]
  have hMappedTy : inferKType G mapped = some sumSig :=
    inferKType_map1 rfl hV hIterBr rfl rfl
  let cand := iterStepCand fBody sig v step bound
  have hI1 : NDPrv Footprint.muIPV G []
      (.imp (.sub tyN1 tyN1 (.norm cand) (.norm bound))
            (.eq sig (.iter fBody sig (ktmNil tyCon2_4) step bound) cand)) := by
    have hMuC : isClosed (.mu fBody) = true := rfl
    have hSub0 : tySubst0 sig fBody = sumSig := rfl
    exact NDPrv.ax hCtx (a := .i1 fBody sig v step bound)
      (by simp only [checkKAxiom, hMuC, hSig, Bool.and_self, ↓reduceIte, hV, beq_self_eq_true, hSub0, hStep, hBound]; rfl)
  have hSumL : NDPrv Footprint.muIPV G []
      (.eq sumSig mapped (.inl .one prodSig (.map .one [tyCSP2_4] .unit [iterBranch]))) :=
    NDPrv.ax hCtx (a := .d5SumL .one (.prod (tyShift tyCon2_4) (.var 0)) [tyCSP2_4] [iterBranch] .unit)
      (by simp only [checkKAxiom, hBr]; rfl)
  have hOne : NDPrv Footprint.muIPV G [] (.eq .one (.map .one [tyCSP2_4] .unit [iterBranch]) .unit) :=
    NDPrv.ax hCtx (a := .d5One [tyCSP2_4] [iterBranch]) (by simp only [checkKAxiom, hBr]; rfl)
  have hMapOneTy : inferKType G (.map .one [tyCSP2_4] .unit [iterBranch]) = some .one :=
    inferKType_map1 rfl rfl hIterBr rfl rfl
  have hInlTpl : inferKType (.one :: G) (.inl .one prodSig (.var 0)) = some sumSig :=
    inferKType_inl hProdClosed rfl
  have hInlCong : NDPrv Footprint.muIPV G []
      (.eq sumSig (.inl .one prodSig (.map .one [tyCSP2_4] .unit [iterBranch])) (.inl .one prodSig .unit)) :=
    ndCong1 (.inl .one prodSig (.var 0)) hCtx hInlTpl hMapOneTy hOne
  have hMapped : NDPrv Footprint.muIPV G [] (.eq sumSig mapped (.inl .one prodSig .unit)) :=
    ndEqTrans hMappedTy hSumL hInlCong
  let consSub := ktmSubst (upKtm (scons mapped KTm.var)) consBr
  have hConsSubTy : inferKType (prodSig :: G) consSub = some sig :=
    inferKType_subst consBr (prodSig :: sumSig :: G) (prodSig :: G) _ sig hConsBr
      (upKtm_ctx (fun i _a hi => by
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi; exact hMappedTy
        | succ _j =>
            simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
            exact hi))
  have hConsSub1Ty : inferKType (prodSig :: sumSig :: G) (ktmRen (upRen Nat.succ) consSub) = some sig :=
    inferKType_ren consSub (prodSig :: G) (prodSig :: sumSig :: G) (upRen Nat.succ) sig hConsSubTy
      (upRen_ctx ctx_cons_succ)
  have hCaseTpl : inferKType (sumSig :: G) (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSub)) = some sig :=
    inferKType_case rfl (hNilTy _) hConsSub1Ty
  have hCandDef : cand = .case mapped nilVal consSub := by
    change KTm.case mapped (ktmSubst (upKtm (scons mapped KTm.var)) nilVal) consSub = _
    rw [hNilSub]
  have hCaseSubL : ktmSubst0 mapped (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSub)) = cand := by
    rw [hCandDef]
    change KTm.case mapped (ktmSubst _ nilVal) (ktmSubst (upKtm (scons mapped KTm.var)) (ktmRen (upRen Nat.succ) consSub)) = _
    rw [hNilSub, ktmSubst_up_lift1]
  have hCaseSubR : ktmSubst0 (.inl .one prodSig .unit) (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSub))
      = .case (.inl .one prodSig .unit) nilVal consSub := by
    change KTm.case (.inl .one prodSig .unit) (ktmSubst _ nilVal)
             (ktmSubst (upKtm (scons (.inl .one prodSig .unit) KTm.var)) (ktmRen (upRen Nat.succ) consSub)) = _
    rw [hNilSub, ktmSubst_up_lift1]
  have hCand1 : NDPrv Footprint.muIPV G [] (.eq sig cand (.case (.inl .one prodSig .unit) nilVal consSub)) := by
    have hc := ndCong1 (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSub)) hCtx hCaseTpl hMappedTy hMapped
    rwa [hCaseSubL, hCaseSubR] at hc
  have hBetaL : NDPrv Footprint.muIPV G [] (.eq sig (.case (.inl .one prodSig .unit) nilVal consSub) nilVal) := by
    have hUnitTy : inferKType G .unit = some .one := rfl
    exact NDPrv.ax hCtx (a := .d3BetaL prodSig .unit nilVal consSub)
      (by simp only [checkKAxiom, hProdClosed, ↓reduceIte, hUnitTy, hNilTy, hConsSubTy, beq_self_eq_true, ktmSubst0, hNilSub]; rfl)
  have hCandTy : inferKType G cand = some sig := by
    rw [hCandDef]
    exact inferKType_case hMappedTy (hNilTy _) hConsSubTy
  have hCandEq : NDPrv Footprint.muIPV G [] (.eq sig cand nilVal) := ndEqTrans hCandTy hCand1 hBetaL
  have hBndS : inferKType (sig :: G) (ktmShift bound) = some bndTy :=
    inferKType_ren bound G (sig :: G) Nat.succ bndTy hBound ctx_cons_succ
  have hSubMot : checkKFm (sig :: G) (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound))) = true :=
    checkKFm_sub (inferKType_norm (s := sig) rfl) (inferKType_norm hBndS)
  have hCandLe : NDPrv Footprint.muIPV G [] (.sub tyN1 tyN1 (.norm cand) (.norm bound)) := by
    have h1 : kfmSubst0 nilVal (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))
        = .sub tyN1 tyN1 (.norm nilVal) (.norm bound) := by
      change KFm.sub tyN1 tyN1 (.norm nilVal) (ktmSubst0 nilVal (ktmShift (.norm bound))) = _
      rw [ktmSubst0_ktmShift]
    have h2 : kfmSubst0 cand (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))
        = .sub tyN1 tyN1 (.norm cand) (.norm bound) := by
      change KFm.sub tyN1 tyN1 (.norm cand) (ktmSubst0 cand (ktmShift (.norm bound))) = _
      rw [ktmSubst0_ktmShift]
    have hLe' : NDPrv Footprint.muIPV G [] (kfmSubst0 nilVal (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))) := by
      rwa [h1]
    have hrw := ndEqRw (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound))) hSubMot (ndEqSym hCtx hCandTy hCandEq) hLe'
    rwa [h2] at hrw
  have hIterTy : inferKType G (.iter fBody sig (ktmNil tyCon2_4) step bound) = some sig :=
    inferKType_iter hSig rfl hStep hBound
  exact ndEqTrans hIterTy (ndImpE hI1 hCandLe) hCandEq

private theorem ndCSPIterRawCons {G : Ctx} {bndTy : Ty} (sig : Ty) (nilVal fBody2 bound c rest : KTm)
    (hCtx : wfCtx G = true)
    (hSig : isClosed sig = true)
    (hNilSub : ∀ sigma, ktmSubst sigma nilVal = nilVal)
    (hNilTy : ∀ C, inferKType C nilVal = some sig)
    (hFBody2 : inferKType (sig :: tyCon2_4 :: G) fBody2 = some sig)
    (hBound : inferKType G bound = some bndTy)
    (hC : inferKType G c = some tyCon2_4)
    (hRest : inferKType G rest = some tyCSP2_4) :
    let consBr := mkCSPConsBr fBody2
    let step := KTm.case (.var 0) nilVal consBr
    let recTm := KTm.iter (fList tyCon2_4) sig rest step bound
    let resTm := ktmSubst (scons recTm (scons c KTm.var)) fBody2
    NDPrv Footprint.muIPV G []
      (.imp (.sub tyN1 tyN1 (.norm resTm) (.norm bound))
            (.eq sig (.iter (fList tyCon2_4) sig (ktmCons tyCon2_4 c rest) step bound) resTm)) := by
  let fBody := fList tyCon2_4
  let prodSig := Ty.prod tyCon2_4 sig
  let sumSig := Ty.sum .one prodSig
  let consBr := mkCSPConsBr fBody2
  let step := KTm.case (.var 0) nilVal consBr
  let recTm := KTm.iter fBody sig rest step bound
  let resTm := ktmSubst (scons recTm (scons c KTm.var)) fBody2
  have hConsBr : inferKType (prodSig :: sumSig :: G) consBr = some sig :=
    inferKType_subst fBody2 (sig :: tyCon2_4 :: G) (prodSig :: sumSig :: G) _ sig hFBody2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; rfl
      | succ j =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; rfl
          | succ _k =>
              simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
  have hStep : inferKType (sumSig :: G) step = some sig :=
    inferKType_case rfl (hNilTy _) hConsBr
  have hRecTy : inferKType G recTm = some sig :=
    inferKType_iter hSig hRest hStep hBound
  have hResTy : inferKType G resTm = some sig :=
    inferKType_subst fBody2 (sig :: tyCon2_4 :: G) G (scons recTm (scons c KTm.var)) sig hFBody2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; exact hRecTy
      | succ j =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; exact hC
          | succ _k =>
              simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
  have hStep1 : inferKType (sumSig :: tyCSP2_4 :: G) (ktmRen (upRen Nat.succ) step) = some sig :=
    inferKType_ren step (sumSig :: G) (sumSig :: tyCSP2_4 :: G) (upRen Nat.succ) sig hStep
      (upRen_ctx ctx_cons_succ)
  have hBound1 : inferKType (tyCSP2_4 :: G) (ktmShift bound) = some bndTy :=
    inferKType_ren bound G (tyCSP2_4 :: G) Nat.succ bndTy hBound ctx_cons_succ
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  have hIterBr : inferKType (tyCSP2_4 :: G) iterBranch = some sig :=
    inferKType_iter hSig rfl hStep1 hBound1
  have hBr : inferKBranches G [tyCSP2_4] [iterBranch] = some [sig] :=
    inferKBranches_1 hIterBr
  have hPairCRest : inferKType G (.pair c rest) = some (.prod tyCon2_4 tyCSP2_4) :=
    inferKType_pair hC hRest
  let v := KTm.inr .one (.prod tyCon2_4 tyCSP2_4) (.pair c rest)
  have hV : inferKType G v = some (unfoldMu fBody) :=
    inferKType_inr rfl hPairCRest
  let mapped := KTm.map fBody [tyCSP2_4] v [iterBranch]
  have hMappedTy : inferKType G mapped = some sumSig :=
    inferKType_map1 rfl hV hIterBr rfl rfl
  let cand := iterStepCand fBody sig v step bound
  have hI1 : NDPrv Footprint.muIPV G []
      (.imp (.sub tyN1 tyN1 (.norm cand) (.norm bound))
            (.eq sig (.iter fBody sig (ktmCons tyCon2_4 c rest) step bound) cand)) := by
    have hMuC : isClosed (.mu fBody) = true := rfl
    have hSub0 : tySubst0 sig fBody = sumSig := rfl
    exact NDPrv.ax hCtx (a := .i1 fBody sig v step bound)
      (by simp only [checkKAxiom, hMuC, hSig, Bool.and_self, ↓reduceIte, hV, beq_self_eq_true, hSub0, hStep, hBound]; rfl)
  -- Prove mapped = inr(pair c recTm)
  let mc := KTm.map (tyShift tyCon2_4) [tyCSP2_4] c [iterBranch]
  let mr := KTm.map (.var 0) [tyCSP2_4] rest [iterBranch]
  let mpr := KTm.map (.prod (tyShift tyCon2_4) (.var 0)) [tyCSP2_4] (.pair c rest) [iterBranch]
  have hMcTy : inferKType G mc = some tyCon2_4 :=
    inferKType_map1 rfl hC hIterBr rfl rfl
  have hMrTy : inferKType G mr = some sig :=
    inferKType_map1 rfl hRest hIterBr rfl rfl
  have hMprTy : inferKType G mpr = some prodSig :=
    inferKType_map1 rfl hPairCRest hIterBr rfl rfl
  have hSumR : NDPrv Footprint.muIPV G [] (.eq sumSig mapped (.inr .one prodSig mpr)) :=
    NDPrv.ax hCtx (a := .d5SumR .one (.prod (tyShift tyCon2_4) (.var 0)) [tyCSP2_4] [iterBranch] (.pair c rest))
      (by simp only [checkKAxiom, hPairCRest, hBr]; rfl)
  have hProd : NDPrv Footprint.muIPV G [] (.eq prodSig mpr (.pair mc mr)) :=
    NDPrv.ax hCtx (a := .d5Prod (tyShift tyCon2_4) (.var 0) [tyCSP2_4] [iterBranch] c rest)
      (by simp only [checkKAxiom, hC, hRest, hBr]; rfl)
  have hMapC : NDPrv Footprint.muIPV G [] (.eq tyCon2_4 mc c) :=
    ndMapIdCon2_4 sig iterBranch c hCtx hIterBr hC
  have hIterSubRest : ktmSubst0 rest iterBranch = recTm := by
    have h1 : ktmSubst (upKtm (scons rest KTm.var)) (ktmRen (upRen Nat.succ) step) = step :=
      ktmSubst_up_lift1 rest step
    have h2 : ktmSubst0 rest (ktmShift bound) = bound := ktmSubst0_ktmShift rest bound
    change KTm.iter fBody sig rest (ktmSubst (upKtm (scons rest KTm.var)) (ktmRen (upRen Nat.succ) step))
             (ktmSubst0 rest (ktmShift bound)) = recTm
    rw [h1, h2]
  have hMapR : NDPrv Footprint.muIPV G [] (.eq sig mr recTm) := by
    rw [← hIterSubRest]
    exact NDPrv.ax hCtx (a := .d5Var [tyCSP2_4] [iterBranch] 0 rest)
      (by simp only [checkKAxiom, hRest, hBr]; rfl)
  have hMrS : inferKType (tyCon2_4 :: G) (ktmShift mr) = some sig :=
    inferKType_ren mr G (tyCon2_4 :: G) Nat.succ sig hMrTy ctx_cons_succ
  have hPair1 : NDPrv Footprint.muIPV G [] (.eq prodSig (.pair mc mr) (.pair c mr)) := by
    have hTpl : inferKType (tyCon2_4 :: G) (.pair (.var 0) (ktmShift mr)) = some prodSig :=
      inferKType_pair rfl hMrS
    have hc := ndCong1 (.pair (.var 0) (ktmShift mr)) hCtx hTpl hMcTy hMapC
    have hs1 : ktmSubst0 mc (.pair (.var 0) (ktmShift mr)) = .pair mc mr := by
      change KTm.pair mc (ktmSubst0 mc (ktmShift mr)) = _; rw [ktmSubst0_ktmShift]
    have hs2 : ktmSubst0 c (.pair (.var 0) (ktmShift mr)) = .pair c mr := by
      change KTm.pair c (ktmSubst0 c (ktmShift mr)) = _; rw [ktmSubst0_ktmShift]
    rwa [hs1, hs2] at hc
  have hCS : inferKType (sig :: G) (ktmShift c) = some tyCon2_4 :=
    inferKType_ren c G (sig :: G) Nat.succ tyCon2_4 hC ctx_cons_succ
  have hPair2 : NDPrv Footprint.muIPV G [] (.eq prodSig (.pair c mr) (.pair c recTm)) := by
    have hTpl : inferKType (sig :: G) (.pair (ktmShift c) (.var 0)) = some prodSig :=
      inferKType_pair hCS rfl
    have hc := ndCong1 (.pair (ktmShift c) (.var 0)) hCtx hTpl hMrTy hMapR
    have hs1 : ktmSubst0 mr (.pair (ktmShift c) (.var 0)) = .pair c mr := by
      change KTm.pair (ktmSubst0 mr (ktmShift c)) mr = _; rw [ktmSubst0_ktmShift]
    have hs2 : ktmSubst0 recTm (.pair (ktmShift c) (.var 0)) = .pair c recTm := by
      change KTm.pair (ktmSubst0 recTm (ktmShift c)) recTm = _; rw [ktmSubst0_ktmShift]
    rwa [hs1, hs2] at hc
  have hPairMcMrTy : inferKType G (.pair mc mr) = some prodSig :=
    inferKType_pair hMcTy hMrTy
  have hMprEq : NDPrv Footprint.muIPV G [] (.eq prodSig mpr (.pair c recTm)) :=
    ndEqTrans hMprTy hProd (ndEqTrans hPairMcMrTy hPair1 hPair2)
  have hInrTpl : inferKType (prodSig :: G) (.inr .one prodSig (.var 0)) = some sumSig :=
    inferKType_inr rfl rfl
  have hInrEq : NDPrv Footprint.muIPV G []
      (.eq sumSig (.inr .one prodSig mpr) (.inr .one prodSig (.pair c recTm))) :=
    ndCong1 (.inr .one prodSig (.var 0)) hCtx hInrTpl hMprTy hMprEq
  have hMapped : NDPrv Footprint.muIPV G [] (.eq sumSig mapped (.inr .one prodSig (.pair c recTm))) :=
    ndEqTrans hMappedTy hSumR hInrEq
  -- Prove cand = resTm
  let consSub := ktmSubst (upKtm (scons mapped KTm.var)) consBr
  let consSubSimp := ktmSubst (scons (.snd (.var 0)) (scons (.fst (.var 0)) (fun i => .var (i + 1)))) fBody2
  have hConsSubEq : consSub = consSubSimp := by
    change ktmSubst (upKtm (scons mapped KTm.var))
             (ktmSubst (scons (.snd (.var 0)) (scons (.fst (.var 0)) (fun i => .var (i + 2)))) fBody2)
         = ktmSubst (scons (.snd (.var 0)) (scons (.fst (.var 0)) (fun i => .var (i + 1)))) fBody2
    rw [ktmSubst_comp]
    apply ktmSubst_ext; intro i
    cases i with
    | zero => rfl
    | succ j => cases j <;> rfl
  have hConsSubTy : inferKType (prodSig :: G) consSubSimp = some sig :=
    inferKType_subst fBody2 (sig :: tyCon2_4 :: G) (prodSig :: G) _ sig hFBody2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; rfl
      | succ j =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; rfl
          | succ _k =>
              simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
  have hConsSub1Ty : inferKType (prodSig :: sumSig :: G) (ktmRen (upRen Nat.succ) consSubSimp) = some sig :=
    inferKType_ren consSubSimp (prodSig :: G) (prodSig :: sumSig :: G) (upRen Nat.succ) sig hConsSubTy
      (upRen_ctx ctx_cons_succ)
  have hCaseTpl : inferKType (sumSig :: G) (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSubSimp)) = some sig :=
    inferKType_case rfl (hNilTy _) hConsSub1Ty
  have hCandDef : cand = .case mapped nilVal consSubSimp := by
    rw [← hConsSubEq]
    change KTm.case mapped (ktmSubst (upKtm (scons mapped KTm.var)) nilVal) consSub = _
    rw [hNilSub]
  have hCaseSubL : ktmSubst0 mapped (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSubSimp)) = cand := by
    rw [hCandDef]
    change KTm.case mapped (ktmSubst _ nilVal)
             (ktmSubst (upKtm (scons mapped KTm.var)) (ktmRen (upRen Nat.succ) consSubSimp)) = _
    rw [hNilSub, ktmSubst_up_lift1]
  let inrCR := KTm.inr .one prodSig (.pair c recTm)
  have hCaseSubR : ktmSubst0 inrCR (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSubSimp))
      = .case inrCR nilVal consSubSimp := by
    change KTm.case inrCR (ktmSubst _ nilVal)
             (ktmSubst (upKtm (scons inrCR KTm.var)) (ktmRen (upRen Nat.succ) consSubSimp)) = _
    rw [hNilSub, ktmSubst_up_lift1]
  have hCand1 : NDPrv Footprint.muIPV G [] (.eq sig cand (.case inrCR nilVal consSubSimp)) := by
    have hc := ndCong1 (.case (.var 0) nilVal (ktmRen (upRen Nat.succ) consSubSimp)) hCtx hCaseTpl hMappedTy hMapped
    rwa [hCaseSubL, hCaseSubR] at hc
  have hPairCRec : inferKType G (.pair c recTm) = some prodSig :=
    inferKType_pair hC hRecTy
  let fstCR := KTm.fst (.pair c recTm)
  let sndCR := KTm.snd (.pair c recTm)
  have hBetaRSub : ktmSubst0 (.pair c recTm) consSubSimp = ktmSubst (scons sndCR (scons fstCR KTm.var)) fBody2 := by
    change ktmSubst (scons (.pair c recTm) KTm.var)
             (ktmSubst (scons (.snd (.var 0)) (scons (.fst (.var 0)) (fun i => .var (i + 1)))) fBody2)
         = ktmSubst (scons sndCR (scons fstCR KTm.var)) fBody2
    rw [ktmSubst_comp]
    apply ktmSubst_ext; intro i
    cases i with
    | zero => rfl
    | succ j => cases j <;> rfl
  have hBetaR : NDPrv Footprint.muIPV G []
      (.eq sig (.case inrCR nilVal consSubSimp) (ktmSubst (scons sndCR (scons fstCR KTm.var)) fBody2)) := by
    rw [← hBetaRSub]
    have hc1 : isClosed (.one : Ty) = true := rfl
    exact NDPrv.ax hCtx (a := .d3BetaR .one (.pair c recTm) nilVal consSubSimp)
      (by simp only [checkKAxiom, hc1, ↓reduceIte, hPairCRec, hNilTy, hConsSubTy, beq_self_eq_true]; rfl)
  have hFstTy : inferKType G fstCR = some tyCon2_4 := inferKType_fst hPairCRec
  have hSndTy : inferKType G sndCR = some sig := inferKType_snd hPairCRec
  have hSndS : inferKType (tyCon2_4 :: G) (ktmShift sndCR) = some sig :=
    inferKType_ren sndCR G (tyCon2_4 :: G) Nat.succ sig hSndTy ctx_cons_succ
  let tpl1 := ktmSubst (scons (ktmShift sndCR) (scons (.var 0) (fun i => .var (i + 1)))) fBody2
  have hTpl1 : inferKType (tyCon2_4 :: G) tpl1 = some sig :=
    inferKType_subst fBody2 (sig :: tyCon2_4 :: G) (tyCon2_4 :: G) _ sig hFBody2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; exact hSndS
      | succ j =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; rfl
          | succ _k =>
              simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
  have hSubTpl1 : ∀ u, ktmSubst0 u tpl1 = ktmSubst (scons sndCR (scons u KTm.var)) fBody2 := by
    intro u
    change ktmSubst (scons u KTm.var)
             (ktmSubst (scons (ktmShift sndCR) (scons (.var 0) (fun i => .var (i + 1)))) fBody2)
         = ktmSubst (scons sndCR (scons u KTm.var)) fBody2
    rw [ktmSubst_comp]
    apply ktmSubst_ext; intro i
    cases i with
    | zero => exact ktmSubst0_ktmShift u sndCR
    | succ j => cases j <;> rfl
  have hD2Fst : NDPrv Footprint.muIPV G [] (.eq tyCon2_4 fstCR c) :=
    NDPrv.ax hCtx (a := .d2Fst c recTm) (by simp only [checkKAxiom, hC, hRecTy]; rfl)
  have hProj1 : NDPrv Footprint.muIPV G []
      (.eq sig (ktmSubst (scons sndCR (scons fstCR KTm.var)) fBody2)
               (ktmSubst (scons sndCR (scons c KTm.var)) fBody2)) := by
    have hc := ndCong1 tpl1 hCtx hTpl1 hFstTy hD2Fst
    rwa [hSubTpl1 fstCR, hSubTpl1 c] at hc
  let tpl2 := ktmSubst (scons (.var 0) (scons (ktmShift c) (fun i => .var (i + 1)))) fBody2
  have hTpl2 : inferKType (sig :: G) tpl2 = some sig :=
    inferKType_subst fBody2 (sig :: tyCon2_4 :: G) (sig :: G) _ sig hFBody2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; rfl
      | succ j =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; exact hCS
          | succ _k =>
              simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
  have hSubTpl2 : ∀ u, ktmSubst0 u tpl2 = ktmSubst (scons u (scons c KTm.var)) fBody2 := by
    intro u
    change ktmSubst (scons u KTm.var)
             (ktmSubst (scons (.var 0) (scons (ktmShift c) (fun i => .var (i + 1)))) fBody2)
         = ktmSubst (scons u (scons c KTm.var)) fBody2
    rw [ktmSubst_comp]
    apply ktmSubst_ext; intro i
    cases i with
    | zero => rfl
    | succ j =>
        cases j with
        | zero => exact ktmSubst0_ktmShift u c
        | succ _k => rfl
  have hD2Snd : NDPrv Footprint.muIPV G [] (.eq sig sndCR recTm) :=
    NDPrv.ax hCtx (a := .d2Snd c recTm) (by simp only [checkKAxiom, hC, hRecTy]; rfl)
  have hProj2 : NDPrv Footprint.muIPV G []
      (.eq sig (ktmSubst (scons sndCR (scons c KTm.var)) fBody2) resTm) := by
    have hc := ndCong1 tpl2 hCtx hTpl2 hSndTy hD2Snd
    rwa [hSubTpl2 sndCR, hSubTpl2 recTm] at hc
  have hCandTy : inferKType G cand = some sig := by
    rw [hCandDef]
    exact inferKType_case hMappedTy (hNilTy _) hConsSubTy
  have hCaseInrTy : inferKType G (.case inrCR nilVal consSubSimp) = some sig :=
    inferKType_case (inferKType_inr rfl hPairCRec) (hNilTy _) hConsSubTy
  have hMid1Ty : inferKType G (ktmSubst (scons sndCR (scons fstCR KTm.var)) fBody2) = some sig :=
    inferKType_subst fBody2 (sig :: tyCon2_4 :: G) G _ sig hFBody2 (fun i _a hi => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; exact hSndTy
      | succ j =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; exact hFstTy
          | succ _k =>
              simp only [scons, inferKType, List.getElem?_cons_succ] at hi ⊢
              exact hi)
  have hCandEq : NDPrv Footprint.muIPV G [] (.eq sig cand resTm) :=
    ndEqTrans hCandTy hCand1 (ndEqTrans hCaseInrTy hBetaR (ndEqTrans hMid1Ty hProj1 hProj2))
  -- Finish under hypothesis `norm resTm <= norm bound`
  let ante := KFm.sub tyN1 tyN1 (.norm resTm) (.norm bound)
  have hWfAnte : checkKFm G ante = true :=
    checkKFm_sub (inferKType_norm hResTy) (inferKType_norm hBound)
  have hBndS : inferKType (sig :: G) (ktmShift bound) = some bndTy :=
    inferKType_ren bound G (sig :: G) Nat.succ bndTy hBound ctx_cons_succ
  have hSubMot : checkKFm (sig :: G) (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound))) = true :=
    checkKFm_sub (inferKType_norm (s := sig) rfl) (inferKType_norm hBndS)
  have hCandLe : NDPrv Footprint.muIPV G [ante] (.sub tyN1 tyN1 (.norm cand) (.norm bound)) := by
    have h1 : kfmSubst0 resTm (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound))) = ante := by
      change KFm.sub tyN1 tyN1 (.norm resTm) (ktmSubst0 resTm (ktmShift (.norm bound))) = _
      rw [ktmSubst0_ktmShift]
    have h2 : kfmSubst0 cand (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))
        = .sub tyN1 tyN1 (.norm cand) (.norm bound) := by
      change KFm.sub tyN1 tyN1 (.norm cand) (ktmSubst0 cand (ktmShift (.norm bound))) = _
      rw [ktmSubst0_ktmShift]
    have hHyp0 : NDPrv Footprint.muIPV G [ante]
        (kfmSubst0 resTm (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound)))) := by
      rw [h1]; exact NDPrv.hyp hCtx (idx := 0) rfl
    have hrw := ndEqRw (.sub tyN1 tyN1 (.norm (.var 0)) (ktmShift (.norm bound))) hSubMot
      (ndEqSym hCtx hCandTy (ndFromNil [ante] hCandEq)) hHyp0
    rwa [h2] at hrw
  have hIterTy : inferKType G (.iter fBody sig (ktmCons tyCon2_4 c rest) step bound) = some sig :=
    inferKType_iter hSig (inferKType_cons_con hC hRest) hStep hBound
  exact NDPrv.impI hWfAnte
    (ndEqTrans hIterTy (ndImpE (ndFromNil [ante] hI1) hCandLe) (ndFromNil [ante] hCandEq))

-- ============================================================================
-- Part 5: Section 1 — N1 Arithmetic & Order Lemmas
-- ============================================================================

private def s_add_zero_r : EnvEntry :=
  mkSpec [tyN1] (.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0))
private theorem h_add_zero_r : SpecValid s_add_zero_r := ⟨rfl, rfl, n1_add_zero_r⟩

private def s_add_succ_r : EnvEntry :=
  mkSpec [tyN1, tyN1] (.eq tyN1 (.add (.var 0) (ktmSucc (.var 1))) (ktmSucc (.add (.var 0) (.var 1))))
private theorem h_add_succ_r : SpecValid s_add_succ_r := ⟨rfl, rfl, n1_add_succ_r⟩

private def s_add_comm : EnvEntry :=
  mkSpec [tyN1, tyN1] (.eq tyN1 (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)))
private theorem h_add_comm : SpecValid s_add_comm := ⟨rfl, rfl, n1_add_comm⟩

private def s_add_assoc : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1] (.eq tyN1 (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))))
private theorem h_add_assoc : SpecValid s_add_assoc :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let yS := KTm.var 2; let zS := KTm.var 3
  let phi := KFm.eq tyN1 (.add (.add (.var 0) yS) zS) (.add (.var 0) (.add yS zS))
  let pBase := mkEqChain tyN1 (.add (.add ktmZeroN1 y) z)
    [ mkCong tyN1 (.add (.var 0) (ktmShift z)) (.add ktmZeroN1 y) (.ax (.n1AddZero y))
    , mkEqSym tyN1 (.add ktmZeroN1 (.add y z)) (.ax (.n1AddZero (.add y z))) ]
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.add (.add (ktmSucc k) yS) zS)
    [ mkCong tyN1 (.add (.var 0) (ktmShift zS)) (.add (ktmSucc k) yS) (.ax (.n1AddSucc k yS))
    , .ax (.n1AddSucc (.add k yS) zS)
    , mkCongClosed1 tyN1 ktmSucc (.add (.add k yS) zS) (.hyp 0)
    , mkEqSym tyN1 (.add (ktmSucc k) (.add yS zS)) (.ax (.n1AddSucc k (.add yS zS))) ]
  proveSpec ev0 s_add_assoc (mkFastN1Ind x phi pBase pSucc)

private def s_add_left_comm : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1] (.eq tyN1 (.add (.var 0) (.add (.var 1) (.var 2))) (.add (.var 1) (.add (.var 0) (.var 2))))
private theorem h_add_left_comm : SpecValid s_add_left_comm :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let prf := mkEqChain tyN1 (.add x (.add y z))
    [ mkEqSym tyN1 (.add (.add x y) z) (.lemma 0 [x, y, z])
    , mkCong tyN1 (.add (.var 0) (ktmShift z)) (.add x y) (.lemma 1 [x, y])
    , .lemma 0 [y, x, z] ]
  proveSpec (h_add_assoc &> h_add_comm &> ev0) s_add_left_comm prf

private def s_mul_zero_r : EnvEntry :=
  mkSpec [tyN1] (.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1)
private theorem h_mul_zero_r : SpecValid s_mul_zero_r :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1
  let pBase := KProof.ax (.n1MulZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.mul (ktmSucc k) ktmZeroN1)
    [ .ax (.n1MulSucc k ktmZeroN1)
    , .ax (.n1AddZero (.mul k ktmZeroN1))
    , .hyp 0 ]
  proveSpec ev0 s_mul_zero_r (mkFastN1Ind m phi pBase pSucc)

private def s_mul_succ_r : EnvEntry :=
  mkSpec [tyN1, tyN1] (.eq tyN1 (.mul (.var 0) (ktmSucc (.var 1))) (.add (.var 0) (.mul (.var 0) (.var 1))))
private theorem h_mul_succ_r : SpecValid s_mul_succ_r :=
  let m := KTm.var 0; let n := KTm.var 1; let nS := KTm.var 2
  let phi := KFm.eq tyN1 (.mul (.var 0) (ktmSucc nS)) (.add (.var 0) (.mul (.var 0) nS))
  let pBase := mkEqChain tyN1 (.mul ktmZeroN1 (ktmSucc n))
    [ .ax (.n1MulZero (ktmSucc n))
    , mkEqSym tyN1 (.mul ktmZeroN1 n) (.ax (.n1MulZero n))
    , mkEqSym tyN1 (.add ktmZeroN1 (.mul ktmZeroN1 n)) (.ax (.n1AddZero (.mul ktmZeroN1 n))) ]
  let k := KTm.var 0
  let kn := KTm.mul k nS
  let pSucc := mkEqChain tyN1 (.mul (ktmSucc k) (ktmSucc nS))
    [ .ax (.n1MulSucc k (ktmSucc nS))
    , mkCong tyN1 (.add (ktmShift (ktmSucc nS)) (.var 0)) (.mul k (ktmSucc nS)) (.hyp 0)
    , .ax (.n1AddSucc nS (.add k kn))
    , mkCongClosed1 tyN1 ktmSucc (.add nS (.add k kn)) (.lemma 0 [nS, k, kn])
    , mkEqSym tyN1 (.add (ktmSucc k) (.add nS kn)) (.ax (.n1AddSucc k (.add nS kn)))
    , mkCong tyN1 (.add (ktmShift (ktmSucc k)) (.var 0)) (.add nS kn)
        (mkEqSym tyN1 (.mul (ktmSucc k) nS) (.ax (.n1MulSucc k nS))) ]
  proveSpec (h_add_left_comm &> ev0) s_mul_succ_r (mkFastN1Ind m phi pBase pSucc)

private def s_mul_comm : EnvEntry :=
  mkSpec [tyN1, tyN1] (.eq tyN1 (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
private theorem h_mul_comm : SpecValid s_mul_comm :=
  let m := KTm.var 0; let n := KTm.var 1; let nS := KTm.var 2
  let phi := KFm.eq tyN1 (.mul (.var 0) nS) (.mul nS (.var 0))
  let pBase := mkEqTrans tyN1 (.mul ktmZeroN1 n)
    (.ax (.n1MulZero n))
    (mkEqSym tyN1 (.mul n ktmZeroN1) (.lemma 0 [n]))
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.mul (ktmSucc k) nS)
    [ .ax (.n1MulSucc k nS)
    , mkCong tyN1 (.add (ktmShift nS) (.var 0)) (.mul k nS) (.hyp 0)
    , mkEqSym tyN1 (.mul nS (ktmSucc k)) (.lemma 1 [nS, k]) ]
  proveSpec (h_mul_zero_r &> h_mul_succ_r &> ev0) s_mul_comm (mkFastN1Ind m phi pBase pSucc)

private def s_mul_add_distr_r : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1]
    (.eq tyN1 (.mul (.add (.var 0) (.var 1)) (.var 2)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
private theorem h_mul_add_distr_r : SpecValid s_mul_add_distr_r :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let yS := KTm.var 2; let zS := KTm.var 3
  let phi := KFm.eq tyN1 (.mul (.add (.var 0) yS) zS) (.add (.mul (.var 0) zS) (.mul yS zS))
  let pBase := mkEqChain tyN1 (.mul (.add ktmZeroN1 y) z)
    [ mkCong tyN1 (.mul (.var 0) (ktmShift z)) (.add ktmZeroN1 y) (.ax (.n1AddZero y))
    , mkEqSym tyN1 (.add ktmZeroN1 (.mul y z)) (.ax (.n1AddZero (.mul y z)))
    , mkCong tyN1 (.add (.var 0) (ktmShift (.mul y z))) ktmZeroN1
        (mkEqSym tyN1 (.mul ktmZeroN1 z) (.ax (.n1MulZero z))) ]
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.mul (.add (ktmSucc k) yS) zS)
    [ mkCong tyN1 (.mul (.var 0) (ktmShift zS)) (.add (ktmSucc k) yS) (.ax (.n1AddSucc k yS))
    , .ax (.n1MulSucc (.add k yS) zS)
    , mkCong tyN1 (.add (ktmShift zS) (.var 0)) (.mul (.add k yS) zS) (.hyp 0)
    , mkEqSym tyN1 (.add (.add zS (.mul k zS)) (.mul yS zS))
        (.lemma 0 [zS, .mul k zS, .mul yS zS])
    , mkCong tyN1 (.add (.var 0) (ktmShift (.mul yS zS))) (.add zS (.mul k zS))
        (mkEqSym tyN1 (.mul (ktmSucc k) zS) (.ax (.n1MulSucc k zS))) ]
  proveSpec (h_add_assoc &> ev0) s_mul_add_distr_r (mkFastN1Ind x phi pBase pSucc)

private def s_mul_assoc : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1] (.eq tyN1 (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))))
private theorem h_mul_assoc : SpecValid s_mul_assoc :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let yS := KTm.var 2; let zS := KTm.var 3
  let phi := KFm.eq tyN1 (.mul (.mul (.var 0) yS) zS) (.mul (.var 0) (.mul yS zS))
  let pBase := mkEqChain tyN1 (.mul (.mul ktmZeroN1 y) z)
    [ mkCong tyN1 (.mul (.var 0) (ktmShift z)) (.mul ktmZeroN1 y) (.ax (.n1MulZero y))
    , .ax (.n1MulZero z)
    , mkEqSym tyN1 (.mul ktmZeroN1 (.mul y z)) (.ax (.n1MulZero (.mul y z))) ]
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.mul (.mul (ktmSucc k) yS) zS)
    [ mkCong tyN1 (.mul (.var 0) (ktmShift zS)) (.mul (ktmSucc k) yS) (.ax (.n1MulSucc k yS))
    , .lemma 0 [yS, .mul k yS, zS]
    , mkCong tyN1 (.add (ktmShift (.mul yS zS)) (.var 0)) (.mul (.mul k yS) zS) (.hyp 0)
    , mkEqSym tyN1 (.mul (ktmSucc k) (.mul yS zS)) (.ax (.n1MulSucc k (.mul yS zS))) ]
  proveSpec (h_mul_add_distr_r &> ev0) s_mul_assoc (mkFastN1Ind x phi pBase pSucc)

private def s_le_succ : EnvEntry :=
  mkSpec [tyN1] (.sub tyN1 tyN1 (.var 0) (ktmSucc (.var 0)))
private theorem h_le_succ : SpecValid s_le_succ := ⟨rfl, rfl, n1_le_succ⟩

private def s_le_zero : EnvEntry :=
  mkSpec [tyN1] (.sub tyN1 tyN1 ktmZeroN1 (.var 0))
private theorem h_le_zero : SpecValid s_le_zero := ⟨rfl, rfl, n1_le_zero⟩

private def s_le_trans : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.imp (.sub tyN1 tyN1 (.var 1) (.var 2)) (.sub tyN1 tyN1 (.var 0) (.var 2))))
private theorem h_le_trans : SpecValid s_le_trans :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  proveSpec ev0 s_le_trans
    (.impI (.sub tyN1 tyN1 x y)
      (.impI (.sub tyN1 tyN1 y z)
        (.impE (.ax (.s5Trans x y z)) (.andI (.hyp 1) (.hyp 0)))))

private def s_succ_le_mono : EnvEntry :=
  mkSpec [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))))
private theorem h_succ_le_mono : SpecValid s_succ_le_mono := ⟨rfl, rfl, n1_succ_le_mono⟩

private def s_le_add_l : EnvEntry :=
  mkSpec [tyN1, tyN1] (.sub tyN1 tyN1 (.var 1) (.add (.var 0) (.var 1)))
private theorem h_le_add_l : SpecValid s_le_add_l :=
  let x := KTm.var 0; let y := KTm.var 1; let yS := KTm.var 2
  let phi := KFm.sub tyN1 tyN1 yS (.add (.var 0) yS)
  let pBase := mkLeEqSub y y (.add ktmZeroN1 y)
    ((mkSubReflOfTy tyN1 y).getD .topI)
    (mkEqSym tyN1 (.add ktmZeroN1 y) (.ax (.n1AddZero y)))
  let k := KTm.var 0
  let pStep1 := mkLeTransI 0 yS (.add k yS) (ktmSucc (.add k yS))
    (.hyp 0) (.lemma 1 [.add k yS])
  let pSucc := mkLeEqSub yS (ktmSucc (.add k yS)) (.add (ktmSucc k) yS)
    pStep1 (mkEqSym tyN1 (.add (ktmSucc k) yS) (.ax (.n1AddSucc k yS)))
  proveSpec (h_le_trans &> h_le_succ &> ev0) s_le_add_l (mkFastN1Ind x phi pBase pSucc)

private def s_le_add_r : EnvEntry :=
  mkSpec [tyN1, tyN1] (.sub tyN1 tyN1 (.var 0) (.add (.var 0) (.var 1)))
private theorem h_le_add_r : SpecValid s_le_add_r :=
  let x := KTm.var 0; let y := KTm.var 1
  proveSpec (h_le_add_l &> h_add_comm &> ev0) s_le_add_r
    (mkLeEqSub x (.add y x) (.add x y) (.lemma 0 [y, x]) (.lemma 1 [y, x]))

private def s_add_le_mono_r : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 2)) (.sub tyN1 tyN1 (.add (.var 0) (.var 1)) (.add (.var 0) (.var 2))))
private theorem h_add_le_mono_r : SpecValid s_add_le_mono_r :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let yS := KTm.var 2; let zS := KTm.var 3
  let phi := KFm.imp (.sub tyN1 tyN1 yS zS)
    (.sub tyN1 tyN1 (.add (.var 0) yS) (.add (.var 0) zS))
  let pBase := KProof.impI (.sub tyN1 tyN1 y z)
    (mkSubEqLe (.add ktmZeroN1 y) y (.add ktmZeroN1 z)
      (.ax (.n1AddZero y))
      (mkLeEqSub y z (.add ktmZeroN1 z) (.hyp 0)
        (mkEqSym tyN1 (.add ktmZeroN1 z) (.ax (.n1AddZero z)))))
  let k := KTm.var 0
  let pSuccBody :=
    let hIH := KProof.impE (.hyp 1) (.hyp 0)
    let hSucc := KProof.impE (.lemma 0 [.add k yS, .add k zS]) hIH
    mkSubEqLe (.add (ktmSucc k) yS) (ktmSucc (.add k yS)) (.add (ktmSucc k) zS)
      (.ax (.n1AddSucc k yS))
      (mkLeEqSub (ktmSucc (.add k yS)) (ktmSucc (.add k zS)) (.add (ktmSucc k) zS)
        hSucc (mkEqSym tyN1 (.add (ktmSucc k) zS) (.ax (.n1AddSucc k zS))))
  let pSucc := KProof.impI (.sub tyN1 tyN1 yS zS) pSuccBody
  proveSpec (h_succ_le_mono &> ev0) s_add_le_mono_r (mkFastN1Ind x phi pBase pSucc)

private def s_add_le_mono : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1))
      (.imp (.sub tyN1 tyN1 (.var 2) (.var 3))
            (.sub tyN1 tyN1 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))))
private theorem h_add_le_mono : SpecValid s_add_le_mono :=
  let x1 := KTm.var 0; let x2 := KTm.var 1; let y1 := KTm.var 2; let y2 := KTm.var 3
  let body :=
    let h1 := KProof.impE (.lemma 1 [x1, y1, y2]) (.hyp 0)
    let h2raw := KProof.impE (.lemma 1 [y2, x1, x2]) (.hyp 1)
    let h2 := mkSubEqLe (.add x1 y2) (.add y2 x1) (.add x2 y2)
      (.lemma 2 [x1, y2])
      (mkLeEqSub (.add y2 x1) (.add y2 x2) (.add x2 y2) h2raw (.lemma 2 [y2, x2]))
    mkLeTransI 0 (.add x1 y1) (.add x1 y2) (.add x2 y2) h1 h2
  proveSpec (h_le_trans &> h_add_le_mono_r &> h_add_comm &> ev0) s_add_le_mono
    (.impI (.sub tyN1 tyN1 x1 x2) (.impI (.sub tyN1 tyN1 y1 y2) body))

private def s_mul_le_mono_l : EnvEntry :=
  mkSpec [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 2)) (.sub tyN1 tyN1 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
private theorem h_mul_le_mono_l : SpecValid s_mul_le_mono_l :=
  let c := KTm.var 0; let x := KTm.var 1; let y := KTm.var 2
  let xS := KTm.var 2; let yS := KTm.var 3
  let phi := KFm.imp (.sub tyN1 tyN1 xS yS) (.sub tyN1 tyN1 (.mul (.var 0) xS) (.mul (.var 0) yS))
  let pBase := KProof.impI (.sub tyN1 tyN1 x y)
    (mkSubEqLe (.mul ktmZeroN1 x) ktmZeroN1 (.mul ktmZeroN1 y)
      (.ax (.n1MulZero x)) (.lemma 0 [.mul ktmZeroN1 y]))
  let k := KTm.var 0
  let pSuccBody :=
    let hIH := KProof.impE (.hyp 1) (.hyp 0)
    let hAdd := KProof.impE (.impE (.lemma 1 [xS, yS, .mul k xS, .mul k yS]) (.hyp 0)) hIH
    mkSubEqLe (.mul (ktmSucc k) xS) (.add xS (.mul k xS)) (.mul (ktmSucc k) yS)
      (.ax (.n1MulSucc k xS))
      (mkLeEqSub (.add xS (.mul k xS)) (.add yS (.mul k yS)) (.mul (ktmSucc k) yS)
        hAdd (mkEqSym tyN1 (.mul (ktmSucc k) yS) (.ax (.n1MulSucc k yS))))
  let pSucc := KProof.impI (.sub tyN1 tyN1 xS yS) pSuccBody
  proveSpec (h_le_zero &> h_add_le_mono &> ev0) s_mul_le_mono_l (mkFastN1Ind c phi pBase pSucc)

private def s_succ_ne_zero : EnvEntry :=
  mkSpec [tyN1] (kfmNot (.eq tyN1 (ktmSucc (.var 0)) ktmZeroN1))
private theorem h_succ_ne_zero : SpecValid s_succ_ne_zero :=
  let n := KTm.var 0
  let outTy := Ty.sum .one tyN1
  let pOut := mkCong outTy (.out (.var 0)) (ktmSucc n) (.hyp 0)
  let pChain := mkEqChain outTy (.inl .one tyN1 .unit)
    [ mkEqSym outTy (.out ktmZeroN1) (.ax (.d4Beta fN1 (.inl .one tyN1 .unit)))
    , mkEqSym outTy (.out (ktmSucc n)) pOut
    , .ax (.d4Beta fN1 (.inr .one tyN1 n)) ]
  let pBot := KProof.impE (.ax (.d3Disj .unit n)) pChain
  proveSpec ev0 s_succ_ne_zero (.impI (.eq tyN1 (ktmSucc n) ktmZeroN1) pBot)

private def s_n_le_norm : EnvEntry :=
  mkSpec [tyN1] (.sub tyN1 tyN1 (.var 0) (.norm (.var 0)))
private theorem h_n_le_norm : SpecValid s_n_le_norm :=
  let n := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 (.var 0) (.norm (.var 0))
  let pBase := KProof.lemma 1 [.norm ktmZeroN1]
  let k := KTm.var 0
  let pNormSucc := mkEqTrans tyN1 (.norm (ktmSucc k))
    (.ax (.n2In fN1 (.inr .one tyN1 k)))
    (mkCongClosed1 tyN1 ktmSucc (.norm (.inr .one tyN1 k)) (.ax (.n2Inr .one k)))
  let p1 := KProof.impE (.lemma 3 [k, .norm k]) (.hyp 0)
  let p2 := mkLeTransI 0 (ktmSucc k) (ktmSucc (.norm k)) (ktmSucc (ktmSucc (.norm k)))
    p1 (.lemma 2 [ktmSucc (.norm k)])
  let pSucc := mkLeEqSub (ktmSucc k) (ktmSucc (ktmSucc (.norm k))) (.norm (ktmSucc k))
    p2 (mkEqSym tyN1 (.norm (ktmSucc k)) pNormSucc)
  proveSpec (h_le_trans &> h_le_zero &> h_le_succ &> h_succ_le_mono &> ev0)
    s_n_le_norm (mkFastN1Ind n phi pBase pSucc)

-- ============================================================================
-- Part 6: Section 2 — Structural Norm Lemmas
-- ============================================================================

private def mkNormInInlUnitEq3 (fBody rightTy : Ty) : KProof :=
  let inlU := KTm.inl .one rightTy .unit
  mkEqChain tyN1 (.norm (.in_ fBody inlU))
    [ .ax (.n2In fBody inlU)
    , mkCongClosed1 tyN1 ktmSucc (.norm inlU) (.ax (.n2Inl rightTy .unit))
    , mkCongClosed1 tyN1 (fun z => ktmSucc (ktmSucc z)) (.norm .unit) (.ax .n2Unit) ]

private def mkNormConsEq (elt : Ty) (h t : KTm) : KProof :=
  let listTy := tyList elt
  let prodTy := Ty.prod elt listTy
  let pr := KTm.pair h t
  let inrPr := KTm.inr .one prodTy pr
  mkEqChain tyN1 (.norm (ktmCons elt h t))
    [ .ax (.n2In (fList elt) inrPr)
    , mkCongClosed1 tyN1 ktmSucc (.norm inrPr) (.ax (.n2Inr .one pr))
    , mkCongClosed1 tyN1 (fun z => ktmSucc (ktmSucc z)) (.norm pr) (.ax (.n2Pair h t)) ]

private def s_norm_zero_eq_3 : EnvEntry := mkSpec [] (.eq tyN1 (.norm ktmZeroN1) (ktmNat 3))
private theorem h_norm_zero_eq_3 : SpecValid s_norm_zero_eq_3 :=
  proveSpec ev0 s_norm_zero_eq_3 (mkNormInInlUnitEq3 fN1 tyN1)

private def s_norm_nil_two : EnvEntry := mkSpec [] (.eq tyN1 (.norm (ktmNil tyTwo)) (ktmNat 3))
private theorem h_norm_nil_two : SpecValid s_norm_nil_two :=
  proveSpec ev0 s_norm_nil_two (mkNormInInlUnitEq3 (fList tyTwo) (.prod tyTwo tyW2))

private def s_norm_nil_con : EnvEntry := mkSpec [] (.eq tyN1 (.norm (ktmNil tyCon2_4)) (ktmNat 3))
private theorem h_norm_nil_con : SpecValid s_norm_nil_con :=
  proveSpec ev0 s_norm_nil_con (mkNormInInlUnitEq3 (fList tyCon2_4) (.prod tyCon2_4 tyCSP2_4))

private def s_three_le_norm_n1 : EnvEntry := mkSpec [tyN1] (.sub tyN1 tyN1 (ktmNat 3) (.norm (.var 0)))
private theorem h_three_le_norm_n1 : SpecValid s_three_le_norm_n1 :=
  let n := KTm.var 0
  let pMono := KProof.impE (.ax (.s5NormMono ktmZeroN1 n)) (.lemma 0 [n])
  proveSpec (h_le_zero &> h_norm_zero_eq_3 &> ev0) s_three_le_norm_n1
    (mkRwLeL (.norm ktmZeroN1) (.norm n) (.lemma 1 []) pMono)

private def s_norm_ff_eq_2 : EnvEntry := mkSpec [] (.eq tyN1 (.norm ktmFF) (ktmNat 2))
private theorem h_norm_ff_eq_2 : SpecValid s_norm_ff_eq_2 :=
  proveSpec ev0 s_norm_ff_eq_2
    (mkEqTrans tyN1 (.norm ktmFF) (.ax (.n2Inl .one .unit))
      (mkCongClosed1 tyN1 ktmSucc (.norm .unit) (.ax .n2Unit)))

private def s_norm_tt_eq_2 : EnvEntry := mkSpec [] (.eq tyN1 (.norm ktmTT) (ktmNat 2))
private theorem h_norm_tt_eq_2 : SpecValid s_norm_tt_eq_2 :=
  proveSpec ev0 s_norm_tt_eq_2
    (mkEqTrans tyN1 (.norm ktmTT) (.ax (.n2Inr .one .unit))
      (mkCongClosed1 tyN1 ktmSucc (.norm .unit) (.ax .n2Unit)))

private def s_norm_two_eq_2 : EnvEntry := mkSpec [tyTwo] (.eq tyN1 (.norm (.var 0)) (ktmNat 2))
private theorem h_norm_two_eq_2 : SpecValid s_norm_two_eq_2 :=
  let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
  proveSpec (h_norm_ff_eq_2 &> h_norm_tt_eq_2 &> ev0) s_norm_two_eq_2
    (mkFastTwoCases (.var 0) motive (.lemma 0 []) (.lemma 1 []))

private def s_norm_two_le_tt : EnvEntry := mkSpec [tyTwo] (.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT))
private theorem h_norm_two_le_tt : SpecValid s_norm_two_le_tt :=
  let pLeTT := mkSubEqLe (.norm (.var 0)) (ktmNat 2) (.norm ktmTT)
    (.lemma 0 [.var 0])
    (mkLeEqSub (ktmNat 2) (ktmNat 2) (.norm ktmTT)
      ((mkSubReflOfTy tyN1 (ktmNat 2)).getD .topI)
      (mkEqSym tyN1 (.norm ktmTT) (.lemma 1 [])))
  proveSpec (h_norm_two_eq_2 &> h_norm_tt_eq_2 &> ev0) s_norm_two_le_tt pLeTT

private def s_norm_cons_w2 : EnvEntry :=
  mkSpec [tyTwo, tyW2] (.eq tyN1 (.norm (ktmCons tyTwo (.var 0) (.var 1))) (.add (ktmNat 5) (.norm (.var 1))))
private theorem h_norm_cons_w2 : SpecValid s_norm_cons_w2 :=
  let bit := KTm.var 0; let r := KTm.var 1
  let p1 := mkNormConsEq tyTwo bit r
  let pBit := mkCong tyN1 (ktmAddConst 3 (.add (.var 0) (ktmShift (.norm r))))
    (.norm bit) (.lemma 0 [bit])
  let p2Plus := mkCongClosed1 tyN1 (ktmAddConst 3) (.add (ktmNat 2) (.norm r))
    (mkNatPlusTmEq 2 (.norm r))
  let p5Plus := mkEqSym tyN1 (.add (ktmNat 5) (.norm r)) (mkNatPlusTmEq 5 (.norm r))
  proveSpec (h_norm_two_eq_2 &> ev0) s_norm_cons_w2
    (mkEqChain tyN1 (.norm (ktmCons tyTwo bit r)) [p1, pBit, p2Plus, p5Plus])

private def s_norm_rest_le_cons_w2 : EnvEntry :=
  mkSpec [tyTwo, tyW2] (.sub tyN1 tyN1 (.norm (.var 1)) (.norm (ktmCons tyTwo (.var 0) (.var 1))))
private theorem h_norm_rest_le_cons_w2 : SpecValid s_norm_rest_le_cons_w2 :=
  let bit := KTm.var 0; let r := KTm.var 1
  proveSpec (h_le_add_l &> h_norm_cons_w2 &> ev0) s_norm_rest_le_cons_w2
    (mkLeEqSub (.norm r) (.add (ktmNat 5) (.norm r)) (.norm (ktmCons tyTwo bit r))
      (.lemma 0 [ktmNat 5, .norm r])
      (mkEqSym tyN1 (.norm (ktmCons tyTwo bit r)) (.lemma 1 [bit, r])))

private def s_norm_succ_le_cons_w2 : EnvEntry :=
  mkSpec [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.norm (.var 2)))
          (.sub tyN1 tyN1 (.norm (ktmSucc (.var 0))) (.norm (ktmCons tyTwo (.var 1) (.var 2)))))
private theorem h_norm_succ_le_cons_w2 : SpecValid s_norm_succ_le_cons_w2 :=
  let acc := KTm.var 0; let bit := KTm.var 1; let r := KTm.var 2
  let pNormSucc := mkEqChain tyN1 (.norm (ktmSucc acc))
    [ .ax (.n2In fN1 (.inr .one tyN1 acc))
    , mkCongClosed1 tyN1 ktmSucc (.norm (.inr .one tyN1 acc)) (.ax (.n2Inr .one acc))
    , mkEqSym tyN1 (.add (ktmNat 2) (.norm acc)) (mkNatPlusTmEq 2 (.norm acc)) ]
  let p2Le5 := mkLeAddConstI 0 1 (ktmNat 2) 3
  let pMono := KProof.impE (.impE (.lemma 2 [ktmNat 2, ktmNat 5, .norm acc, .norm r]) p2Le5) (.hyp 0)
  let pBody := mkSubEqLe (.norm (ktmSucc acc)) (.add (ktmNat 2) (.norm acc)) (.norm (ktmCons tyTwo bit r))
    pNormSucc
    (mkLeEqSub (.add (ktmNat 2) (.norm acc)) (.add (ktmNat 5) (.norm r)) (.norm (ktmCons tyTwo bit r))
      pMono (mkEqSym tyN1 (.norm (ktmCons tyTwo bit r)) (.lemma 3 [bit, r])))
  proveSpec (h_le_trans &> h_le_succ &> h_add_le_mono &> h_norm_cons_w2 &> ev0)
    s_norm_succ_le_cons_w2 (.impI (.sub tyN1 tyN1 (.norm acc) (.norm r)) pBody)

private def s_norm_case_le_cons_w2 : EnvEntry :=
  let acc := KTm.var 0; let bit := KTm.var 1; let r := KTm.var 2
  let caseTm := KTm.case bit (ktmSucc (ktmShift acc)) (ktmShift acc)
  mkSpec [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm acc) (.norm r))
          (.sub tyN1 tyN1 (.norm caseTm) (.norm (ktmCons tyTwo bit r))))
private theorem h_norm_case_le_cons_w2 : SpecValid s_norm_case_le_cons_w2 :=
  let acc := KTm.var 0; let bit := KTm.var 1; let r := KTm.var 2
  let caseTm := KTm.case bit (ktmSucc (ktmShift acc)) (ktmShift acc)
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm acc) (.norm r))
    (.sub tyN1 tyN1 (.norm caseTm) (.norm (ktmCons tyTwo bit r)))
  let motive := abstractVar 1 goal
  let caseFF := KTm.case ktmFF (ktmSucc (ktmShift acc)) (ktmShift acc)
  let pBetaFF := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift acc)) (ktmShift acc))
  let pFF := KProof.impI (.sub tyN1 tyN1 (.norm acc) (.norm r))
    (mkSubEqLe (.norm caseFF) (.norm (ktmSucc acc)) (.norm (ktmCons tyTwo ktmFF r))
      (mkCongClosed1 tyN1 .norm caseFF pBetaFF)
      (.impE (.lemma 1 [acc, ktmFF, r]) (.hyp 0)))
  let caseTT := KTm.case ktmTT (ktmSucc (ktmShift acc)) (ktmShift acc)
  let pBetaTT := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift acc)) (ktmShift acc))
  let pTT := KProof.impI (.sub tyN1 tyN1 (.norm acc) (.norm r))
    (mkSubEqLe (.norm caseTT) (.norm acc) (.norm (ktmCons tyTwo ktmTT r))
      (mkCongClosed1 tyN1 .norm caseTT pBetaTT)
      (mkLeTransI 0 (.norm acc) (.norm r) (.norm (ktmCons tyTwo ktmTT r))
        (.hyp 0) (.lemma 2 [ktmTT, r])))
  proveSpec (h_le_trans &> h_norm_succ_le_cons_w2 &> h_norm_rest_le_cons_w2 &> ev0)
    s_norm_case_le_cons_w2 (mkFastTwoCases bit motive pFF pTT)

private def s_ge13_norm_con : EnvEntry := mkSpec [tyCon2_4] (.sub tyN1 tyN1 (ktmNat 13) (.norm (.var 0)))
private theorem h_ge13_norm_con : SpecValid s_ge13_norm_con :=
  let c := KTm.var 0
  let ij := KTm.fst c; let dd := KTm.snd c
  let i := KTm.fst ij; let j := KTm.snd ij
  let d1 := KTm.fst dd; let d2 := KTm.snd dd
  let pNormIJ := mkEqTrans tyN1 (.norm ij)
    (mkCongClosed1 tyN1 .norm ij (.ax (.d2Eta ij))) (.ax (.n2Pair i j))
  let p6LeIJ := mkSubEqLe (ktmNat 6) (.add (ktmNat 3) (ktmNat 3)) (.add (.norm i) (.norm j))
    (mkEqSym tyN1 (.add (ktmNat 3) (ktmNat 3)) (mkNatPlusTmEq 3 (ktmNat 3)))
    (.impE (.impE (.lemma 2 [ktmNat 3, .norm i, ktmNat 3, .norm j])
      (.lemma 0 [i])) (.lemma 0 [j]))
  let p7LeNormIJ := mkLeEqSub (ktmNat 7) (ktmSucc (.add (.norm i) (.norm j))) (.norm ij)
    (.impE (.lemma 3 [ktmNat 6, .add (.norm i) (.norm j)]) p6LeIJ)
    (mkEqSym tyN1 (.norm ij) pNormIJ)
  let pNormDD := mkEqChain tyN1 (.norm dd)
    [ mkCongClosed1 tyN1 .norm dd (.ax (.d2Eta dd))
    , .ax (.n2Pair d1 d2)
    , mkCongClosed1 tyN1 ktmSucc (.add (.norm d1) (.norm d2))
        (mkCongClosed2 tyN1 .add (.norm d1) (ktmNat 2) (.norm d2) (ktmNat 2)
          (.lemma 1 [d1]) (.lemma 1 [d2]))
    , mkCongClosed1 tyN1 ktmSucc (.add (ktmNat 2) (ktmNat 2)) (mkNatPlusTmEq 2 (ktmNat 2)) ]
  let p5LeNormDD := mkLeEqSub (ktmNat 5) (ktmNat 5) (.norm dd)
    ((mkSubReflOfTy tyN1 (ktmNat 5)).getD .topI) (mkEqSym tyN1 (.norm dd) pNormDD)
  let pNormC := mkEqTrans tyN1 (.norm c)
    (mkCongClosed1 tyN1 .norm c (.ax (.d2Eta c))) (.ax (.n2Pair ij dd))
  let p12Le := mkSubEqLe (ktmNat 12) (.add (ktmNat 7) (ktmNat 5)) (.add (.norm ij) (.norm dd))
    (mkEqSym tyN1 (.add (ktmNat 7) (ktmNat 5)) (mkNatPlusTmEq 7 (ktmNat 5)))
    (.impE (.impE (.lemma 2 [ktmNat 7, .norm ij, ktmNat 5, .norm dd]) p7LeNormIJ) p5LeNormDD)
  let p13Le := mkLeEqSub (ktmNat 13) (ktmSucc (.add (.norm ij) (.norm dd))) (.norm c)
    (.impE (.lemma 3 [ktmNat 12, .add (.norm ij) (.norm dd)]) p12Le)
    (mkEqSym tyN1 (.norm c) pNormC)
  proveSpec (h_three_le_norm_n1 &> h_norm_two_eq_2 &> h_add_le_mono &> h_succ_le_mono &> ev0)
    s_ge13_norm_con p13Le

private def s_ge16_norm_cons_con : EnvEntry :=
  mkSpec [tyCon2_4, tyCSP2_4]
    (.sub tyN1 tyN1 (.add (ktmNat 16) (.norm (.var 1))) (.norm (ktmCons tyCon2_4 (.var 0) (.var 1))))
private theorem h_ge16_norm_cons_con : SpecValid s_ge16_norm_cons_con :=
  let c := KTm.var 0; let rest := KTm.var 1
  let nc := KTm.norm c; let nr := KTm.norm rest
  let pCons := mkNormConsEq tyCon2_4 c rest
  let pShiftSucc3 := mkEqChain tyN1 (.add (ktmAddConst 3 nc) nr)
    [ .ax (.n1AddSucc (ktmAddConst 2 nc) nr)
    , mkCongClosed1 tyN1 ktmSucc (.add (ktmAddConst 2 nc) nr) (.ax (.n1AddSucc (ktmSucc nc) nr))
    , mkCongClosed1 tyN1 (ktmAddConst 2) (.add (ktmSucc nc) nr) (.ax (.n1AddSucc nc nr))
    , mkEqSym tyN1 (.norm (ktmCons tyCon2_4 c rest)) pCons ]
  let p14 := KProof.impE (.lemma 1 [ktmNat 13, nc]) (.lemma 0 [c])
  let p15 := KProof.impE (.lemma 1 [ktmNat 14, ktmSucc nc]) p14
  let p16 := KProof.impE (.lemma 1 [ktmNat 15, ktmAddConst 2 nc]) p15
  let nrRefl := (mkSubReflOfTy tyN1 nr).getD .topI
  let pAdd := KProof.impE (.impE (.lemma 2 [ktmNat 16, ktmAddConst 3 nc, nr, nr]) p16) nrRefl
  proveSpec (h_ge13_norm_con &> h_succ_le_mono &> h_add_le_mono &> ev0) s_ge16_norm_cons_con
    (mkLeEqSub (.add (ktmNat 16) nr) (.add (ktmAddConst 3 nc) nr) (.norm (ktmCons tyCon2_4 c rest)) pAdd pShiftSucc3)

private def s_norm_rest_le_cons_con : EnvEntry :=
  mkSpec [tyCon2_4, tyCSP2_4] (.sub tyN1 tyN1 (.norm (.var 1)) (.norm (ktmCons tyCon2_4 (.var 0) (.var 1))))
private theorem h_norm_rest_le_cons_con : SpecValid s_norm_rest_le_cons_con :=
  let c := KTm.var 0; let rest := KTm.var 1; let nr := KTm.norm rest
  proveSpec (h_le_trans &> h_le_add_l &> h_ge16_norm_cons_con &> ev0) s_norm_rest_le_cons_con
    (mkLeTransI 0 nr (.add (ktmNat 16) nr) (.norm (ktmCons tyCon2_4 c rest))
      (.lemma 1 [ktmNat 16, nr]) (.lemma 2 [c, rest]))

private def s_norm_rest2_le_2cons_con : EnvEntry :=
  let nr := KTm.norm (.var 1); let nc := KTm.norm (ktmCons tyCon2_4 (.var 0) (.var 1))
  mkSpec [tyCon2_4, tyCSP2_4] (.sub tyN1 tyN1 (.add nr nr) (.add nc nc))
private theorem h_norm_rest2_le_2cons_con : SpecValid s_norm_rest2_le_2cons_con :=
  let c := KTm.var 0; let rest := KTm.var 1
  let nr := KTm.norm rest; let nc := KTm.norm (ktmCons tyCon2_4 c rest)
  let p1 := KProof.lemma 0 [c, rest]
  proveSpec (h_norm_rest_le_cons_con &> h_add_le_mono &> ev0) s_norm_rest2_le_2cons_con
    (.impE (.impE (.lemma 1 [nr, nc, nr, nc]) p1) p1)

private def s_norm_cons1_le_cons_con : EnvEntry :=
  mkSpec [tyTwo, tyW2, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (.var 1)) (.norm (.var 3)))
          (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 0) (.var 1))) (.norm (ktmCons tyCon2_4 (.var 2) (.var 3)))))
private theorem h_norm_cons1_le_cons_con : SpecValid s_norm_cons1_le_cons_con :=
  let bit := KTm.var 0; let recW := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
  let p5Le16 := mkLeAddConstI 0 1 (ktmNat 5) 11
  let p5Add := KProof.impE (.impE (.lemma 2 [ktmNat 5, ktmNat 16, .norm recW, .norm rest]) p5Le16) (.hyp 0)
  let p1 := mkSubEqLe (.norm (ktmCons tyTwo bit recW)) (.add (ktmNat 5) (.norm recW)) (.add (ktmNat 16) (.norm rest))
    (.lemma 3 [bit, recW]) p5Add
  let p2 := mkLeTransI 0 (.norm (ktmCons tyTwo bit recW)) (.add (ktmNat 16) (.norm rest)) (.norm (ktmCons tyCon2_4 c rest))
    p1 (.lemma 4 [c, rest])
  proveSpec (h_le_trans &> h_le_succ &> h_add_le_mono &> h_norm_cons_w2 &> h_ge16_norm_cons_con &> ev0)
    s_norm_cons1_le_cons_con (.impI (.sub tyN1 tyN1 (.norm recW) (.norm rest)) p2)

private def s_norm_cons6_w2 : EnvEntry :=
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2]
    (.eq tyN1 (.norm (_cons6Bits (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)))
              (.add (ktmNat 30) (.norm (.var 6))))
private theorem h_norm_cons6_w2 : SpecValid s_norm_cons6_w2 :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
  let w6 := ktmCons tyTwo b6 w; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3
  let stepCollapse (k : Nat) (bi wiNext : KTm) (pRec : KProof) : KProof :=
    mkEqChain tyN1 (.norm (ktmCons tyTwo bi wiNext))
      [ .lemma 0 [bi, wiNext]
      , mkCong tyN1 (.add (ktmNat 5) (.var 0)) (.norm wiNext) pRec
      , mkEqSym tyN1 (.add (.add (ktmNat 5) (ktmNat k)) (.norm w))
          (.lemma 1 [ktmNat 5, ktmNat k, .norm w])
      , mkCong tyN1 (.add (.var 0) (ktmShift (.norm w))) (.add (ktmNat 5) (ktmNat k))
          (mkNatPlusTmEq 5 (ktmNat k)) ]
  let p6 := KProof.lemma 0 [b6, w]
  let p5 := stepCollapse 5 b5 w6 p6
  let p4 := stepCollapse 10 b4 w5 p5
  let p3 := stepCollapse 15 b3 w4 p4
  let p2 := stepCollapse 20 b2 w3 p3
  let p1 := stepCollapse 25 b1 w2 p2
  proveSpec (h_norm_cons_w2 &> h_add_assoc &> ev0) s_norm_cons6_w2 p1

private def s_16_plus_16 : EnvEntry :=
  mkSpec [] (.eq tyN1 (.add (ktmNat 16) (ktmNat 16)) (ktmNat 32))
private theorem h_16_plus_16 : SpecValid s_16_plus_16 :=
  proveSpec ev0 s_16_plus_16 (mkNatPlusTmEq 16 (ktmNat 16))

private def s_norm_cons6_le_2cons_con : EnvEntry :=
  let nr := KTm.norm (.var 8)
  let nCons := KTm.norm (ktmCons tyCon2_4 (.var 7) (.var 8))
  let w1 := _cons6Bits (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (.var 6)) (.add nr nr))
          (.sub tyN1 tyN1 (.norm w1) (.add nCons nCons)))
private theorem h_norm_cons6_le_2cons_con : SpecValid s_norm_cons6_le_2cons_con :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5
  let recW := KTm.var 6; let c := KTm.var 7; let rest := KTm.var 8
  let nr := KTm.norm rest
  let nCons := KTm.norm (ktmCons tyCon2_4 c rest)
  let w1 := _cons6Bits b1 b2 b3 b4 b5 b6 recW
  let t16r := KTm.add (ktmNat 16) nr
  let pRearr := mkEqChain tyN1 (.add t16r t16r)
    [ .lemma 2 [ktmNat 16, nr, t16r]
    , mkCong tyN1 (.add (ktmNat 16) (.var 0)) (.add nr t16r)
        (.lemma 3 [nr, ktmNat 16, nr])
    , mkEqSym tyN1 (.add (.add (ktmNat 16) (ktmNat 16)) (.add nr nr))
        (.lemma 2 [ktmNat 16, ktmNat 16, .add nr nr])
    , mkCong tyN1 (.add (.var 0) (ktmShift (.add nr nr))) (.add (ktmNat 16) (ktmNat 16))
        (.lemma 7 []) ]
  let p16 := KProof.lemma 5 [c, rest]
  let p32Le2Cons := mkRwLeL (.add t16r t16r) (.add nCons nCons) pRearr
    (.impE (.impE (.lemma 4 [t16r, nCons, t16r, nCons]) p16) p16)
  let p30Le32 := mkLeAddConstI 0 1 (ktmNat 30) 2
  let p30Add := KProof.impE (.impE (.lemma 4 [ktmNat 30, ktmNat 32, .norm recW, .add nr nr]) p30Le32) (.hyp 0)
  let pW1Le32 := mkSubEqLe (.norm w1) (.add (ktmNat 30) (.norm recW)) (.add (ktmNat 32) (.add nr nr))
    (.lemma 6 [b1, b2, b3, b4, b5, b6, recW]) p30Add
  let pDone := mkLeTransI 0 (.norm w1) (.add (ktmNat 32) (.add nr nr)) (.add nCons nCons) pW1Le32 p32Le2Cons
  proveSpec (h_le_trans &> h_le_succ &> h_add_assoc &> h_add_left_comm &> h_add_le_mono &> h_ge16_norm_cons_con &> h_norm_cons6_w2 &> h_16_plus_16 &> ev0)
    s_norm_cons6_le_2cons_con (.impI (.sub tyN1 tyN1 (.norm recW) (.add nr nr)) pDone)

-- ============================================================================
-- Part 7: Section 3 — Unfolding Equations for All 6 Recursive Functions
-- ============================================================================

-- 0-param bounded W2 list iterators (`w2_len`, `count_ff`)
private def mkW2IterNilPrf (consBr : KTm) : KProof :=
  let cap := KTm.var 0
  let fBody := fList tyTwo
  let step := KTm.case (.var 0) ktmZeroN1 consBr
  let iterBranch := KTm.iter fBody tyN1 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift cap)
  let v := KTm.inl .one (.prod tyTwo tyW2) .unit
  let mapped := KTm.map fBody [tyW2] v [iterBranch]
  let cand := iterStepCand fBody tyN1 v step cap
  let inlU := KTm.inl .one (.prod tyTwo tyN1) .unit
  let consSub := ktmSubst (upKtm (scons inlU KTm.var)) consBr
  let pMapped := KProof.impE
    (.impE (.lemma 2 [mapped, .map .one [tyW2] .unit [iterBranch]])
      (.ax (.d5SumL .one (.prod (tyShift tyTwo) (.var 0)) [tyW2] [iterBranch] .unit)))
    (.ax (.d5One [tyW2] [iterBranch]))
  let pCandEq := mkEqTrans tyN1 cand (mkCong tyN1 step mapped pMapped)
    (.ax (.d3BetaL (.prod tyTwo tyN1) .unit ktmZeroN1 consSub))
  let pLe := mkSubEqLe (.norm ktmZeroN1) (ktmNat 3) (.norm cap) (.lemma 0 []) (.lemma 1 [cap])
  .impE (.impE (.impE (.lemma 3 [.iter fBody tyN1 (ktmNil tyTwo) step cap, cand, ktmZeroN1, cap])
    (.ax (.i1 fBody tyN1 v step cap))) pCandEq) pLe

private def mkW2IterRawConsPrf (consBr : KTm) (fOp : KTm → KTm → KTm) : KProof :=
  let cap := KTm.var 0; let h := KTm.var 1; let rest := KTm.var 2
  let fBody := fList tyTwo
  let step := KTm.case (.var 0) ktmZeroN1 consBr
  let iterBranch := KTm.iter fBody tyN1 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift cap)
  let v := KTm.inr .one (.prod tyTwo tyW2) (.pair h rest)
  let mapped := KTm.map fBody [tyW2] v [iterBranch]
  let recTm := KTm.iter fBody tyN1 rest step cap
  let cand := iterStepCand fBody tyN1 v step cap
  let inrP := KTm.inr .one (.prod tyTwo tyN1) (.pair h recTm)
  let consSub := ktmSubst (upKtm (scons inrP KTm.var)) consBr
  let pMapH := mkFastClosedMapIdTwo [tyW2] [iterBranch] h
  let pMapped := KProof.impE (.impE (.impE (.impE
    (.lemma 2 [mapped, .map (.prod (tyShift tyTwo) (.var 0)) [tyW2] (.pair h rest) [iterBranch],
               .map (tyShift tyTwo) [tyW2] h [iterBranch], .map (.var 0) [tyW2] rest [iterBranch], h, recTm])
    (.ax (.d5SumR .one (.prod (tyShift tyTwo) (.var 0)) [tyW2] [iterBranch] (.pair h rest))))
    (.ax (.d5Prod (tyShift tyTwo) (.var 0) [tyW2] [iterBranch] h rest)))
    pMapH) (.ax (.d5Var [tyW2] [iterBranch] 0 rest))
  let fstP := KTm.fst (.pair h recTm); let sndP := KTm.snd (.pair h recTm)
  let pF := mkEqTrans tyN1 (fOp fstP sndP)
    (mkCong tyN1 (fOp (.var 0) (ktmShift sndP)) fstP (.ax (.d2Fst h recTm)))
    (mkCong tyN1 (fOp (ktmShift h) (.var 0)) sndP (.ax (.d2Snd h recTm)))
  let pCandEq := mkEqChain tyN1 cand
    [ mkCong tyN1 step mapped pMapped
    , .ax (.d3BetaR .one (.pair h recTm) ktmZeroN1 consSub)
    , pF ]
  .impI (.sub tyN1 tyN1 (.norm (fOp h recTm)) (.norm cap))
    (.impE (.impE (.impE (.lemma 3 [.iter fBody tyN1 (ktmCons tyTwo h rest) step cap, cand, fOp h recTm, cap])
      (.ax (.i1 fBody tyN1 v step cap))) pCandEq) (.hyp 0))

private def mkIter0AtBndPrf (elt sig : Ty) (nilVal consBr : KTm) (fOp : KTm → KTm → KTm) : KProof :=
  let fBody := fList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterAt (cap xs : KTm) : KTm := .iter fBody sig xs step cap
  let v := KTm.var 0; let cap := KTm.var 1
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm v) cap) (.sub tyN1 tyN1 (.norm (iterAt cap v)) (.norm v))
  let phi := abstractVar 0 goal
  let pNilLe := mkLeEqSub (.norm nilVal) (ktmNat 3) (.norm (ktmNil elt))
    (mkSubEqLe (.norm nilVal) (ktmNat 3) (ktmNat 3) (.lemma 2 []) ((mkSubReflOfTy tyN1 (ktmNat 3)).getD .topI))
    (mkEqSym tyN1 (.norm (ktmNil elt)) (.lemma 3 []))
  let pNil := KProof.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap)
    (.impE (.impE (.lemma 8 [iterAt cap (ktmNil elt), nilVal, .norm (ktmNil elt)]) (.lemma 4 [cap])) pNilLe)
  let rest := KTm.var 0; let h := KTm.var 1; let capC := KTm.var 3
  let consHR := ktmCons elt h rest
  let recTm := iterAt capC rest
  let pRestLeCap := mkLeTransI 0 (.norm rest) (.norm consHR) capC (.lemma 5 [h, rest]) (.hyp 0)
  let pIH := KProof.impE (.hyp 1) pRestLeCap
  let pStepLe := KProof.impE (.lemma 6 [recTm, h, rest]) pIH
  let pFLeCap := mkLeTransI 0 (.norm (fOp h recTm)) (.norm consHR) (.norm capC)
    pStepLe (mkLeTransI 0 (.norm consHR) capC (.norm capC) (.hyp 0) (.lemma 1 [capC]))
  let pUnfold := KProof.impE (.lemma 7 [capC, h, rest]) pFLeCap
  let pCons := KProof.impI (.sub tyN1 tyN1 (.norm consHR) capC)
    (.impE (.impE (.lemma 8 [iterAt capC consHR, fOp h recTm, .norm consHR]) pUnfold) pStepLe)
  mkFastListInd elt v phi pNil pCons

private def mkIter0AtConsPrf (elt sig : Ty) (nilVal consBr : KTm) (fOp : KTm → KTm → KTm) : KProof :=
  let fBody := fList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterAt (cap xs : KTm) : KTm := .iter fBody sig xs step cap
  let cap := KTm.var 0; let h := KTm.var 1; let rest := KTm.var 2
  let consHR := ktmCons elt h rest; let recTm := iterAt cap rest
  let pRestLeCap := mkLeTransI 0 (.norm rest) (.norm consHR) cap (.lemma 3 [h, rest]) (.hyp 0)
  let pBnd := KProof.impE (.lemma 2 [rest, cap]) pRestLeCap
  let pStepLe := KProof.impE (.lemma 4 [recTm, h, rest]) pBnd
  let pFLeCap := mkLeTransI 0 (.norm (fOp h recTm)) (.norm consHR) (.norm cap)
    pStepLe (mkLeTransI 0 (.norm consHR) cap (.norm cap) (.hyp 0) (.lemma 1 [cap]))
  let pUnfold := KProof.impE (.lemma 5 [cap, h, rest]) pFLeCap
  .impI (.sub tyN1 tyN1 (.norm consHR) cap) pUnfold

private def mkIter0AtInvPrf (elt sig : Ty) (nilVal consBr : KTm) (fOp : KTm → KTm → KTm) : KProof :=
  let fBody := fList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterAt (cap xs : KTm) : KTm := .iter fBody sig xs step cap
  let v := KTm.var 0; let cap1 := KTm.var 1; let cap2 := KTm.var 2
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm v) cap1)
    (.imp (.sub tyN1 tyN1 (.norm v) cap2) (.eq sig (iterAt cap1 v) (iterAt cap2 v)))
  let phi := abstractVar 0 goal
  let pNil := KProof.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap1)
    (.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap2)
      (mkEqTrans sig (iterAt cap1 (ktmNil elt))
        (.lemma 1 [cap1]) (mkEqSym sig (iterAt cap2 (ktmNil elt)) (.lemma 1 [cap2]))))
  let rest := KTm.var 0; let h := KTm.var 1; let c1 := KTm.var 3; let c2 := KTm.var 4
  let consHR := ktmCons elt h rest
  let pR1 := mkLeTransI 0 (.norm rest) (.norm consHR) c1 (.lemma 3 [h, rest]) (.hyp 1)
  let pR2 := mkLeTransI 0 (.norm rest) (.norm consHR) c2 (.lemma 3 [h, rest]) (.hyp 0)
  let pIH := KProof.impE (.impE (.hyp 2) pR1) pR2
  let pU1 := KProof.impE (.lemma 2 [c1, h, rest]) (.hyp 1)
  let pU2 := KProof.impE (.lemma 2 [c2, h, rest]) (.hyp 0)
  let pCongF := mkCong sig (fOp (ktmShift h) (.var 0)) (iterAt c1 rest) pIH
  let pCons := KProof.impI (.sub tyN1 tyN1 (.norm consHR) c1)
    (.impI (.sub tyN1 tyN1 (.norm consHR) c2)
      (mkEqChain sig (iterAt c1 consHR) [pU1, pCongF, mkEqSym sig (iterAt c2 consHR) pU2]))
  mkFastListInd elt v phi pNil pCons

private def mkIter0ConsPrf (elt sig : Ty) (nilVal consBr : KTm) (fOp : KTm → KTm → KTm) : KProof :=
  let step := KTm.case (.var 0) nilVal consBr
  let iterAt (cap xs : KTm) : KTm := .iter (fList elt) sig xs step cap
  let h := KTm.var 0; let rest := KTm.var 1
  let consHR := ktmCons elt h rest
  let pU := KProof.impE (.lemma 0 [.norm consHR, h, rest])
    ((mkSubReflOfTy tyN1 (.norm consHR)).getD .topI)
  let pInv := KProof.impE (.impE (.lemma 1 [rest, .norm consHR, .norm rest])
    (.lemma 2 [h, rest]))
    ((mkSubReflOfTy tyN1 (.norm rest)).getD .topI)
  let pCongF := mkCong sig (fOp (ktmShift h) (.var 0)) (iterAt (.norm consHR) rest) pInv
  mkEqTrans sig (iterAt (.norm consHR) consHR) pU pCongF

-- 1. w2_len unfolding lemmas
private def _w2LenConsBr : KTm := ktmSucc (.snd (.var 0))
private def _fW2Len (_ : KTm) (recN : KTm) : KTm := ktmSucc recN

private def s_w2_len_at_nil : EnvEntry := mkSpec [tyN1] (.eq tyN1 (_w2LenAt (.var 0) (ktmNil tyTwo)) ktmZeroN1)
private theorem h_w2_len_at_nil : SpecValid s_w2_len_at_nil :=
  proveSpec (h_norm_zero_eq_3 &> h_three_le_norm_n1 &> h_suml_unit_two_n1 &> h_i1_finish_n1 &> ev0)
    s_w2_len_at_nil (mkW2IterNilPrf _w2LenConsBr)

private def s_w2_len_raw_cons : EnvEntry :=
  mkSpec [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmSucc (_w2LenAt (.var 0) (.var 2)))) (.norm (.var 0)))
          (.eq tyN1 (_w2LenAt (.var 0) (ktmCons tyTwo (.var 1) (.var 2))) (ktmSucc (_w2LenAt (.var 0) (.var 2)))))
private theorem h_w2_len_raw_cons : SpecValid s_w2_len_raw_cons :=
  proveSpec (h_map_two_ff &> h_map_two_tt &> h_sumr_pair_two_n1 &> h_i1_finish_n1 &> ev0)
    s_w2_len_raw_cons (mkW2IterRawConsPrf _w2LenConsBr _fW2Len)

private def s_w2_len_at_bnd : EnvEntry :=
  mkSpec [tyW2, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (_w2LenAt (.var 1) (.var 0))) (.norm (.var 0))))
private theorem h_w2_len_at_bnd : SpecValid s_w2_len_at_bnd :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_norm_zero_eq_3 &> h_norm_nil_two &> h_w2_len_at_nil &> h_norm_rest_le_cons_w2 &> h_norm_succ_le_cons_w2 &> h_w2_len_raw_cons &> h_eq_norm_le_n1 &> ev0)
    s_w2_len_at_bnd (mkIter0AtBndPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len)

private def s_w2_len_at_cons : EnvEntry :=
  mkSpec [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (_w2LenAt (.var 0) (ktmCons tyTwo (.var 1) (.var 2))) (ktmSucc (_w2LenAt (.var 0) (.var 2)))))
private theorem h_w2_len_at_cons : SpecValid s_w2_len_at_cons :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_w2_len_at_bnd &> h_norm_rest_le_cons_w2 &> h_norm_succ_le_cons_w2 &> h_w2_len_raw_cons &> ev0)
    s_w2_len_at_cons (mkIter0AtConsPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len)

private def s_w2_len_at_inv : EnvEntry :=
  mkSpec [tyW2, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (_w2LenAt (.var 1) (.var 0)) (_w2LenAt (.var 2) (.var 0)))))
private theorem h_w2_len_at_inv : SpecValid s_w2_len_at_inv :=
  proveSpec (h_le_trans &> h_w2_len_at_nil &> h_w2_len_at_cons &> h_norm_rest_le_cons_w2 &> ev0)
    s_w2_len_at_inv (mkIter0AtInvPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len)

private def s_w2_len_nil : EnvEntry := mkSpec [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)
private theorem h_w2_len_nil : SpecValid s_w2_len_nil :=
  proveSpec (h_w2_len_at_nil &> ev0) s_w2_len_nil (.lemma 0 [.norm (ktmNil tyTwo)])

private def s_w2_len_cons : EnvEntry :=
  mkSpec [tyTwo, tyW2] (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))
private theorem h_w2_len_cons : SpecValid s_w2_len_cons :=
  proveSpec (h_w2_len_at_cons &> h_w2_len_at_inv &> h_norm_rest_le_cons_w2 &> ev0)
    s_w2_len_cons (mkIter0ConsPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len)

-- 2. count_ff unfolding lemmas
private def _countFFConsBr : KTm := .case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1))
private def _fCountFF (h recN : KTm) : KTm := .case h (ktmSucc (ktmShift recN)) (ktmShift recN)

private def s_count_ff_at_nil : EnvEntry := mkSpec [tyN1] (.eq tyN1 (_countFFAt (.var 0) (ktmNil tyTwo)) ktmZeroN1)
private theorem h_count_ff_at_nil : SpecValid s_count_ff_at_nil :=
  proveSpec (h_norm_zero_eq_3 &> h_three_le_norm_n1 &> h_suml_unit_two_n1 &> h_i1_finish_n1 &> ev0)
    s_count_ff_at_nil (mkW2IterNilPrf _countFFConsBr)

private def s_count_ff_raw_cons : EnvEntry :=
  mkSpec [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (_fCountFF (.var 1) (_countFFAt (.var 0) (.var 2)))) (.norm (.var 0)))
          (.eq tyN1 (_countFFAt (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
            (_fCountFF (.var 1) (_countFFAt (.var 0) (.var 2)))))
private theorem h_count_ff_raw_cons : SpecValid s_count_ff_raw_cons :=
  proveSpec (h_map_two_ff &> h_map_two_tt &> h_sumr_pair_two_n1 &> h_i1_finish_n1 &> ev0)
    s_count_ff_raw_cons (mkW2IterRawConsPrf _countFFConsBr _fCountFF)

private def s_count_ff_at_bnd : EnvEntry :=
  mkSpec [tyW2, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (_countFFAt (.var 1) (.var 0))) (.norm (.var 0))))
private theorem h_count_ff_at_bnd : SpecValid s_count_ff_at_bnd :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_norm_zero_eq_3 &> h_norm_nil_two &> h_count_ff_at_nil &> h_norm_rest_le_cons_w2 &> h_norm_case_le_cons_w2 &> h_count_ff_raw_cons &> h_eq_norm_le_n1 &> ev0)
    s_count_ff_at_bnd (mkIter0AtBndPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF)

private def s_count_ff_at_cons : EnvEntry :=
  mkSpec [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (_countFFAt (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
            (_fCountFF (.var 1) (_countFFAt (.var 0) (.var 2)))))
private theorem h_count_ff_at_cons : SpecValid s_count_ff_at_cons :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_count_ff_at_bnd &> h_norm_rest_le_cons_w2 &> h_norm_case_le_cons_w2 &> h_count_ff_raw_cons &> ev0)
    s_count_ff_at_cons (mkIter0AtConsPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF)

private def s_count_ff_at_inv : EnvEntry :=
  mkSpec [tyW2, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (_countFFAt (.var 1) (.var 0)) (_countFFAt (.var 2) (.var 0)))))
private theorem h_count_ff_at_inv : SpecValid s_count_ff_at_inv :=
  proveSpec (h_le_trans &> h_count_ff_at_nil &> h_count_ff_at_cons &> h_norm_rest_le_cons_w2 &> ev0)
    s_count_ff_at_inv (mkIter0AtInvPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF)

private def s_count_ff_nil : EnvEntry := mkSpec [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1)
private theorem h_count_ff_nil : SpecValid s_count_ff_nil :=
  proveSpec (h_count_ff_at_nil &> ev0) s_count_ff_nil (.lemma 0 [.norm (ktmNil tyTwo)])

private def s_count_ff_cons : EnvEntry :=
  mkSpec [tyTwo, tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
      (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1)))))
private theorem h_count_ff_cons : SpecValid s_count_ff_cons :=
  proveSpec (h_count_ff_at_cons &> h_count_ff_at_inv &> h_norm_rest_le_cons_w2 &> ev0)
    s_count_ff_cons (mkIter0ConsPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF)

-- Factored 1-param tyCon2_4-list iterator combinators (`eval_2csp4`, `eval_2csp4_dec`, `alpha_red`)
private def _fEval2CSP4 (u c recW : KTm) : KTm :=
  ktmCons tyTwo
    (_evalCon2_4Vals (_sym4Nth u (.fst (.fst c)))
                     (_sym4Nth u (.snd (.fst c)))
                     (.snd c))
    recW

private def _fEval2CSP4Dec (p c recW : KTm) : KTm :=
  ktmCons tyTwo
    (_evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                     (_whDecode (_wh4Nth p (.snd (.fst c))))
                     (.snd c))
    recW

private def _fAlphaRed (p c recW : KTm) : KTm :=
  _cons6Bits (_chkBLR0I p c) (_chkBLR1I p c) (_chkBLR0J p c) (_chkBLR1J p c)
             (_chkXorE1 p c) (_chkXorE12 p c) recW

private def _fWHConsistent (u p c recB : KTm) : KTm :=
  _band
    (_band (_wh4Eq (_wh4Nth p (.fst (.fst c)))
                   (_whEncode (_sym4Nth u (.fst (.fst c)))))
           (_wh4Eq (_wh4Nth p (.snd (.fst c)))
                   (_whEncode (_sym4Nth u (.snd (.fst c))))))
    recB

private def s_norm_nil_two_le_norm : EnvEntry :=
  mkSpec [tyN1] (.sub tyN1 tyN1 (.norm (ktmNil tyTwo)) (.norm (.var 0)))
private theorem h_norm_nil_two_le_norm : SpecValid s_norm_nil_two_le_norm :=
  proveSpec (h_norm_nil_two &> h_three_le_norm_n1 &> ev0) s_norm_nil_two_le_norm
    (mkSubEqLe (.norm (ktmNil tyTwo)) (ktmNat 3) (.norm (.var 0)) (.lemma 0 []) (.lemma 1 [.var 0]))

private def mkFastIter1AtBndPrf (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
    (scaleNorm : KTm → KTm) (pNilScale : KProof)
    (mkStepLe : KTm → KTm → KTm → KTm → KProof → KProof) : KProof :=
  let elt := tyCon2_4; let sig := tyW2; let fBody := fList elt; let nilVal := ktmNil tyTwo
  let iterAt (cap param phi : KTm) : KTm :=
    .iter fBody sig phi (.case (.var 0) nilVal (consBrOfParam2 (ktmShift (ktmShift param)))) cap
  let v := KTm.var 0; let cap := KTm.var 1; let param := KTm.var 2
  let goal := KFm.imp (.sub tyN1 tyN1 (scaleNorm v) cap)
    (.sub tyN1 tyN1 (.norm (iterAt cap param v)) (scaleNorm v))
  let phi := abstractVar 0 goal
  let pNilValLe := mkSubEqLe (.norm nilVal) (.norm (ktmNil elt)) (scaleNorm (ktmNil elt))
    (mkEqTrans tyN1 (.norm nilVal) (.lemma 2 []) (mkEqSym tyN1 (.norm (ktmNil elt)) (.lemma 3 [])))
    pNilScale
  let pNil := KProof.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap)
    (.impE (.impE (.lemma 7 [iterAt cap param (ktmNil elt), nilVal, scaleNorm (ktmNil elt)])
      (.lemma 4 [cap, param])) pNilValLe)
  let rest := KTm.var 0; let c := KTm.var 1; let capC := KTm.var 3; let paramC := KTm.var 4
  let consCR := ktmCons elt c rest; let recTm := iterAt capC paramC rest
  let pRestLeCap := mkLeTransI 0 (scaleNorm rest) (scaleNorm consCR) capC (.lemma 5 [c, rest]) (.hyp 0)
  let pIH := KProof.impE (.hyp 1) pRestLeCap
  let pStepLe := mkStepLe paramC recTm c rest pIH
  let pFLeCap := mkLeTransI 0 (.norm (fOp paramC c recTm)) (scaleNorm consCR) (.norm capC)
    pStepLe (mkLeTransI 0 (scaleNorm consCR) capC (.norm capC) (.hyp 0) (.lemma 1 [capC]))
  let pUnfold := KProof.impE (.lemma 6 [capC, paramC, c, rest]) pFLeCap
  let pCons := KProof.impI (.sub tyN1 tyN1 (scaleNorm consCR) capC)
    (.impE (.impE (.lemma 7 [iterAt capC paramC consCR, fOp paramC c recTm, scaleNorm consCR]) pUnfold) pStepLe)
  mkFastListInd elt v phi pNil pCons

private def mkFastIter1AtConsPrf (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
    (scaleNorm : KTm → KTm) (mkStepLe : KTm → KTm → KTm → KTm → KProof → KProof) : KProof :=
  let elt := tyCon2_4; let sig := tyW2; let fBody := fList elt; let nilVal := ktmNil tyTwo
  let iterAt (cap param phi : KTm) : KTm :=
    .iter fBody sig phi (.case (.var 0) nilVal (consBrOfParam2 (ktmShift (ktmShift param)))) cap
  let cap := KTm.var 0; let param := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
  let consCR := ktmCons elt c rest; let recTm := iterAt cap param rest
  let pRestLeCap := mkLeTransI 0 (scaleNorm rest) (scaleNorm consCR) cap (.lemma 3 [c, rest]) (.hyp 0)
  let pBnd := KProof.impE (.lemma 2 [rest, cap, param]) pRestLeCap
  let pStepLe := mkStepLe param recTm c rest pBnd
  let pFLeCap := mkLeTransI 0 (.norm (fOp param c recTm)) (scaleNorm consCR) (.norm cap)
    pStepLe (mkLeTransI 0 (scaleNorm consCR) cap (.norm cap) (.hyp 0) (.lemma 1 [cap]))
  let pUnfold := KProof.impE (.lemma 4 [cap, param, c, rest]) pFLeCap
  .impI (.sub tyN1 tyN1 (scaleNorm consCR) cap) pUnfold

private def mkFastIter1AtInvPrf (consBrOfParam2 : KTm → KTm)
    (scaleNorm : KTm → KTm) (mkCongF : KTm → KTm → KTm → KTm → KProof → KProof) : KProof :=
  let elt := tyCon2_4; let sig := tyW2; let fBody := fList elt; let nilVal := ktmNil tyTwo
  let iterAt (cap param phi : KTm) : KTm :=
    .iter fBody sig phi (.case (.var 0) nilVal (consBrOfParam2 (ktmShift (ktmShift param)))) cap
  let v := KTm.var 0; let cap1 := KTm.var 1; let cap2 := KTm.var 2; let param := KTm.var 3
  let goal := KFm.imp (.sub tyN1 tyN1 (scaleNorm v) cap1)
    (.imp (.sub tyN1 tyN1 (scaleNorm v) cap2)
          (.eq sig (iterAt cap1 param v) (iterAt cap2 param v)))
  let phi := abstractVar 0 goal
  let pNil := KProof.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap1)
    (.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap2)
      (mkEqTrans sig (iterAt cap1 param (ktmNil elt))
        (.lemma 1 [cap1, param])
        (mkEqSym sig (iterAt cap2 param (ktmNil elt)) (.lemma 1 [cap2, param]))))
  let rest := KTm.var 0; let c := KTm.var 1; let c1 := KTm.var 3; let c2 := KTm.var 4; let pC := KTm.var 5
  let consCR := ktmCons elt c rest
  let pR1 := mkLeTransI 0 (scaleNorm rest) (scaleNorm consCR) c1 (.lemma 3 [c, rest]) (.hyp 1)
  let pR2 := mkLeTransI 0 (scaleNorm rest) (scaleNorm consCR) c2 (.lemma 3 [c, rest]) (.hyp 0)
  let pIH := KProof.impE (.impE (.hyp 2) pR1) pR2
  let pU1 := KProof.impE (.lemma 2 [c1, pC, c, rest]) (.hyp 1)
  let pU2 := KProof.impE (.lemma 2 [c2, pC, c, rest]) (.hyp 0)
  let pCongF := mkCongF pC c (iterAt c1 pC rest) (iterAt c2 pC rest) pIH
  let pCons := KProof.impI (.sub tyN1 tyN1 (scaleNorm consCR) c1)
    (.impI (.sub tyN1 tyN1 (scaleNorm consCR) c2)
      (mkEqChain sig (iterAt c1 pC consCR) [pU1, pCongF, mkEqSym sig (iterAt c2 pC consCR) pU2]))
  mkFastListInd elt v phi pNil pCons

private def mkFastIter1ConsPrf (consBrOfParam2 : KTm → KTm)
    (scaleNorm : KTm → KTm) (mkCongF : KTm → KTm → KTm → KTm → KProof → KProof) : KProof :=
  let elt := tyCon2_4; let sig := tyW2; let fBody := fList elt; let nilVal := ktmNil tyTwo
  let iterAt (cap param phi : KTm) : KTm :=
    .iter fBody sig phi (.case (.var 0) nilVal (consBrOfParam2 (ktmShift (ktmShift param)))) cap
  let param := KTm.var 0; let c := KTm.var 1; let rest := KTm.var 2
  let consCR := ktmCons elt c rest
  let pU := KProof.impE (.lemma 0 [scaleNorm consCR, param, c, rest])
    ((mkSubReflOfTy tyN1 (scaleNorm consCR)).getD .topI)
  let pInv := KProof.impE (.impE (.lemma 1 [rest, scaleNorm consCR, scaleNorm rest, param])
    (.lemma 2 [c, rest]))
    ((mkSubReflOfTy tyN1 (scaleNorm rest)).getD .topI)
  let pCongF := mkCongF param c (iterAt (scaleNorm consCR) param rest) (iterAt (scaleNorm rest) param rest) pInv
  mkEqTrans sig (iterAt (scaleNorm consCR) param consCR) pU pCongF

-- 3. eval_2csp4 unfolding lemmas
private def _eval2ConsBr (u2 : KTm) : KTm := _fEval2CSP4 u2 (.fst (.var 0)) (.snd (.var 0))

private def s_eval_2csp4_at_nil : EnvEntry :=
  mkSpec [tyN1, tyAssign4] (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo))
private theorem h_eval_2csp4_at_nil : SpecValid s_eval_2csp4_at_nil :=
  ⟨rfl, rfl,
    ndCSPIterNil (G := [tyN1, tyAssign4]) tyW2 (ktmNil tyTwo)
      (_eval2ConsBr (ktmShift (ktmShift (.var 1)))) (.var 0)
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl
      (ndInst0 [tyN1, tyAssign4] h_norm_nil_two_le_norm [.var 0])⟩

private def s_eval_2csp4_raw_cons : EnvEntry :=
  mkSpec [tyN1, tyAssign4, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (_fEval2CSP4 (.var 1) (.var 2) (eval_2csp4_at (.var 0) (.var 1) (.var 3)))) (.norm (.var 0)))
          (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fEval2CSP4 (.var 1) (.var 2) (eval_2csp4_at (.var 0) (.var 1) (.var 3)))))
private theorem h_eval_2csp4_raw_cons : SpecValid s_eval_2csp4_raw_cons :=
  ⟨rfl, rfl,
    ndCSPIterRawCons (G := [tyN1, tyAssign4, tyCon2_4, tyCSP2_4]) tyW2 (ktmNil tyTwo)
      (_fEval2CSP4 (.var 3) (.var 1) (.var 0)) (.var 0) (.var 2) (.var 3)
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl⟩

private def s_eval_2csp4_at_bnd : EnvEntry :=
  mkSpec [tyCSP2_4, tyN1, tyAssign4]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (eval_2csp4_at (.var 1) (.var 2) (.var 0))) (.norm (.var 0))))
private theorem h_eval_2csp4_at_bnd : SpecValid s_eval_2csp4_at_bnd :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_norm_nil_two &> h_norm_nil_con &> h_eval_2csp4_at_nil &> h_norm_rest_le_cons_con &> h_eval_2csp4_raw_cons &> h_eq_norm_le_w2 &> h_norm_cons1_le_cons_con &> ev0)
    s_eval_2csp4_at_bnd
    (mkFastIter1AtBndPrf _eval2ConsBr _fEval2CSP4 .norm
      ((mkSubReflOfTy tyN1 (.norm (ktmNil tyCon2_4))).getD .topI)
      (fun u recW c rest pIH =>
        let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
        .impE (.lemma 8 [bit, recW, c, rest]) pIH))

private def s_eval_2csp4_at_cons : EnvEntry :=
  mkSpec [tyN1, tyAssign4, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fEval2CSP4 (.var 1) (.var 2) (eval_2csp4_at (.var 0) (.var 1) (.var 3)))))
private theorem h_eval_2csp4_at_cons : SpecValid s_eval_2csp4_at_cons :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_eval_2csp4_at_bnd &> h_norm_rest_le_cons_con &> h_eval_2csp4_raw_cons &> h_norm_cons1_le_cons_con &> ev0)
    s_eval_2csp4_at_cons
    (mkFastIter1AtConsPrf _eval2ConsBr _fEval2CSP4 .norm
      (fun u recW c rest pIH =>
        let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
        .impE (.lemma 5 [bit, recW, c, rest]) pIH))

private def s_eval_2csp4_at_inv : EnvEntry :=
  mkSpec [tyCSP2_4, tyN1, tyN1, tyAssign4]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyW2 (eval_2csp4_at (.var 1) (.var 3) (.var 0)) (eval_2csp4_at (.var 2) (.var 3) (.var 0)))))
private theorem h_eval_2csp4_at_inv : SpecValid s_eval_2csp4_at_inv :=
  proveSpec (h_le_trans &> h_eval_2csp4_at_nil &> h_eval_2csp4_at_cons &> h_norm_rest_le_cons_con &> h_cons_w2_cong &> ev0)
    s_eval_2csp4_at_inv
    (mkFastIter1AtInvPrf _eval2ConsBr .norm
      (fun u c w1 w2 pEq =>
        let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
        .impE (.lemma 4 [bit, w1, w2]) pEq))

private def s_eval_2csp4_nil : EnvEntry :=
  mkSpec [tyAssign4] (.eq tyW2 (eval_2csp4 (.var 0) (ktmNil tyCon2_4)) (ktmNil tyTwo))
private theorem h_eval_2csp4_nil : SpecValid s_eval_2csp4_nil :=
  proveSpec (h_eval_2csp4_at_nil &> ev0) s_eval_2csp4_nil (.lemma 0 [.norm (ktmNil tyCon2_4), .var 0])

private def s_eval_2csp4_cons : EnvEntry :=
  mkSpec [tyAssign4, tyCon2_4, tyCSP2_4]
    (.eq tyW2 (eval_2csp4 (.var 0) (ktmCons tyCon2_4 (.var 1) (.var 2)))
      (_fEval2CSP4 (.var 0) (.var 1) (eval_2csp4 (.var 0) (.var 2))))
private theorem h_eval_2csp4_cons : SpecValid s_eval_2csp4_cons :=
  proveSpec (h_eval_2csp4_at_cons &> h_eval_2csp4_at_inv &> h_norm_rest_le_cons_con &> h_cons_w2_cong &> ev0)
    s_eval_2csp4_cons
    (mkFastIter1ConsPrf _eval2ConsBr .norm
      (fun u c w1 w2 pEq =>
        let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
        .impE (.lemma 3 [bit, w1, w2]) pEq))

-- 4. eval_2csp4_dec unfolding lemmas
private def _eval2DecConsBr (p2 : KTm) : KTm := _fEval2CSP4Dec p2 (.fst (.var 0)) (.snd (.var 0))

private def s_eval_2csp4_dec_at_nil : EnvEntry :=
  mkSpec [tyN1, tyProofWH] (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo))
private theorem h_eval_2csp4_dec_at_nil : SpecValid s_eval_2csp4_dec_at_nil :=
  ⟨rfl, rfl,
    ndCSPIterNil (G := [tyN1, tyProofWH]) tyW2 (ktmNil tyTwo)
      (_eval2DecConsBr (ktmShift (ktmShift (.var 1)))) (.var 0)
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl
      (ndInst0 [tyN1, tyProofWH] h_norm_nil_two_le_norm [.var 0])⟩

private def s_eval_2csp4_dec_raw_cons : EnvEntry :=
  mkSpec [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (_fEval2CSP4Dec (.var 1) (.var 2) (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3)))) (.norm (.var 0)))
          (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fEval2CSP4Dec (.var 1) (.var 2) (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3)))))
private theorem h_eval_2csp4_dec_raw_cons : SpecValid s_eval_2csp4_dec_raw_cons :=
  ⟨rfl, rfl,
    ndCSPIterRawCons (G := [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]) tyW2 (ktmNil tyTwo)
      (_fEval2CSP4Dec (.var 3) (.var 1) (.var 0)) (.var 0) (.var 2) (.var 3)
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl⟩

private def s_eval_2csp4_dec_at_bnd : EnvEntry :=
  mkSpec [tyCSP2_4, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (eval_2csp4_dec_at (.var 1) (.var 2) (.var 0))) (.norm (.var 0))))
private theorem h_eval_2csp4_dec_at_bnd : SpecValid s_eval_2csp4_dec_at_bnd :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_norm_nil_two &> h_norm_nil_con &> h_eval_2csp4_dec_at_nil &> h_norm_rest_le_cons_con &> h_eval_2csp4_dec_raw_cons &> h_eq_norm_le_w2 &> h_norm_cons1_le_cons_con &> ev0)
    s_eval_2csp4_dec_at_bnd
    (mkFastIter1AtBndPrf _eval2DecConsBr _fEval2CSP4Dec .norm
      ((mkSubReflOfTy tyN1 (.norm (ktmNil tyCon2_4))).getD .topI)
      (fun p recW c rest pIH =>
        let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                   (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
        .impE (.lemma 8 [bit, recW, c, rest]) pIH))

private def s_eval_2csp4_dec_at_cons : EnvEntry :=
  mkSpec [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fEval2CSP4Dec (.var 1) (.var 2) (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3)))))
private theorem h_eval_2csp4_dec_at_cons : SpecValid s_eval_2csp4_dec_at_cons :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_eval_2csp4_dec_at_bnd &> h_norm_rest_le_cons_con &> h_eval_2csp4_dec_raw_cons &> h_norm_cons1_le_cons_con &> ev0)
    s_eval_2csp4_dec_at_cons
    (mkFastIter1AtConsPrf _eval2DecConsBr _fEval2CSP4Dec .norm
      (fun p recW c rest pIH =>
        let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                   (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
        .impE (.lemma 5 [bit, recW, c, rest]) pIH))

private def s_eval_2csp4_dec_at_inv : EnvEntry :=
  mkSpec [tyCSP2_4, tyN1, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyW2 (eval_2csp4_dec_at (.var 1) (.var 3) (.var 0)) (eval_2csp4_dec_at (.var 2) (.var 3) (.var 0)))))
private theorem h_eval_2csp4_dec_at_inv : SpecValid s_eval_2csp4_dec_at_inv :=
  proveSpec (h_le_trans &> h_eval_2csp4_dec_at_nil &> h_eval_2csp4_dec_at_cons &> h_norm_rest_le_cons_con &> h_cons_w2_cong &> ev0)
    s_eval_2csp4_dec_at_inv
    (mkFastIter1AtInvPrf _eval2DecConsBr .norm
      (fun p c w1 w2 pEq =>
        let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                   (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
        .impE (.lemma 4 [bit, w1, w2]) pEq))

private def s_eval_2csp4_dec_nil : EnvEntry :=
  mkSpec [tyProofWH] (.eq tyW2 (eval_2csp4_dec (.var 0) (ktmNil tyCon2_4)) (ktmNil tyTwo))
private theorem h_eval_2csp4_dec_nil : SpecValid s_eval_2csp4_dec_nil :=
  proveSpec (h_eval_2csp4_dec_at_nil &> ev0) s_eval_2csp4_dec_nil (.lemma 0 [.norm (ktmNil tyCon2_4), .var 0])

private def s_eval_2csp4_dec_cons : EnvEntry :=
  mkSpec [tyProofWH, tyCon2_4, tyCSP2_4]
    (.eq tyW2 (eval_2csp4_dec (.var 0) (ktmCons tyCon2_4 (.var 1) (.var 2)))
      (_fEval2CSP4Dec (.var 0) (.var 1) (eval_2csp4_dec (.var 0) (.var 2))))
private theorem h_eval_2csp4_dec_cons : SpecValid s_eval_2csp4_dec_cons :=
  proveSpec (h_eval_2csp4_dec_at_cons &> h_eval_2csp4_dec_at_inv &> h_norm_rest_le_cons_con &> h_cons_w2_cong &> ev0)
    s_eval_2csp4_dec_cons
    (mkFastIter1ConsPrf _eval2DecConsBr .norm
      (fun p c w1 w2 pEq =>
        let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                   (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
        .impE (.lemma 3 [bit, w1, w2]) pEq))

-- 5. alpha_red unfolding lemmas
private def _alphaRedConsBr (p2 : KTm) : KTm := _fAlphaRed p2 (.fst (.var 0)) (.snd (.var 0))
private def _doubleNorm (v : KTm) : KTm := .add (.norm v) (.norm v)

private def s_alpha_red_at_nil : EnvEntry :=
  mkSpec [tyN1, tyProofWH] (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo))
private theorem h_alpha_red_at_nil : SpecValid s_alpha_red_at_nil :=
  ⟨rfl, rfl,
    ndCSPIterNil (G := [tyN1, tyProofWH]) tyW2 (ktmNil tyTwo)
      (_alphaRedConsBr (ktmShift (ktmShift (.var 1)))) (.var 0)
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl
      (ndInst0 [tyN1, tyProofWH] h_norm_nil_two_le_norm [.var 0])⟩

private def s_alpha_red_raw_cons : EnvEntry :=
  mkSpec [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (_fAlphaRed (.var 1) (.var 2) (alpha_red_at (.var 0) (.var 1) (.var 3)))) (.norm (.var 0)))
          (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fAlphaRed (.var 1) (.var 2) (alpha_red_at (.var 0) (.var 1) (.var 3)))))
private theorem h_alpha_red_raw_cons : SpecValid s_alpha_red_raw_cons :=
  ⟨rfl, rfl,
    ndCSPIterRawCons (G := [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]) tyW2 (ktmNil tyTwo)
      (_fAlphaRed (.var 3) (.var 1) (.var 0)) (.var 0) (.var 2) (.var 3)
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl⟩

private def s_alpha_red_at_bnd : EnvEntry :=
  mkSpec [tyCSP2_4, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (_doubleNorm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (alpha_red_at (.var 1) (.var 2) (.var 0))) (_doubleNorm (.var 0))))
private theorem h_alpha_red_at_bnd : SpecValid s_alpha_red_at_bnd :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_norm_nil_two &> h_norm_nil_con &> h_alpha_red_at_nil &> h_norm_rest2_le_2cons_con &> h_alpha_red_raw_cons &> h_eq_norm_le_w2 &> h_norm_cons6_le_2cons_con &> h_le_add_r &> ev0)
    s_alpha_red_at_bnd
    (mkFastIter1AtBndPrf _alphaRedConsBr _fAlphaRed _doubleNorm
      (.lemma 9 [.norm (ktmNil tyCon2_4), .norm (ktmNil tyCon2_4)])
      (fun p recW c rest pIH =>
        .impE (.lemma 8 [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, recW, c, rest]) pIH))

private def s_alpha_red_at_cons : EnvEntry :=
  mkSpec [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (_doubleNorm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fAlphaRed (.var 1) (.var 2) (alpha_red_at (.var 0) (.var 1) (.var 3)))))
private theorem h_alpha_red_at_cons : SpecValid s_alpha_red_at_cons :=
  proveSpec (h_le_trans &> h_n_le_norm &> h_alpha_red_at_bnd &> h_norm_rest2_le_2cons_con &> h_alpha_red_raw_cons &> h_norm_cons6_le_2cons_con &> ev0)
    s_alpha_red_at_cons
    (mkFastIter1AtConsPrf _alphaRedConsBr _fAlphaRed _doubleNorm
      (fun p recW c rest pIH =>
        .impE (.lemma 5 [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, recW, c, rest]) pIH))

private def s_alpha_red_at_inv : EnvEntry :=
  mkSpec [tyCSP2_4, tyN1, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (_doubleNorm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (_doubleNorm (.var 0)) (.var 2))
            (.eq tyW2 (alpha_red_at (.var 1) (.var 3) (.var 0)) (alpha_red_at (.var 2) (.var 3) (.var 0)))))
private theorem h_alpha_red_at_inv : SpecValid s_alpha_red_at_inv :=
  proveSpec (h_le_trans &> h_alpha_red_at_nil &> h_alpha_red_at_cons &> h_norm_rest2_le_2cons_con &> h_cons6_w2_cong &> ev0)
    s_alpha_red_at_inv
    (mkFastIter1AtInvPrf _alphaRedConsBr _doubleNorm
      (fun p c w1 w2 pEq =>
        .impE (.lemma 4 [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, w1, w2]) pEq))

private def s_alpha_red_nil : EnvEntry :=
  mkSpec [tyProofWH] (.eq tyW2 (alpha_red (.var 0) (ktmNil tyCon2_4)) (ktmNil tyTwo))
private theorem h_alpha_red_nil : SpecValid s_alpha_red_nil :=
  proveSpec (h_alpha_red_at_nil &> ev0) s_alpha_red_nil (.lemma 0 [_doubleNorm (ktmNil tyCon2_4), .var 0])

private def s_alpha_red_cons : EnvEntry :=
  mkSpec [tyProofWH, tyCon2_4, tyCSP2_4]
    (.eq tyW2 (alpha_red (.var 0) (ktmCons tyCon2_4 (.var 1) (.var 2)))
      (_fAlphaRed (.var 0) (.var 1) (alpha_red (.var 0) (.var 2))))
private theorem h_alpha_red_cons : SpecValid s_alpha_red_cons :=
  proveSpec (h_alpha_red_at_cons &> h_alpha_red_at_inv &> h_norm_rest2_le_2cons_con &> h_cons6_w2_cong &> ev0)
    s_alpha_red_cons
    (mkFastIter1ConsPrf _alphaRedConsBr _doubleNorm
      (fun p c w1 w2 pEq =>
        .impE (.lemma 3 [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, w1, w2]) pEq))

-- 6. wh_consistent unfolding lemmas
private def s_wh_consistent_nil : EnvEntry :=
  mkSpec [tyAssign4, tyProofWH] (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmNil tyCon2_4)) ktmTT)
private theorem h_wh_consistent_nil : SpecValid s_wh_consistent_nil :=
  ⟨rfl, rfl,
    ndCSPIterNil (G := [tyAssign4, tyProofWH]) tyTwo ktmTT
      (_fWHConsistent (ktmShift (ktmShift (.var 0))) (ktmShift (ktmShift (.var 1))) (.fst (.var 0)) (.snd (.var 0)))
      ktmTT rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl
      (ndInst0 [tyAssign4, tyProofWH] h_n1_refl [.norm ktmTT])⟩

private def s_wh_consistent_cons : EnvEntry :=
  let u := KTm.var 0; let p := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
  mkSpec [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4]
    (.eq tyTwo (wh_consistent u p (ktmCons tyCon2_4 c rest))
      (_fWHConsistent u p c (wh_consistent u p rest)))
private theorem h_wh_consistent_cons : SpecValid s_wh_consistent_cons :=
  let u := KTm.var 0; let p := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
  let resTm := _fWHConsistent u p c (wh_consistent u p rest)
  have hRaw : NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm resTm) (.norm ktmTT))
            (.eq tyTwo (wh_consistent u p (ktmCons tyCon2_4 c rest)) resTm)) :=
    ndCSPIterRawCons (G := [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4]) tyTwo ktmTT
      (_fWHConsistent (.var 2) (.var 3) (.var 1) (.var 0)) ktmTT c rest
      rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl
  ⟨rfl, rfl, ndImpE hRaw (ndInst0 [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4] h_norm_two_le_tt [resTm])⟩

-- ============================================================================
-- Part 8: Section 4 — Walsh-Hadamard / BLR Gadget & Alphabet Reduction Theorems
-- ============================================================================

private def _ffBit (x : KTm) : KTm := .case x (ktmNat 1) ktmZeroN1

private def _gBLR0 (w : KTm) : KTm := _beq (.fst (.fst w)) ktmFF
private def _gBLR1 (w : KTm) : KTm := _beq (_bxor (.fst (.snd w)) (.snd (.fst w))) (.snd (.snd w))
private def _gXorE1 (wi wj d : KTm) : KTm := _beq (_bxor (.fst (.snd wi)) (.fst (.snd wj))) (.fst d)
private def _gXorE12 (wi wj d : KTm) : KTm :=
  _beq (_bxor (.snd (.snd wi)) (.snd (.snd wj))) (_bxor (.fst d) (.snd d))

private def _cons6Gadget (wi wj d tailW : KTm) : KTm :=
  _cons6Bits (_gBLR0 wi) (_gBLR1 wi) (_gBLR0 wj) (_gBLR1 wj) (_gXorE1 wi wj d) (_gXorE12 wi wj d) tailW

private def _pXorFF (z : KTm) : KProof :=
  .ax (.d3BetaL .one .unit (ktmShift z) (ktmShift (_bnot z)))
private def _pXorTT (z : KTm) : KProof :=
  .ax (.d3BetaR .one .unit (ktmShift z) (ktmShift (_bnot z)))

private def s_beq_refl : EnvEntry := mkSpec [tyTwo] (.eq tyTwo (_beq (.var 0) (.var 0)) ktmTT)
private theorem h_beq_refl : SpecValid s_beq_refl :=
  let pFF := mkEqTrans tyTwo (_beq ktmFF ktmFF)
    (.ax (.d3BetaL .one .unit (ktmShift (_bnot ktmFF)) (ktmShift ktmFF)))
    (.ax (.d3BetaL .one .unit ktmTT ktmFF))
  let pTT := KProof.ax (.d3BetaR .one .unit (ktmShift (_bnot ktmTT)) (ktmShift ktmTT))
  proveSpec ev0 s_beq_refl (mkFastTwoCases (.var 0) s_beq_refl.goal pFF pTT)

private def s_beq_ff_sound : EnvEntry :=
  mkSpec [tyTwo] (.imp (.eq tyTwo (_beq ktmFF (.var 0)) ktmTT) (.eq tyTwo ktmFF (.var 0)))
private theorem h_beq_ff_sound : SpecValid s_beq_ff_sound :=
  let pFFFF := KProof.impI (.eq tyTwo (_beq ktmFF ktmFF) ktmTT) (.eqI ktmFF)
  let pBeqFFTT := KProof.ax (.d3BetaL .one .unit (ktmShift (_bnot ktmTT)) (ktmShift ktmTT))
  let pBnotTT := KProof.ax (.d3BetaR .one .unit ktmTT ktmFF)
  let pFFTT := KProof.impI (.eq tyTwo (_beq ktmFF ktmTT) ktmTT)
    (mkEqChain tyTwo ktmFF [mkEqSym tyTwo (_bnot ktmTT) pBnotTT, mkEqSym tyTwo (_beq ktmFF ktmTT) pBeqFFTT, .hyp 0])
  proveSpec ev0 s_beq_ff_sound (mkFastTwoCases (.var 0) s_beq_ff_sound.goal pFFFF pFFTT)

private def s_beq_sound : EnvEntry :=
  mkSpec [tyTwo, tyTwo] (.imp (.eq tyTwo (_beq (.var 0) (.var 1)) ktmTT) (.eq tyTwo (.var 0) (.var 1)))
private theorem h_beq_sound : SpecValid s_beq_sound :=
  let x := KTm.var 0; let y := KTm.var 1
  let motX := abstractVar 0 s_beq_sound.goal
  let pBeqTTY := KProof.ax (.d3BetaR .one .unit (ktmShift (_bnot y)) (ktmShift y))
  let pTT := KProof.impI (.eq tyTwo (_beq ktmTT y) ktmTT)
    (mkEqTrans tyTwo ktmTT (mkEqSym tyTwo (_beq ktmTT y) (.hyp 0)) pBeqTTY)
  proveSpec (h_beq_ff_sound &> ev0) s_beq_sound (mkFastTwoCases x motX (.lemma 0 [y]) pTT)

private def s_band_tt : EnvEntry :=
  mkSpec [tyTwo, tyTwo]
    (.imp (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT)
          (.and (.eq tyTwo (.var 0) ktmTT) (.eq tyTwo (.var 1) ktmTT)))
private theorem h_band_tt : SpecValid s_band_tt :=
  let x := KTm.var 0; let y := KTm.var 1
  let motX := abstractVar 0 s_band_tt.goal
  let pBandFF := KProof.ax (.d3BetaL .one .unit ktmFF (ktmShift y))
  let pFF := KProof.impI (.eq tyTwo (_band ktmFF y) ktmTT)
    (.botE (.and (.eq tyTwo ktmFF ktmTT) (.eq tyTwo y ktmTT))
      (.impE (.ax (.d3Disj .unit .unit))
        (mkEqTrans tyTwo ktmFF (mkEqSym tyTwo (_band ktmFF y) pBandFF) (.hyp 0))))
  let pBandTT := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift y))
  let pTT := KProof.impI (.eq tyTwo (_band ktmTT y) ktmTT)
    (.andI (.eqI ktmTT) (mkEqTrans tyTwo y (mkEqSym tyTwo (_band ktmTT y) pBandTT) (.hyp 0)))
  proveSpec ev0 s_band_tt (mkFastTwoCases x motX pFF pTT)

private def s_band_intro : EnvEntry :=
  mkSpec [tyTwo, tyTwo]
    (.imp (.eq tyTwo (.var 0) ktmTT)
      (.imp (.eq tyTwo (.var 1) ktmTT) (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT)))
private theorem h_band_intro : SpecValid s_band_intro :=
  let x := KTm.var 0; let y := KTm.var 1
  let p1 := mkCong tyTwo (_band (.var 0) (ktmShift y)) x (.hyp 1)
  let p2 := KProof.ax (.d3BetaR .one .unit ktmFF (ktmShift y))
  proveSpec ev0 s_band_intro
    (.impI (.eq tyTwo x ktmTT)
      (.impI (.eq tyTwo y ktmTT)
        (mkEqChain tyTwo (_band x y) [p1, p2, .hyp 0])))

private def s_bnot_bnot : EnvEntry := mkSpec [tyTwo] (.eq tyTwo (_bnot (_bnot (.var 0))) (.var 0))
private theorem h_bnot_bnot : SpecValid s_bnot_bnot :=
  let pFF := mkEqTrans tyTwo (_bnot (_bnot ktmFF))
    (mkCongClosed1 tyTwo _bnot (_bnot ktmFF) (.ax (.d3BetaL .one .unit ktmTT ktmFF)))
    (.ax (.d3BetaR .one .unit ktmTT ktmFF))
  let pTT := mkEqTrans tyTwo (_bnot (_bnot ktmTT))
    (mkCongClosed1 tyTwo _bnot (_bnot ktmTT) (.ax (.d3BetaR .one .unit ktmTT ktmFF)))
    (.ax (.d3BetaL .one .unit ktmTT ktmFF))
  proveSpec ev0 s_bnot_bnot (mkFastTwoCases (.var 0) s_bnot_bnot.goal pFF pTT)

private def s_bxor_comm_ff : EnvEntry :=
  mkSpec [tyTwo] (.eq tyTwo (_bxor ktmFF (.var 0)) (_bxor (.var 0) ktmFF))
private theorem h_bxor_comm_ff : SpecValid s_bxor_comm_ff :=
  let pTTFFEq := mkEqTrans tyTwo (_bxor ktmTT ktmFF) (_pXorTT ktmFF) (.ax (.d3BetaL .one .unit ktmTT ktmFF))
  let pFFTT := mkEqTrans tyTwo (_bxor ktmFF ktmTT) (_pXorFF ktmTT) (mkEqSym tyTwo (_bxor ktmTT ktmFF) pTTFFEq)
  proveSpec ev0 s_bxor_comm_ff
    (mkFastTwoCases (.var 0) s_bxor_comm_ff.goal (.eqI (_bxor ktmFF ktmFF)) pFFTT)

private def s_bxor_comm_tt : EnvEntry :=
  mkSpec [tyTwo] (.eq tyTwo (_bxor ktmTT (.var 0)) (_bxor (.var 0) ktmTT))
private theorem h_bxor_comm_tt : SpecValid s_bxor_comm_tt :=
  let pTTFFEq := mkEqTrans tyTwo (_bxor ktmTT ktmFF) (_pXorTT ktmFF) (.ax (.d3BetaL .one .unit ktmTT ktmFF))
  let pTTFF := mkEqTrans tyTwo (_bxor ktmTT ktmFF) pTTFFEq (mkEqSym tyTwo (_bxor ktmFF ktmTT) (_pXorFF ktmTT))
  proveSpec ev0 s_bxor_comm_tt
    (mkFastTwoCases (.var 0) s_bxor_comm_tt.goal pTTFF (.eqI (_bxor ktmTT ktmTT)))

private def s_bxor_comm : EnvEntry :=
  mkSpec [tyTwo, tyTwo] (.eq tyTwo (_bxor (.var 0) (.var 1)) (_bxor (.var 1) (.var 0)))
private theorem h_bxor_comm : SpecValid s_bxor_comm :=
  let x := KTm.var 0; let y := KTm.var 1
  proveSpec (h_bxor_comm_ff &> h_bxor_comm_tt &> ev0) s_bxor_comm
    (mkFastTwoCases x (abstractVar 0 s_bxor_comm.goal) (.lemma 0 [y]) (.lemma 1 [y]))

private def s_bxor_assoc_tt : EnvEntry :=
  mkSpec [tyTwo, tyTwo]
    (.eq tyTwo (_bxor (_bxor ktmTT (.var 0)) (.var 1)) (_bxor ktmTT (_bxor (.var 0) (.var 1))))
private theorem h_bxor_assoc_tt : SpecValid s_bxor_assoc_tt :=
  let y := KTm.var 0; let z := KTm.var 1
  let motY := abstractVar 0 s_bxor_assoc_tt.goal
  let pTTFF1 := mkEqTrans tyTwo (_bxor ktmTT ktmFF) (_pXorTT ktmFF) (.ax (.d3BetaL .one .unit ktmTT ktmFF))
  let pTTFF := mkEqTrans tyTwo (_bxor (_bxor ktmTT ktmFF) z)
    (mkEqTrans tyTwo (_bxor (_bxor ktmTT ktmFF) z)
      (mkCong tyTwo (_bxor (.var 0) (ktmShift z)) (_bxor ktmTT ktmFF) pTTFF1) (_pXorTT z))
    (mkEqSym tyTwo (_bxor ktmTT (_bxor ktmFF z))
      (mkEqTrans tyTwo (_bxor ktmTT (_bxor ktmFF z))
        (mkCong tyTwo (_bxor ktmTT (.var 0)) (_bxor ktmFF z) (_pXorFF z)) (_pXorTT z)))
  let pTTTT1 := mkEqTrans tyTwo (_bxor ktmTT ktmTT) (_pXorTT ktmTT) (.ax (.d3BetaR .one .unit ktmTT ktmFF))
  let pTTTT := mkEqTrans tyTwo (_bxor (_bxor ktmTT ktmTT) z)
    (mkEqTrans tyTwo (_bxor (_bxor ktmTT ktmTT) z)
      (mkCong tyTwo (_bxor (.var 0) (ktmShift z)) (_bxor ktmTT ktmTT) pTTTT1) (_pXorFF z))
    (mkEqSym tyTwo (_bxor ktmTT (_bxor ktmTT z))
      (mkEqChain tyTwo (_bxor ktmTT (_bxor ktmTT z))
        [_pXorTT (_bxor ktmTT z), mkCongClosed1 tyTwo _bnot (_bxor ktmTT z) (_pXorTT z), .lemma 0 [z]]))
  proveSpec (h_bnot_bnot &> ev0) s_bxor_assoc_tt (mkFastTwoCases y motY pTTFF pTTTT)

private def s_bxor_assoc : EnvEntry :=
  mkSpec [tyTwo, tyTwo, tyTwo]
    (.eq tyTwo (_bxor (_bxor (.var 0) (.var 1)) (.var 2)) (_bxor (.var 0) (_bxor (.var 1) (.var 2))))
private theorem h_bxor_assoc : SpecValid s_bxor_assoc :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let motX := abstractVar 0 s_bxor_assoc.goal
  let pFF := mkEqTrans tyTwo (_bxor (_bxor ktmFF y) z)
    (mkCong tyTwo (_bxor (.var 0) (ktmShift z)) (_bxor ktmFF y) (_pXorFF y))
    (mkEqSym tyTwo (_bxor ktmFF (_bxor y z)) (_pXorFF (_bxor y z)))
  proveSpec (h_bxor_assoc_tt &> ev0) s_bxor_assoc
    (mkFastTwoCases x motX pFF (.lemma 0 [y, z]))

private def s_xor4_swap : EnvEntry :=
  let x0 := KTm.var 0; let x1 := KTm.var 1; let y0 := KTm.var 2; let y1 := KTm.var 3
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo]
    (.eq tyTwo (_bxor (_bxor x0 x1) (_bxor y0 y1)) (_bxor (_bxor x0 y0) (_bxor x1 y1)))
private theorem h_xor4_swap : SpecValid s_xor4_swap :=
  let x0 := KTm.var 0; let x1 := KTm.var 1; let y0 := KTm.var 2; let y1 := KTm.var 3
  let pInner := mkEqChain tyTwo (_bxor x1 (_bxor y0 y1))
    [ mkEqSym tyTwo (_bxor (_bxor x1 y0) y1) (.lemma 0 [x1, y0, y1])
    , mkCong tyTwo (_bxor (.var 0) (ktmShift y1)) (_bxor x1 y0) (.lemma 1 [x1, y0])
    , .lemma 0 [y0, x1, y1] ]
  let prf := mkEqChain tyTwo (_bxor (_bxor x0 x1) (_bxor y0 y1))
    [ .lemma 0 [x0, x1, _bxor y0 y1]
    , mkCong tyTwo (_bxor (ktmShift x0) (.var 0)) (_bxor x1 (_bxor y0 y1)) pInner
    , mkEqSym tyTwo (_bxor (_bxor x0 y0) (_bxor x1 y1)) (.lemma 0 [x0, y0, _bxor x1 y1]) ]
  proveSpec (h_bxor_assoc &> h_bxor_comm &> ev0) s_xor4_swap prf

private def s_bxor_self_l : EnvEntry :=
  mkSpec [tyTwo, tyTwo] (.eq tyTwo (_bxor (.var 0) (_bxor (.var 0) (.var 1))) (.var 1))
private theorem h_bxor_self_l : SpecValid s_bxor_self_l :=
  let u := KTm.var 0; let x := KTm.var 1
  let motU := abstractVar 0 s_bxor_self_l.goal
  let pFF := mkEqTrans tyTwo (_bxor ktmFF (_bxor ktmFF x)) (_pXorFF (_bxor ktmFF x)) (_pXorFF x)
  let pTT := mkEqChain tyTwo (_bxor ktmTT (_bxor ktmTT x))
    [ _pXorTT (_bxor ktmTT x)
    , mkCongClosed1 tyTwo _bnot (_bxor ktmTT x) (_pXorTT x)
    , .lemma 0 [x] ]
  proveSpec (h_bnot_bnot &> ev0) s_bxor_self_l (mkFastTwoCases u motU pFF pTT)

private def s_xor_cancel_l : EnvEntry :=
  let u := KTm.var 0; let v := KTm.var 1; let w := KTm.var 2
  mkSpec [tyTwo, tyTwo, tyTwo]
    (.imp (.eq tyTwo (_beq (_bxor u v) (_bxor u w)) ktmTT) (.eq tyTwo (_beq v w) ktmTT))
private theorem h_xor_cancel_l : SpecValid s_xor_cancel_l :=
  let u := KTm.var 0; let v := KTm.var 1; let w := KTm.var 2
  let pEqXor := KProof.impE (.lemma 0 [_bxor u v, _bxor u w]) (.hyp 0)
  let pCong := mkCong tyTwo (_bxor (ktmShift u) (.var 0)) (_bxor u v) pEqXor
  let pVEqW := mkEqChain tyTwo v
    [ mkEqSym tyTwo (_bxor u (_bxor u v)) (.lemma 1 [u, v])
    , pCong
    , .lemma 1 [u, w] ]
  let pDone := mkEqTrans tyTwo (_beq v w)
    (mkCong tyTwo (_beq (.var 0) (ktmShift w)) v pVEqW)
    (.lemma 2 [w])
  proveSpec (h_beq_sound &> h_bxor_self_l &> h_beq_refl &> ev0) s_xor_cancel_l
    (.impI (.eq tyTwo (_beq (_bxor u v) (_bxor u w)) ktmTT) pDone)

private def s_wh4_eta : EnvEntry :=
  let w := KTm.var 0
  mkSpec [tyWH4]
    (.eq tyWH4 w (.pair (.pair (.fst (.fst w)) (.snd (.fst w))) (.pair (.fst (.snd w)) (.snd (.snd w)))))
private theorem h_wh4_eta : SpecValid s_wh4_eta :=
  let w := KTm.var 0
  let p0 := KProof.ax (.d2Eta w)
  let p1 := KProof.ax (.d2Eta (.fst w))
  let p2 := KProof.ax (.d2Eta (.snd w))
  let pPair := mkCongClosed2 tyWH4 .pair (.fst w) (.pair (.fst (.fst w)) (.snd (.fst w)))
    (.snd w) (.pair (.fst (.snd w)) (.snd (.snd w))) p1 p2
  proveSpec ev0 s_wh4_eta (mkEqTrans tyWH4 w p0 pPair)

private def s_wh_blr_iff_codeword : EnvEntry :=
  let w := KTm.var 0
  mkSpec [tyWH4]
    (.and (.imp (.eq tyTwo (_whIsLinear w) ktmTT) (.eq tyWH4 w (_whEncode (_whDecode w))))
          (.imp (.eq tyWH4 w (_whEncode (_whDecode w))) (.eq tyTwo (_whIsLinear w) ktmTT)))
private theorem h_wh_blr_iff_codeword : SpecValid s_wh_blr_iff_codeword :=
  let w := KTm.var 0
  let w00 := KTm.fst (.fst w); let w01 := KTm.snd (.fst w)
  let w10 := KTm.fst (.snd w); let w11 := KTm.snd (.snd w)
  let dec := _whDecode w
  let enc := _whEncode dec
  let xw := _bxor w10 w01
  let eTarget := KTm.pair (.pair ktmFF w01) (.pair w10 xw)
  let pDec1 := KProof.ax (.d2Fst w10 w01)
  let pDec2 := KProof.ax (.d2Snd w10 w01)
  let pEncL := mkCong tySym4 (.pair ktmFF (.var 0)) (.snd dec) pDec2
  let pEncXor := mkCongClosed2 tyTwo _bxor (.fst dec) w10 (.snd dec) w01 pDec1 pDec2
  let pEncR := mkCongClosed2 tySym4 .pair (.fst dec) w10 (_bxor (.fst dec) (.snd dec)) xw pDec1 pEncXor
  let pEncEq := mkCongClosed2 tyWH4 .pair
    (.pair ktmFF (.snd dec)) (.pair ktmFF w01)
    (.pair (.fst dec) (_bxor (.fst dec) (.snd dec))) (.pair w10 xw) pEncL pEncR
  let pBand := KProof.impE (.lemma 0 [_beq w00 ktmFF, _beq xw w11]) (.hyp 0)
  let p00 := KProof.impE (.lemma 1 [w00, ktmFF]) (.andE1 pBand)
  let p11 := KProof.impE (.lemma 1 [xw, w11]) (.andE2 pBand)
  let pPairL := mkCong tySym4 (.pair (.var 0) (ktmShift w01)) w00 p00
  let pPairR := mkCong tySym4 (.pair (ktmShift w10) (.var 0)) w11 (mkEqSym tyTwo xw p11)
  let pTup := mkCongClosed2 tyWH4 .pair (.pair w00 w01) (.pair ktmFF w01) (.pair w10 w11) (.pair w10 xw) pPairL pPairR
  let pFwd := KProof.impI (.eq tyTwo (_whIsLinear w) ktmTT)
    (mkEqChain tyWH4 w [.lemma 4 [w], pTup, mkEqSym tyWH4 enc pEncEq])
  let pWEqT := mkEqTrans tyWH4 w (.hyp 0) pEncEq
  let pW00 := mkEqChain tyTwo w00
    [ mkCongClosed1 tyTwo (fun z => .fst (.fst z)) w pWEqT
    , mkCongClosed1 tyTwo .fst (.fst eTarget) (.ax (.d2Fst (.pair ktmFF w01) (.pair w10 xw)))
    , .ax (.d2Fst ktmFF w01) ]
  let pW11 := mkEqChain tyTwo w11
    [ mkCongClosed1 tyTwo (fun z => .snd (.snd z)) w pWEqT
    , mkCongClosed1 tyTwo .snd (.snd eTarget) (.ax (.d2Snd (.pair ktmFF w01) (.pair w10 xw)))
    , .ax (.d2Snd w10 xw) ]
  let pBeq1 := mkEqTrans tyTwo (_beq w00 ktmFF)
    (mkCong tyTwo (_beq (.var 0) ktmFF) w00 pW00) (.lemma 2 [ktmFF])
  let pBeq2 := mkEqTrans tyTwo (_beq xw w11)
    (mkCong tyTwo (_beq (ktmShift xw) (.var 0)) w11 pW11) (.lemma 2 [xw])
  let pBwd := KProof.impI (.eq tyWH4 w enc)
    (.impE (.impE (.lemma 3 [_beq w00 ktmFF, _beq xw w11]) pBeq1) pBeq2)
  proveSpec (h_band_tt &> h_beq_sound &> h_beq_refl &> h_band_intro &> h_wh4_eta &> ev0)
    s_wh_blr_iff_codeword (.andI pFwd pBwd)

-- Factored 1-node variable base/step lemmas for `alpha_red_count`
private def s_count_base_abs : EnvEntry :=
  let arNil := KTm.var 0; let evNil := KTm.var 1
  mkSpec [tyW2, tyW2]
    (.imp (.eq tyW2 arNil (ktmNil tyTwo))
      (.imp (.eq tyW2 evNil (ktmNil tyTwo))
            (.eq tyN1 (w2_len arNil) (.mul (ktmNat 6) (w2_len evNil)))))
private theorem h_count_base_abs : SpecValid s_count_base_abs :=
  let arNil := KTm.var 0; let evNil := KTm.var 1
  let pL := mkEqTrans tyN1 (w2_len arNil) (mkCongClosed1 tyN1 w2_len arNil (.hyp 1)) (.lemma 0 [])
  let pEv0 := mkEqTrans tyN1 (w2_len evNil) (mkCongClosed1 tyN1 w2_len evNil (.hyp 0)) (.lemma 0 [])
  let pR := mkEqTrans tyN1 (.mul (ktmNat 6) (w2_len evNil))
    (mkCong tyN1 (.mul (ktmNat 6) (.var 0)) (w2_len evNil) pEv0) (.lemma 1 [ktmNat 6])
  let prf := KProof.impI (.eq tyW2 arNil (ktmNil tyTwo))
    (.impI (.eq tyW2 evNil (ktmNil tyTwo))
      (mkEqTrans tyN1 (w2_len arNil) pL (mkEqSym tyN1 (.mul (ktmNat 6) (w2_len evNil)) pR)))
  proveSpec (h_w2_len_nil &> h_mul_zero_r &> ev0) s_count_base_abs prf

private def s_count_step_abs : EnvEntry :=
  let arCons := KTm.var 0; let arR := KTm.var 1; let evCons := KTm.var 2; let evR := KTm.var 3
  let bitU := KTm.var 4; let b1 := KTm.var 5; let b2 := KTm.var 6; let b3 := KTm.var 7
  let b4 := KTm.var 8; let b5 := KTm.var 9; let b6 := KTm.var 10
  mkSpec [tyW2, tyW2, tyW2, tyW2, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo]
    (.imp (.eq tyW2 arCons (_cons6Bits b1 b2 b3 b4 b5 b6 arR))
      (.imp (.eq tyW2 evCons (ktmCons tyTwo bitU evR))
        (.imp (.eq tyN1 (w2_len arR) (.mul (ktmNat 6) (w2_len evR)))
              (.eq tyN1 (w2_len arCons) (.mul (ktmNat 6) (w2_len evCons))))))
private theorem h_count_step_abs : SpecValid s_count_step_abs :=
  let arCons := KTm.var 0; let arR := KTm.var 1; let evCons := KTm.var 2; let evR := KTm.var 3
  let bitU := KTm.var 4; let b1 := KTm.var 5; let b2 := KTm.var 6; let b3 := KTm.var 7
  let b4 := KTm.var 8; let b5 := KTm.var 9; let b6 := KTm.var 10
  let w6 := ktmCons tyTwo b6 arR; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3
  let pLen6 := mkEqChain tyN1 (w2_len arCons)
    [ mkCongClosed1 tyN1 w2_len arCons (.hyp 2)
    , .lemma 0 [b1, w2]
    , mkCongClosed1 tyN1 ktmSucc (w2_len w2) (.lemma 0 [b2, w3])
    , mkCongClosed1 tyN1 (ktmAddConst 2) (w2_len w3) (.lemma 0 [b3, w4])
    , mkCongClosed1 tyN1 (ktmAddConst 3) (w2_len w4) (.lemma 0 [b4, w5])
    , mkCongClosed1 tyN1 (ktmAddConst 4) (w2_len w5) (.lemma 0 [b5, w6])
    , mkCongClosed1 tyN1 (ktmAddConst 5) (w2_len w6) (.lemma 0 [b6, arR])
    , mkCongClosed1 tyN1 (ktmAddConst 6) (w2_len arR) (.hyp 0)
    , mkEqSym tyN1 (.add (ktmNat 6) (.mul (ktmNat 6) (w2_len evR)))
        (mkNatPlusTmEq 6 (.mul (ktmNat 6) (w2_len evR)))
    , mkEqSym tyN1 (.mul (ktmNat 6) (ktmSucc (w2_len evR)))
        (.lemma 1 [ktmNat 6, w2_len evR]) ]
  let pEvLen := mkEqTrans tyN1 (w2_len evCons)
    (mkCongClosed1 tyN1 w2_len evCons (.hyp 1)) (.lemma 0 [bitU, evR])
  let body := mkEqTrans tyN1 (w2_len arCons) pLen6
    (mkCong tyN1 (.mul (ktmNat 6) (.var 0)) (ktmSucc (w2_len evR))
      (mkEqSym tyN1 (w2_len evCons) pEvLen))
  let prf := KProof.impI (.eq tyW2 arCons (_cons6Bits b1 b2 b3 b4 b5 b6 arR))
    (.impI (.eq tyW2 evCons (ktmCons tyTwo bitU evR))
      (.impI (.eq tyN1 (w2_len arR) (.mul (ktmNat 6) (w2_len evR))) body))
  proveSpec (h_w2_len_cons &> h_mul_succ_r &> ev0) s_count_step_abs prf

-- Compositional O(1) macro typing & substitution commutation helpers (zero `alpha_red` unfolding)
private theorem ktmRen_subst (t : KTm) (xi : Nat → Nat) (sigma : Nat → KTm) :
    ktmRen xi (ktmSubst sigma t) = ktmSubst (fun i => ktmRen xi (sigma i)) t := by
  rw [ktmRen_as_subst, ktmSubst_comp]
  apply ktmSubst_ext; intro i; rw [← ktmRen_as_subst]

private theorem ktmSubst_up_shift (sigma : Nat → KTm) (t : KTm) :
    ktmSubst (upKtm sigma) (ktmShift t) = ktmShift (ktmSubst sigma t) := by
  unfold ktmShift
  rw [ktmSubst_ren, ktmRen_subst]
  exact ktmSubst_ext t _ _ (fun _ => rfl)

private theorem ktmSubst_up2_shift2 (sigma : Nat → KTm) (t : KTm) :
    ktmSubst (upKtm (upKtm sigma)) (ktmShift (ktmShift t)) = ktmShift (ktmShift (ktmSubst sigma t)) := by
  rw [ktmSubst_up_shift, ktmSubst_up_shift]

private theorem ktmFF_subst (sigma : Nat → KTm) : ktmSubst sigma ktmFF = ktmFF := rfl
private theorem ktmTT_subst (sigma : Nat → KTm) : ktmSubst sigma ktmTT = ktmTT := rfl
private theorem ktmZeroN1_subst (sigma : Nat → KTm) : ktmSubst sigma ktmZeroN1 = ktmZeroN1 := rfl
private theorem ktmNat6_subst (sigma : Nat → KTm) : ktmSubst sigma (ktmNat 6) = ktmNat 6 := rfl
private theorem ktmNil_subst (α : Ty) (sigma : Nat → KTm) : ktmSubst sigma (ktmNil α) = ktmNil α := rfl
private theorem ktmCons_subst (α : Ty) (sigma : Nat → KTm) (h t : KTm) :
    ktmSubst sigma (ktmCons α h t) = ktmCons α (ktmSubst sigma h) (ktmSubst sigma t) := rfl
private theorem _cons6Bits_subst (sigma : Nat → KTm) (b1 b2 b3 b4 b5 b6 w : KTm) :
    ktmSubst sigma (_cons6Bits b1 b2 b3 b4 b5 b6 w) =
      _cons6Bits (ktmSubst sigma b1) (ktmSubst sigma b2) (ktmSubst sigma b3)
        (ktmSubst sigma b4) (ktmSubst sigma b5) (ktmSubst sigma b6) (ktmSubst sigma w) := rfl

private theorem _bnot_subst (sigma : Nat → KTm) (x : KTm) :
    ktmSubst sigma (_bnot x) = _bnot (ktmSubst sigma x) := rfl

private theorem _band_subst (sigma : Nat → KTm) (a b : KTm) :
    ktmSubst sigma (_band a b) = _band (ktmSubst sigma a) (ktmSubst sigma b) := by
  simp only [_band, ktmSubst, ktmFF_subst, ktmSubst_up_shift]

private theorem _bxor_subst (sigma : Nat → KTm) (a b : KTm) :
    ktmSubst sigma (_bxor a b) = _bxor (ktmSubst sigma a) (ktmSubst sigma b) := by
  simp only [_bxor, ktmSubst, ktmSubst_up_shift, _bnot_subst]

private theorem _beq_subst (sigma : Nat → KTm) (a b : KTm) :
    ktmSubst sigma (_beq a b) = _beq (ktmSubst sigma a) (ktmSubst sigma b) := by
  simp only [_beq, ktmSubst, ktmSubst_up_shift, _bnot_subst]

private theorem _listTail_var0_subst (elt : Ty) (sigma : Nat → KTm) :
    ktmSubst (upKtm (upKtm sigma)) (_listTail elt (.var 0)) = _listTail elt (.var 0) := rfl

private theorem _listDrop_subst (elt : Ty) (sigma : Nat → KTm) (xs k : KTm) :
    ktmSubst sigma (_listDrop elt xs k) = _listDrop elt (ktmSubst sigma xs) (ktmSubst sigma k) := by
  simp only [_listDrop, ktmSubst, ktmSubst_up2_shift2, _listTail_var0_subst]; rfl

private theorem _sym4Nth_subst (sigma : Nat → KTm) (u idx : KTm) :
    ktmSubst sigma (_sym4Nth u idx) = _sym4Nth (ktmSubst sigma u) (ktmSubst sigma idx) := by
  simp only [_sym4Nth, _listNth, _listHead, ktmSubst, _listDrop_subst]; rfl

private theorem _wh4Nth_subst (sigma : Nat → KTm) (p idx : KTm) :
    ktmSubst sigma (_wh4Nth p idx) = _wh4Nth (ktmSubst sigma p) (ktmSubst sigma idx) := by
  simp only [_wh4Nth, _listNth, _listHead, ktmSubst, _listDrop_subst]; rfl

private theorem _whEncode_subst (sigma : Nat → KTm) (a : KTm) :
    ktmSubst sigma (_whEncode a) = _whEncode (ktmSubst sigma a) := by
  simp only [_whEncode, ktmSubst, ktmFF_subst, _bxor_subst]

private theorem _whDecode_subst (sigma : Nat → KTm) (t : KTm) :
    ktmSubst sigma (_whDecode t) = _whDecode (ktmSubst sigma t) := rfl

private theorem _wh4Eq_subst (sigma : Nat → KTm) (a b : KTm) :
    ktmSubst sigma (_wh4Eq a b) = _wh4Eq (ktmSubst sigma a) (ktmSubst sigma b) := by
  simp only [_wh4Eq, _band_subst, _beq_subst, ktmSubst]

private theorem _evalCon2_4Vals_subst (sigma : Nat → KTm) (a b d : KTm) :
    ktmSubst sigma (_evalCon2_4Vals a b d) =
      _evalCon2_4Vals (ktmSubst sigma a) (ktmSubst sigma b) (ktmSubst sigma d) := by
  simp only [_evalCon2_4Vals, _band_subst, _beq_subst, _bxor_subst, ktmSubst]

private theorem _chkBLR0I_subst (sigma : Nat → KTm) (p c : KTm) :
    ktmSubst sigma (_chkBLR0I p c) = _chkBLR0I (ktmSubst sigma p) (ktmSubst sigma c) := by
  simp only [_chkBLR0I, _beq_subst, _wh4Nth_subst, ktmFF_subst, ktmSubst]

private theorem _chkBLR1I_subst (sigma : Nat → KTm) (p c : KTm) :
    ktmSubst sigma (_chkBLR1I p c) = _chkBLR1I (ktmSubst sigma p) (ktmSubst sigma c) := by
  simp only [_chkBLR1I, _beq_subst, _bxor_subst, _wh4Nth_subst, ktmSubst]

private theorem _chkBLR0J_subst (sigma : Nat → KTm) (p c : KTm) :
    ktmSubst sigma (_chkBLR0J p c) = _chkBLR0J (ktmSubst sigma p) (ktmSubst sigma c) := by
  simp only [_chkBLR0J, _beq_subst, _wh4Nth_subst, ktmFF_subst, ktmSubst]

private theorem _chkBLR1J_subst (sigma : Nat → KTm) (p c : KTm) :
    ktmSubst sigma (_chkBLR1J p c) = _chkBLR1J (ktmSubst sigma p) (ktmSubst sigma c) := by
  simp only [_chkBLR1J, _beq_subst, _bxor_subst, _wh4Nth_subst, ktmSubst]

private theorem _chkXorE1_subst (sigma : Nat → KTm) (p c : KTm) :
    ktmSubst sigma (_chkXorE1 p c) = _chkXorE1 (ktmSubst sigma p) (ktmSubst sigma c) := by
  simp only [_chkXorE1, _beq_subst, _bxor_subst, _wh4Nth_subst, ktmSubst]

private theorem _chkXorE12_subst (sigma : Nat → KTm) (p c : KTm) :
    ktmSubst sigma (_chkXorE12 p c) = _chkXorE12 (ktmSubst sigma p) (ktmSubst sigma c) := by
  simp only [_chkXorE12, _beq_subst, _bxor_subst, _wh4Nth_subst, ktmSubst]

private theorem w2_len_subst (sigma : Nat → KTm) (w : KTm) :
    ktmSubst sigma (w2_len w) = w2_len (ktmSubst sigma w) := rfl

private theorem count_ff_subst (sigma : Nat → KTm) (w : KTm) :
    ktmSubst sigma (count_ff w) = count_ff (ktmSubst sigma w) := rfl

private theorem eval_2csp4_at_subst (sigma : Nat → KTm) (cap u phi : KTm) :
    ktmSubst sigma (eval_2csp4_at cap u phi) =
      eval_2csp4_at (ktmSubst sigma cap) (ktmSubst sigma u) (ktmSubst sigma phi) := by
  simp only [eval_2csp4_at, ktmSubst, ktmNil_subst, ktmCons_subst,
    _evalCon2_4Vals_subst, _sym4Nth_subst, ktmSubst_up2_shift2]
  rfl

private theorem eval_2csp4_subst (sigma : Nat → KTm) (u phi : KTm) :
    ktmSubst sigma (eval_2csp4 u phi) = eval_2csp4 (ktmSubst sigma u) (ktmSubst sigma phi) := by
  simp only [eval_2csp4, eval_2csp4_at_subst, ktmSubst]

private theorem eval_2csp4_dec_at_subst (sigma : Nat → KTm) (cap p phi : KTm) :
    ktmSubst sigma (eval_2csp4_dec_at cap p phi) =
      eval_2csp4_dec_at (ktmSubst sigma cap) (ktmSubst sigma p) (ktmSubst sigma phi) := by
  simp only [eval_2csp4_dec_at, ktmSubst, ktmNil_subst, ktmCons_subst,
    _evalCon2_4Vals_subst, _whDecode_subst, _wh4Nth_subst, ktmSubst_up2_shift2]
  rfl

private theorem eval_2csp4_dec_subst (sigma : Nat → KTm) (p phi : KTm) :
    ktmSubst sigma (eval_2csp4_dec p phi) = eval_2csp4_dec (ktmSubst sigma p) (ktmSubst sigma phi) := by
  simp only [eval_2csp4_dec, eval_2csp4_dec_at_subst, ktmSubst]

private theorem alpha_red_at_subst (sigma : Nat → KTm) (cap p phi : KTm) :
    ktmSubst sigma (alpha_red_at cap p phi) =
      alpha_red_at (ktmSubst sigma cap) (ktmSubst sigma p) (ktmSubst sigma phi) := by
  simp only [alpha_red_at, ktmSubst, ktmNil_subst, ktmCons_subst,
    _chkBLR0I_subst, _chkBLR1I_subst, _chkBLR0J_subst, _chkBLR1J_subst,
    _chkXorE1_subst, _chkXorE12_subst, ktmSubst_up2_shift2]
  rfl

private theorem alpha_red_subst (sigma : Nat → KTm) (p phi : KTm) :
    ktmSubst sigma (alpha_red p phi) = alpha_red (ktmSubst sigma p) (ktmSubst sigma phi) := by
  simp only [alpha_red, alpha_red_at_subst, ktmSubst]

private theorem wh_consistent_subst (sigma : Nat → KTm) (u p phi : KTm) :
    ktmSubst sigma (wh_consistent u p phi) =
      wh_consistent (ktmSubst sigma u) (ktmSubst sigma p) (ktmSubst sigma phi) := by
  simp only [wh_consistent, ktmSubst, ktmTT_subst, _band_subst, _wh4Eq_subst,
    _wh4Nth_subst, _whEncode_subst, _sym4Nth_subst, ktmSubst_up2_shift2]
  rfl

private theorem _fEval2CSP4_subst (sigma : Nat → KTm) (u c recW : KTm) :
    ktmSubst sigma (_fEval2CSP4 u c recW) =
      _fEval2CSP4 (ktmSubst sigma u) (ktmSubst sigma c) (ktmSubst sigma recW) := by
  simp only [_fEval2CSP4, ktmCons_subst, _evalCon2_4Vals_subst, _sym4Nth_subst, ktmSubst]

private theorem _fEval2CSP4Dec_subst (sigma : Nat → KTm) (p c recW : KTm) :
    ktmSubst sigma (_fEval2CSP4Dec p c recW) =
      _fEval2CSP4Dec (ktmSubst sigma p) (ktmSubst sigma c) (ktmSubst sigma recW) := by
  simp only [_fEval2CSP4Dec, ktmCons_subst, _evalCon2_4Vals_subst, _whDecode_subst, _wh4Nth_subst, ktmSubst]

private theorem _fAlphaRed_subst (sigma : Nat → KTm) (p c recW : KTm) :
    ktmSubst sigma (_fAlphaRed p c recW) =
      _fAlphaRed (ktmSubst sigma p) (ktmSubst sigma c) (ktmSubst sigma recW) := by
  simp only [_fAlphaRed, _cons6Bits_subst, _chkBLR0I_subst, _chkBLR1I_subst,
    _chkBLR0J_subst, _chkBLR1J_subst, _chkXorE1_subst, _chkXorE12_subst]

private theorem _fWHConsistent_subst (sigma : Nat → KTm) (u p c recB : KTm) :
    ktmSubst sigma (_fWHConsistent u p c recB) =
      _fWHConsistent (ktmSubst sigma u) (ktmSubst sigma p) (ktmSubst sigma c) (ktmSubst sigma recB) := by
  simp only [_fWHConsistent, _band_subst, _wh4Eq_subst, _wh4Nth_subst, _whEncode_subst, _sym4Nth_subst, ktmSubst]

private theorem _cons6Gadget_subst (sigma : Nat → KTm) (wi wj d w : KTm) :
    ktmSubst sigma (_cons6Gadget wi wj d w) =
      _cons6Gadget (ktmSubst sigma wi) (ktmSubst sigma wj) (ktmSubst sigma d) (ktmSubst sigma w) := by
  simp only [_cons6Gadget, _cons6Bits_subst, _gBLR0, _gBLR1, _gXorE1, _gXorE12,
    _beq_subst, _bxor_subst, ktmFF_subst, ktmSubst]

private theorem _cons6Gadget_eq_fAlphaRed (p c w : KTm) :
    _cons6Gadget (_wh4Nth p (.fst (.fst c))) (_wh4Nth p (.snd (.fst c))) (.snd c) w = _fAlphaRed p c w := rfl

private theorem inferKType_add {G : Ctx} {a b : KTm}
    (hA : inferKType G a = some tyN1) (hB : inferKType G b = some tyN1) :
    inferKType G (.add a b) = some tyN1 := by
  simp only [inferKType, hA, hB]; rfl

private theorem inferKType_mul {G : Ctx} {a b : KTm}
    (hA : inferKType G a = some tyN1) (hB : inferKType G b = some tyN1) :
    inferKType G (.mul a b) = some tyN1 := by
  simp only [inferKType, hA, hB]; rfl

private theorem inferKType_out {G : Ctx} {f : Ty} {u : KTm}
    (hU : inferKType G u = some (.mu f)) :
    inferKType G (.out u) = some (unfoldMu f) := by
  simp only [inferKType, hU]

private theorem inferKType_cons_two {G : Ctx} {h t : KTm}
    (hh : inferKType G h = some tyTwo) (ht : inferKType G t = some tyW2) :
    inferKType G (ktmCons tyTwo h t) = some tyW2 := by
  have hInr : inferKType G (.inr .one (.prod tyTwo tyW2) (.pair h t)) =
      some (.sum .one (.prod tyTwo tyW2)) :=
    inferKType_inr rfl (inferKType_pair hh ht)
  simp only [ktmCons, inferKType, hInr]; rfl

private theorem inferKType_bnot {G : Ctx} {x : KTm}
    (hX : inferKType G x = some tyTwo) : inferKType G (_bnot x) = some tyTwo :=
  inferKType_case hX rfl rfl

private theorem inferKType_band {G : Ctx} {a b : KTm}
    (hA : inferKType G a = some tyTwo) (hB : inferKType G b = some tyTwo) :
    inferKType G (_band a b) = some tyTwo :=
  inferKType_case hA rfl (inferKType_ren b G (.one :: G) Nat.succ tyTwo hB ctx_cons_succ)

private theorem inferKType_bxor {G : Ctx} {a b : KTm}
    (hA : inferKType G a = some tyTwo) (hB : inferKType G b = some tyTwo) :
    inferKType G (_bxor a b) = some tyTwo :=
  inferKType_case hA
    (inferKType_ren b G (.one :: G) Nat.succ tyTwo hB ctx_cons_succ)
    (inferKType_ren (_bnot b) G (.one :: G) Nat.succ tyTwo (inferKType_bnot hB) ctx_cons_succ)

private theorem inferKType_beq {G : Ctx} {a b : KTm}
    (hA : inferKType G a = some tyTwo) (hB : inferKType G b = some tyTwo) :
    inferKType G (_beq a b) = some tyTwo :=
  inferKType_case hA
    (inferKType_ren (_bnot b) G (.one :: G) Nat.succ tyTwo (inferKType_bnot hB) ctx_cons_succ)
    (inferKType_ren b G (.one :: G) Nat.succ tyTwo hB ctx_cons_succ)

private theorem inferKType_shift2 {G : Ctx} {s1 s2 tau : Ty} {t : KTm}
    (hT : inferKType G t = some tau) :
    inferKType (s1 :: s2 :: G) (ktmShift (ktmShift t)) = some tau :=
  inferKType_ren (ktmShift t) (s2 :: G) (s1 :: s2 :: G) Nat.succ tau
    (inferKType_ren t G (s2 :: G) Nat.succ tau hT ctx_cons_succ) ctx_cons_succ

private theorem inferKType_sym4Nth {G : Ctx} {u idx : KTm}
    (hU : inferKType G u = some tyAssign4) (hIdx : inferKType G idx = some tyN1) :
    inferKType G (_sym4Nth u idx) = some tySym4 := by
  have hDrop : inferKType G (_listDrop tySym4 u idx) = some tyAssign4 :=
    inferKType_iter rfl hIdx (inferKType_case rfl (inferKType_shift2 hU) rfl) hU
  exact inferKType_case (inferKType_out hDrop) rfl rfl

private theorem inferKType_wh4Nth {G : Ctx} {p idx : KTm}
    (hP : inferKType G p = some tyProofWH) (hIdx : inferKType G idx = some tyN1) :
    inferKType G (_wh4Nth p idx) = some tyWH4 := by
  have hDrop : inferKType G (_listDrop tyWH4 p idx) = some tyProofWH :=
    inferKType_iter rfl hIdx (inferKType_case rfl (inferKType_shift2 hP) rfl) hP
  exact inferKType_case (inferKType_out hDrop) rfl rfl

private theorem inferKType_whEncode {G : Ctx} {a : KTm}
    (hA : inferKType G a = some tySym4) : inferKType G (_whEncode a) = some tyWH4 :=
  inferKType_pair (inferKType_pair rfl (inferKType_snd hA))
    (inferKType_pair (inferKType_fst hA) (inferKType_bxor (inferKType_fst hA) (inferKType_snd hA)))

private theorem inferKType_whDecode {G : Ctx} {t : KTm}
    (hT : inferKType G t = some tyWH4) : inferKType G (_whDecode t) = some tySym4 :=
  inferKType_pair (inferKType_fst (inferKType_snd hT)) (inferKType_snd (inferKType_fst hT))

private theorem inferKType_wh4Eq {G : Ctx} {a b : KTm}
    (hA : inferKType G a = some tyWH4) (hB : inferKType G b = some tyWH4) :
    inferKType G (_wh4Eq a b) = some tyTwo :=
  inferKType_band
    (inferKType_band
      (inferKType_beq (inferKType_fst (inferKType_fst hA)) (inferKType_fst (inferKType_fst hB)))
      (inferKType_beq (inferKType_snd (inferKType_fst hA)) (inferKType_snd (inferKType_fst hB))))
    (inferKType_band
      (inferKType_beq (inferKType_fst (inferKType_snd hA)) (inferKType_fst (inferKType_snd hB)))
      (inferKType_beq (inferKType_snd (inferKType_snd hA)) (inferKType_snd (inferKType_snd hB))))

private theorem inferKType_evalCon2_4Vals {G : Ctx} {a b d : KTm}
    (hA : inferKType G a = some tySym4) (hB : inferKType G b = some tySym4)
    (hD : inferKType G d = some tySym4) :
    inferKType G (_evalCon2_4Vals a b d) = some tyTwo :=
  inferKType_band
    (inferKType_beq (inferKType_bxor (inferKType_fst hA) (inferKType_fst hB)) (inferKType_fst hD))
    (inferKType_beq (inferKType_bxor (inferKType_snd hA) (inferKType_snd hB)) (inferKType_snd hD))

private theorem inferKType_chkBLR0I {G : Ctx} {p c : KTm}
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4) :
    inferKType G (_chkBLR0I p c) = some tyTwo :=
  have hw := inferKType_wh4Nth hP (inferKType_fst (inferKType_fst hC))
  inferKType_beq (inferKType_fst (inferKType_fst hw)) rfl

private theorem inferKType_chkBLR1I {G : Ctx} {p c : KTm}
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4) :
    inferKType G (_chkBLR1I p c) = some tyTwo :=
  have hw := inferKType_wh4Nth hP (inferKType_fst (inferKType_fst hC))
  inferKType_beq
    (inferKType_bxor (inferKType_fst (inferKType_snd hw)) (inferKType_snd (inferKType_fst hw)))
    (inferKType_snd (inferKType_snd hw))

private theorem inferKType_chkBLR0J {G : Ctx} {p c : KTm}
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4) :
    inferKType G (_chkBLR0J p c) = some tyTwo :=
  have hw := inferKType_wh4Nth hP (inferKType_snd (inferKType_fst hC))
  inferKType_beq (inferKType_fst (inferKType_fst hw)) rfl

private theorem inferKType_chkBLR1J {G : Ctx} {p c : KTm}
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4) :
    inferKType G (_chkBLR1J p c) = some tyTwo :=
  have hw := inferKType_wh4Nth hP (inferKType_snd (inferKType_fst hC))
  inferKType_beq
    (inferKType_bxor (inferKType_fst (inferKType_snd hw)) (inferKType_snd (inferKType_fst hw)))
    (inferKType_snd (inferKType_snd hw))

private theorem inferKType_chkXorE1 {G : Ctx} {p c : KTm}
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4) :
    inferKType G (_chkXorE1 p c) = some tyTwo :=
  have hwi := inferKType_wh4Nth hP (inferKType_fst (inferKType_fst hC))
  have hwj := inferKType_wh4Nth hP (inferKType_snd (inferKType_fst hC))
  inferKType_beq
    (inferKType_bxor (inferKType_fst (inferKType_snd hwi)) (inferKType_fst (inferKType_snd hwj)))
    (inferKType_fst (inferKType_snd hC))

private theorem inferKType_chkXorE12 {G : Ctx} {p c : KTm}
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4) :
    inferKType G (_chkXorE12 p c) = some tyTwo :=
  have hwi := inferKType_wh4Nth hP (inferKType_fst (inferKType_fst hC))
  have hwj := inferKType_wh4Nth hP (inferKType_snd (inferKType_fst hC))
  inferKType_beq
    (inferKType_bxor (inferKType_snd (inferKType_snd hwi)) (inferKType_snd (inferKType_snd hwj)))
    (inferKType_bxor (inferKType_fst (inferKType_snd hC)) (inferKType_snd (inferKType_snd hC)))

private theorem inferKType_w2_len {G : Ctx} {w : KTm}
    (hW : inferKType G w = some tyW2) : inferKType G (w2_len w) = some tyN1 :=
  inferKType_iter rfl hW rfl (inferKType_norm hW)

private theorem inferKType_count_ff {G : Ctx} {w : KTm}
    (hW : inferKType G w = some tyW2) : inferKType G (count_ff w) = some tyN1 :=
  inferKType_iter rfl hW rfl (inferKType_norm hW)

private theorem inferKType_eval_2csp4 {G : Ctx} {u phi : KTm}
    (hU : inferKType G u = some tyAssign4) (hPhi : inferKType G phi = some tyCSP2_4) :
    inferKType G (eval_2csp4 u phi) = some tyW2 :=
  have hU2 : inferKType (.prod tyCon2_4 tyW2 :: .sum .one (.prod tyCon2_4 tyW2) :: G)
      (ktmShift (ktmShift u)) = some tyAssign4 := inferKType_shift2 hU
  have hC0 : inferKType (.prod tyCon2_4 tyW2 :: .sum .one (.prod tyCon2_4 tyW2) :: G)
      (.fst (.var 0)) = some tyCon2_4 := rfl
  inferKType_iter rfl hPhi
    (inferKType_case rfl rfl
      (inferKType_cons_two
        (inferKType_evalCon2_4Vals
          (inferKType_sym4Nth hU2 (inferKType_fst (inferKType_fst hC0)))
          (inferKType_sym4Nth hU2 (inferKType_snd (inferKType_fst hC0)))
          (inferKType_snd hC0))
        rfl))
    (inferKType_norm hPhi)

private theorem inferKType_eval_2csp4_dec {G : Ctx} {p phi : KTm}
    (hP : inferKType G p = some tyProofWH) (hPhi : inferKType G phi = some tyCSP2_4) :
    inferKType G (eval_2csp4_dec p phi) = some tyW2 :=
  have hP2 : inferKType (.prod tyCon2_4 tyW2 :: .sum .one (.prod tyCon2_4 tyW2) :: G)
      (ktmShift (ktmShift p)) = some tyProofWH := inferKType_shift2 hP
  have hC0 : inferKType (.prod tyCon2_4 tyW2 :: .sum .one (.prod tyCon2_4 tyW2) :: G)
      (.fst (.var 0)) = some tyCon2_4 := rfl
  inferKType_iter rfl hPhi
    (inferKType_case rfl rfl
      (inferKType_cons_two
        (inferKType_evalCon2_4Vals
          (inferKType_whDecode (inferKType_wh4Nth hP2 (inferKType_fst (inferKType_fst hC0))))
          (inferKType_whDecode (inferKType_wh4Nth hP2 (inferKType_snd (inferKType_fst hC0))))
          (inferKType_snd hC0))
        rfl))
    (inferKType_norm hPhi)

private theorem inferKType_alpha_red {G : Ctx} {p phi : KTm}
    (hP : inferKType G p = some tyProofWH) (hPhi : inferKType G phi = some tyCSP2_4) :
    inferKType G (alpha_red p phi) = some tyW2 :=
  have hP2 : inferKType (.prod tyCon2_4 tyW2 :: .sum .one (.prod tyCon2_4 tyW2) :: G)
      (ktmShift (ktmShift p)) = some tyProofWH := inferKType_shift2 hP
  have hC0 : inferKType (.prod tyCon2_4 tyW2 :: .sum .one (.prod tyCon2_4 tyW2) :: G)
      (.fst (.var 0)) = some tyCon2_4 := rfl
  inferKType_iter rfl hPhi
    (inferKType_case rfl rfl
      (inferKType_cons_two (inferKType_chkBLR0I hP2 hC0)
        (inferKType_cons_two (inferKType_chkBLR1I hP2 hC0)
          (inferKType_cons_two (inferKType_chkBLR0J hP2 hC0)
            (inferKType_cons_two (inferKType_chkBLR1J hP2 hC0)
              (inferKType_cons_two (inferKType_chkXorE1 hP2 hC0)
                (inferKType_cons_two (inferKType_chkXorE12 hP2 hC0) rfl)))))))
    (inferKType_add (inferKType_norm hPhi) (inferKType_norm hPhi))

private theorem inferKType_wh_consistent {G : Ctx} {u p phi : KTm}
    (hU : inferKType G u = some tyAssign4) (hP : inferKType G p = some tyProofWH)
    (hPhi : inferKType G phi = some tyCSP2_4) :
    inferKType G (wh_consistent u p phi) = some tyTwo :=
  have hU2 : inferKType (.prod tyCon2_4 tyTwo :: .sum .one (.prod tyCon2_4 tyTwo) :: G)
      (ktmShift (ktmShift u)) = some tyAssign4 := inferKType_shift2 hU
  have hP2 : inferKType (.prod tyCon2_4 tyTwo :: .sum .one (.prod tyCon2_4 tyTwo) :: G)
      (ktmShift (ktmShift p)) = some tyProofWH := inferKType_shift2 hP
  have hC0 : inferKType (.prod tyCon2_4 tyTwo :: .sum .one (.prod tyCon2_4 tyTwo) :: G)
      (.fst (.var 0)) = some tyCon2_4 := rfl
  have hIdx1 := inferKType_fst (inferKType_fst hC0)
  have hIdx2 := inferKType_snd (inferKType_fst hC0)
  inferKType_iter rfl hPhi
    (inferKType_case rfl rfl
      (inferKType_band
        (inferKType_band
          (inferKType_wh4Eq (inferKType_wh4Nth hP2 hIdx1)
            (inferKType_whEncode (inferKType_sym4Nth hU2 hIdx1)))
          (inferKType_wh4Eq (inferKType_wh4Nth hP2 hIdx2)
            (inferKType_whEncode (inferKType_sym4Nth hU2 hIdx2))))
        rfl))
    rfl

private theorem ndInst0Eq (G : Ctx) {s : EnvEntry} {target : KFm}
    (hs : SpecValid s) (args : List KTm)
    (hctx : wfCtx G = true)
    (hargs : checkKArgs G args s.ctx = true)
    (heq : kfmInstArgs args s.goal = target)
    (hfp : s.fp = Footprint.muIPV := by rfl) :
    NDPrv Footprint.muIPV G [] target := by
  rw [← heq, ← hfp]
  exact ndInstArgs args hs.1 hs.2.1 hs.2.2 hctx hargs

private theorem ndCSPIndEq {G : Ctx} (u : KTm) (phi goalU goalNil goalCons : KFm)
    (hCtx : wfCtx G = true)
    (hU : inferKType G u = some tyCSP2_4)
    (hPhi : checkKFm (tyCSP2_4 :: G) phi = true)
    (hD0 : isDelta0 phi = true)
    (hEqU : kfmSubst0 u phi = goalU)
    (hEqNil : kfmSubst0 (ktmNil tyCon2_4) phi = goalNil)
    (hEqCons : KFm.imp (kfmRen (upRen Nat.succ) phi)
                       (kfmSubst (scons (ktmCons tyCon2_4 (.var 1) (.var 0)) (fun i => .var (i + 2))) phi) = goalCons)
    (hNil : NDPrv Footprint.muIPV G [] goalNil)
    (hCons : NDPrv Footprint.muIPV (tyCSP2_4 :: tyCon2_4 :: G) [] goalCons) :
    NDPrv Footprint.muIPV G [] goalU := by
  rw [← hEqU]
  rw [← hEqNil] at hNil
  rw [← hEqCons] at hCons
  exact ndCSPInd u phi hCtx hU hPhi hD0 hNil hCons

private theorem nd_alpha_red_nil {G : Ctx} {p : KTm}
    (hCtx : wfCtx G = true) (hP : inferKType G p = some tyProofWH) :
    NDPrv Footprint.muIPV G [] (.eq tyW2 (alpha_red p (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  ndInst0Eq G h_alpha_red_nil [p] hCtx (checkKArgs_cons hP rfl)
    (by simp only [s_alpha_red_nil, mkSpec, kfmInstArgs, kfmSubst, alpha_red_subst, ktmNil_subst]; rfl)

private theorem nd_alpha_red_cons {G : Ctx} {p c rest : KTm}
    (hCtx : wfCtx G = true) (hP : inferKType G p = some tyProofWH)
    (hC : inferKType G c = some tyCon2_4) (hR : inferKType G rest = some tyCSP2_4) :
    NDPrv Footprint.muIPV G []
      (.eq tyW2 (alpha_red p (ktmCons tyCon2_4 c rest)) (_fAlphaRed p c (alpha_red p rest))) :=
  ndInst0Eq G h_alpha_red_cons [p, c, rest] hCtx
    (checkKArgs_cons hP (checkKArgs_cons hC (checkKArgs_cons hR rfl)))
    (by simp only [s_alpha_red_cons, mkSpec, kfmInstArgs, kfmSubst, alpha_red_subst,
          ktmCons_subst, _fAlphaRed_subst]; rfl)

private theorem nd_eval_2csp4_nil {G : Ctx} {u : KTm}
    (hCtx : wfCtx G = true) (hU : inferKType G u = some tyAssign4) :
    NDPrv Footprint.muIPV G [] (.eq tyW2 (eval_2csp4 u (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  ndInst0Eq G h_eval_2csp4_nil [u] hCtx (checkKArgs_cons hU rfl)
    (by simp only [s_eval_2csp4_nil, mkSpec, kfmInstArgs, kfmSubst, eval_2csp4_subst, ktmNil_subst]; rfl)

private theorem nd_eval_2csp4_cons {G : Ctx} {u c rest : KTm}
    (hCtx : wfCtx G = true) (hU : inferKType G u = some tyAssign4)
    (hC : inferKType G c = some tyCon2_4) (hR : inferKType G rest = some tyCSP2_4) :
    NDPrv Footprint.muIPV G []
      (.eq tyW2 (eval_2csp4 u (ktmCons tyCon2_4 c rest)) (_fEval2CSP4 u c (eval_2csp4 u rest))) :=
  ndInst0Eq G h_eval_2csp4_cons [u, c, rest] hCtx
    (checkKArgs_cons hU (checkKArgs_cons hC (checkKArgs_cons hR rfl)))
    (by simp only [s_eval_2csp4_cons, mkSpec, kfmInstArgs, kfmSubst, eval_2csp4_subst,
          ktmCons_subst, _fEval2CSP4_subst]; rfl)

private theorem nd_eval_2csp4_dec_nil {G : Ctx} {p : KTm}
    (hCtx : wfCtx G = true) (hP : inferKType G p = some tyProofWH) :
    NDPrv Footprint.muIPV G [] (.eq tyW2 (eval_2csp4_dec p (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  ndInst0Eq G h_eval_2csp4_dec_nil [p] hCtx (checkKArgs_cons hP rfl)
    (by simp only [s_eval_2csp4_dec_nil, mkSpec, kfmInstArgs, kfmSubst, eval_2csp4_dec_subst, ktmNil_subst]; rfl)

private theorem nd_eval_2csp4_dec_cons {G : Ctx} {p c rest : KTm}
    (hCtx : wfCtx G = true) (hP : inferKType G p = some tyProofWH)
    (hC : inferKType G c = some tyCon2_4) (hR : inferKType G rest = some tyCSP2_4) :
    NDPrv Footprint.muIPV G []
      (.eq tyW2 (eval_2csp4_dec p (ktmCons tyCon2_4 c rest)) (_fEval2CSP4Dec p c (eval_2csp4_dec p rest))) :=
  ndInst0Eq G h_eval_2csp4_dec_cons [p, c, rest] hCtx
    (checkKArgs_cons hP (checkKArgs_cons hC (checkKArgs_cons hR rfl)))
    (by simp only [s_eval_2csp4_dec_cons, mkSpec, kfmInstArgs, kfmSubst, eval_2csp4_dec_subst,
          ktmCons_subst, _fEval2CSP4Dec_subst]; rfl)

private theorem nd_wh_consistent_cons {G : Ctx} {u p c rest : KTm}
    (hCtx : wfCtx G = true) (hU : inferKType G u = some tyAssign4)
    (hP : inferKType G p = some tyProofWH) (hC : inferKType G c = some tyCon2_4)
    (hR : inferKType G rest = some tyCSP2_4) :
    NDPrv Footprint.muIPV G []
      (.eq tyTwo (wh_consistent u p (ktmCons tyCon2_4 c rest))
        (_fWHConsistent u p c (wh_consistent u p rest))) :=
  ndInst0Eq G h_wh_consistent_cons [u, p, c, rest] hCtx
    (checkKArgs_cons hU (checkKArgs_cons hP (checkKArgs_cons hC (checkKArgs_cons hR rfl))))
    (by simp only [s_wh_consistent_cons, mkSpec, kfmInstArgs, kfmSubst, wh_consistent_subst,
          ktmCons_subst, _fWHConsistent_subst]; rfl)

private def _countMotive : KFm :=
  .eq tyN1 (w2_len (alpha_red (.var 2) (.var 0))) (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 1) (.var 0))))

private def s_alpha_red_count : EnvEntry :=
  let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
  mkSpec [tyAssign4, tyProofWH, tyCSP2_4]
    (.eq tyN1 (w2_len (alpha_red p phi)) (.mul (ktmNat 6) (w2_len (eval_2csp4 u phi))))
private theorem h_alpha_red_count : SpecValid s_alpha_red_count := by
  let G : Ctx := [tyAssign4, tyProofWH, tyCSP2_4]
  let Gc : Ctx := [tyCSP2_4, tyCon2_4, tyAssign4, tyProofWH, tyCSP2_4]
  let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
  let nilC := ktmNil tyCon2_4
  have hU : inferKType G u = some tyAssign4 := rfl
  have hP : inferKType G p = some tyProofWH := rfl
  have hPhi : inferKType G phi = some tyCSP2_4 := rfl
  have hGoalWf : checkKFm G s_alpha_red_count.goal = true :=
    checkKFm_eq (inferKType_w2_len (inferKType_alpha_red hP hPhi))
      (inferKType_mul rfl (inferKType_w2_len (inferKType_eval_2csp4 hU hPhi)))
  have hM0 : inferKType (tyCSP2_4 :: G) (.var 0) = some tyCSP2_4 := rfl
  have hM1 : inferKType (tyCSP2_4 :: G) (.var 1) = some tyAssign4 := rfl
  have hM2 : inferKType (tyCSP2_4 :: G) (.var 2) = some tyProofWH := rfl
  have hMotWf : checkKFm (tyCSP2_4 :: G) _countMotive = true :=
    checkKFm_eq (inferKType_w2_len (inferKType_alpha_red hM2 hM0))
      (inferKType_mul rfl (inferKType_w2_len (inferKType_eval_2csp4 hM1 hM0)))
  let goalNil := KFm.eq tyN1 (w2_len (alpha_red p nilC)) (.mul (ktmNat 6) (w2_len (eval_2csp4 u nilC)))
  have hBaseInst : NDPrv Footprint.muIPV G []
      (.imp (.eq tyW2 (alpha_red p nilC) (ktmNil tyTwo))
        (.imp (.eq tyW2 (eval_2csp4 u nilC) (ktmNil tyTwo)) goalNil)) :=
    ndInst0Eq G h_count_base_abs [alpha_red p nilC, eval_2csp4 u nilC] rfl
      (checkKArgs_cons (inferKType_alpha_red hP rfl) (checkKArgs_cons (inferKType_eval_2csp4 hU rfl) rfl))
      (by simp only [s_count_base_abs, mkSpec, kfmInstArgs, kfmSubst, ktmNil_subst,
            w2_len_subst, ktmNat6_subst, ktmSubst]; rfl)
  have hNil : NDPrv Footprint.muIPV G [] goalNil :=
    ndImpE (ndImpE hBaseInst (nd_alpha_red_nil rfl hP)) (nd_eval_2csp4_nil rfl hU)
  let rest := KTm.var 0; let c := KTm.var 1; let uC := KTm.var 2; let pC := KTm.var 3
  let consCR := ktmCons tyCon2_4 c rest
  let bitU := _evalCon2_4Vals (_sym4Nth uC (.fst (.fst c))) (_sym4Nth uC (.snd (.fst c))) (.snd c)
  have hR0 : inferKType Gc rest = some tyCSP2_4 := rfl
  have hC1 : inferKType Gc c = some tyCon2_4 := rfl
  have hUC : inferKType Gc uC = some tyAssign4 := rfl
  have hPC : inferKType Gc pC = some tyProofWH := rfl
  have hConsCR : inferKType Gc consCR = some tyCSP2_4 := inferKType_cons_con hC1 hR0
  have hBitUTy : inferKType Gc bitU = some tyTwo :=
    inferKType_evalCon2_4Vals
      (inferKType_sym4Nth hUC (inferKType_fst (inferKType_fst hC1)))
      (inferKType_sym4Nth hUC (inferKType_snd (inferKType_fst hC1)))
      (inferKType_snd hC1)
  let goalCons := KFm.imp
    (.eq tyN1 (w2_len (alpha_red pC rest)) (.mul (ktmNat 6) (w2_len (eval_2csp4 uC rest))))
    (.eq tyN1 (w2_len (alpha_red pC consCR)) (.mul (ktmNat 6) (w2_len (eval_2csp4 uC consCR))))
  have hStepInst : NDPrv Footprint.muIPV Gc []
      (.imp (.eq tyW2 (alpha_red pC consCR) (_fAlphaRed pC c (alpha_red pC rest)))
        (.imp (.eq tyW2 (eval_2csp4 uC consCR) (_fEval2CSP4 uC c (eval_2csp4 uC rest))) goalCons)) :=
    ndInst0Eq Gc h_count_step_abs
      [alpha_red pC consCR, alpha_red pC rest, eval_2csp4 uC consCR, eval_2csp4 uC rest,
       bitU, _chkBLR0I pC c, _chkBLR1I pC c, _chkBLR0J pC c, _chkBLR1J pC c, _chkXorE1 pC c, _chkXorE12 pC c]
      rfl
      (checkKArgs_cons (inferKType_alpha_red hPC hConsCR)
        (checkKArgs_cons (inferKType_alpha_red hPC hR0)
          (checkKArgs_cons (inferKType_eval_2csp4 hUC hConsCR)
            (checkKArgs_cons (inferKType_eval_2csp4 hUC hR0)
              (checkKArgs_cons hBitUTy
                (checkKArgs_cons (inferKType_chkBLR0I hPC hC1)
                  (checkKArgs_cons (inferKType_chkBLR1I hPC hC1)
                    (checkKArgs_cons (inferKType_chkBLR0J hPC hC1)
                      (checkKArgs_cons (inferKType_chkBLR1J hPC hC1)
                        (checkKArgs_cons (inferKType_chkXorE1 hPC hC1)
                          (checkKArgs_cons (inferKType_chkXorE12 hPC hC1) rfl)))))))))))
      (by simp only [s_count_step_abs, mkSpec, kfmInstArgs, kfmSubst, _cons6Bits_subst,
            ktmCons_subst, w2_len_subst, ktmNat6_subst, ktmSubst]; rfl)
  have hCons : NDPrv Footprint.muIPV Gc [] goalCons :=
    ndImpE (ndImpE hStepInst (nd_alpha_red_cons rfl hPC hC1 hR0)) (nd_eval_2csp4_cons rfl hUC hC1 hR0)
  exact ⟨rfl, hGoalWf,
    ndCSPIndEq phi _countMotive s_alpha_red_count.goal goalNil goalCons
      rfl hPhi hMotWf rfl
      (by simp only [s_alpha_red_count, mkSpec, _countMotive, kfmSubst0, kfmSubst,
            w2_len_subst, alpha_red_subst, eval_2csp4_subst, ktmNat6_subst, ktmSubst]; rfl)
      (by simp only [_countMotive, kfmSubst0, kfmSubst, w2_len_subst, alpha_red_subst,
            eval_2csp4_subst, ktmNat6_subst, ktmSubst]; rfl)
      (by rw [kfmRen_as_subst]; simp only [_countMotive, kfmSubst, w2_len_subst, alpha_red_subst,
            eval_2csp4_subst, ktmNat6_subst, ktmSubst]; rfl)
      hNil hCons⟩

-- Completeness helpers & `alpha_red_complete`
private def s_wh4_eq_sound : EnvEntry :=
  mkSpec [tyWH4, tyWH4] (.imp (.eq tyTwo (_wh4Eq (.var 0) (.var 1)) ktmTT) (.eq tyWH4 (.var 0) (.var 1)))
private theorem h_wh4_eq_sound : SpecValid s_wh4_eq_sound :=
  let w1 := KTm.var 0; let w2 := KTm.var 1
  let e00 := _beq (.fst (.fst w1)) (.fst (.fst w2))
  let e01 := _beq (.snd (.fst w1)) (.snd (.fst w2))
  let e10 := _beq (.fst (.snd w1)) (.fst (.snd w2))
  let e11 := _beq (.snd (.snd w1)) (.snd (.snd w2))
  let pTop := KProof.impE (.lemma 0 [_band e00 e01, _band e10 e11]) (.hyp 0)
  let pL := KProof.impE (.lemma 0 [e00, e01]) (.andE1 pTop)
  let pR := KProof.impE (.lemma 0 [e10, e11]) (.andE2 pTop)
  let pe00 := KProof.impE (.lemma 1 [.fst (.fst w1), .fst (.fst w2)]) (.andE1 pL)
  let pe01 := KProof.impE (.lemma 1 [.snd (.fst w1), .snd (.fst w2)]) (.andE2 pL)
  let pe10 := KProof.impE (.lemma 1 [.fst (.snd w1), .fst (.snd w2)]) (.andE1 pR)
  let pe11 := KProof.impE (.lemma 1 [.snd (.snd w1), .snd (.snd w2)]) (.andE2 pR)
  let pFst := mkCongClosed2 tySym4 .pair (.fst (.fst w1)) (.fst (.fst w2)) (.snd (.fst w1)) (.snd (.fst w2)) pe00 pe01
  let pSnd := mkCongClosed2 tySym4 .pair (.fst (.snd w1)) (.fst (.snd w2)) (.snd (.snd w1)) (.snd (.snd w2)) pe10 pe11
  let pTup := mkCongClosed2 tyWH4 .pair
    (.pair (.fst (.fst w1)) (.snd (.fst w1))) (.pair (.fst (.fst w2)) (.snd (.fst w2)))
    (.pair (.fst (.snd w1)) (.snd (.snd w1))) (.pair (.fst (.snd w2)) (.snd (.snd w2))) pFst pSnd
  let pEq := mkEqChain tyWH4 w1 [.lemma 2 [w1], pTup, mkEqSym tyWH4 w2 (.lemma 2 [w2])]
  proveSpec (h_band_tt &> h_beq_sound &> h_wh4_eta &> ev0) s_wh4_eq_sound
    (.impI (.eq tyTwo (_wh4Eq w1 w2) ktmTT) pEq)

private def s_case_succ_eq_zero : EnvEntry :=
  let bit := KTm.var 0; let n := KTm.var 1
  mkSpec [tyTwo, tyN1]
    (.imp (.eq tyN1 (.case bit (ktmSucc (ktmShift n)) (ktmShift n)) ktmZeroN1)
          (.and (.eq tyTwo bit ktmTT) (.eq tyN1 n ktmZeroN1)))
private theorem h_case_succ_eq_zero : SpecValid s_case_succ_eq_zero :=
  let bit := KTm.var 0; let n := KTm.var 1
  let caseTm (x : KTm) := KTm.case x (ktmSucc (ktmShift n)) (ktmShift n)
  let motive := abstractVar 0 s_case_succ_eq_zero.goal
  let pBetaFF := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
  let pSucc0 := mkEqTrans tyN1 (ktmSucc n) (mkEqSym tyN1 (caseTm ktmFF) pBetaFF) (.hyp 0)
  let pBot := KProof.impE (.lemma 0 [n]) pSucc0
  let pFF := KProof.impI (.eq tyN1 (caseTm ktmFF) ktmZeroN1)
    (.botE (.and (.eq tyTwo ktmFF ktmTT) (.eq tyN1 n ktmZeroN1)) pBot)
  let pBetaTT := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
  let pN0 := mkEqTrans tyN1 n (mkEqSym tyN1 (caseTm ktmTT) pBetaTT) (.hyp 0)
  let pTT := KProof.impI (.eq tyN1 (caseTm ktmTT) ktmZeroN1) (.andI (.eqI ktmTT) pN0)
  proveSpec (h_succ_ne_zero &> ev0) s_case_succ_eq_zero (mkFastTwoCases bit motive pFF pTT)

private def s_count_ff_cons_tt : EnvEntry :=
  let bit := KTm.var 0; let w := KTm.var 1
  mkSpec [tyTwo, tyW2] (.imp (.eq tyTwo bit ktmTT) (.eq tyN1 (count_ff (ktmCons tyTwo bit w)) (count_ff w)))
private theorem h_count_ff_cons_tt : SpecValid s_count_ff_cons_tt :=
  let bit := KTm.var 0; let w := KTm.var 1; let cw := count_ff w
  let p1 := KProof.lemma 0 [bit, w]
  let p2 := mkCong tyN1 (.case (.var 0) (ktmSucc (ktmShift (ktmShift cw))) (ktmShift (ktmShift cw))) bit (.hyp 0)
  let p3 := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift cw)) (ktmShift cw))
  proveSpec (h_count_ff_cons &> ev0) s_count_ff_cons_tt
    (.impI (.eq tyTwo bit ktmTT) (mkEqChain tyN1 (count_ff (ktmCons tyTwo bit w)) [p1, p2, p3]))

private def s_count_ff_cons6_tt : EnvEntry :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2]
    (.imp (.eq tyTwo b1 ktmTT)
      (.imp (.eq tyTwo b2 ktmTT)
        (.imp (.eq tyTwo b3 ktmTT)
          (.imp (.eq tyTwo b4 ktmTT)
            (.imp (.eq tyTwo b5 ktmTT)
              (.imp (.eq tyTwo b6 ktmTT)
                (.imp (.eq tyN1 (count_ff w) ktmZeroN1)
                      (.eq tyN1 (count_ff (_cons6Bits b1 b2 b3 b4 b5 b6 w)) ktmZeroN1))))))))
private theorem h_count_ff_cons6_tt : SpecValid s_count_ff_cons6_tt :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
  let w6 := ktmCons tyTwo b6 w; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3; let w1 := ktmCons tyTwo b1 w2
  let pDone := mkEqChain tyN1 (count_ff w1)
    [ .impE (.lemma 0 [b1, w2]) (.hyp 6)
    , .impE (.lemma 0 [b2, w3]) (.hyp 5)
    , .impE (.lemma 0 [b3, w4]) (.hyp 4)
    , .impE (.lemma 0 [b4, w5]) (.hyp 3)
    , .impE (.lemma 0 [b5, w6]) (.hyp 2)
    , .impE (.lemma 0 [b6, w]) (.hyp 1)
    , .hyp 0 ]
  proveSpec (h_count_ff_cons_tt &> ev0) s_count_ff_cons6_tt
    (.impI (.eq tyTwo b1 ktmTT)
      (.impI (.eq tyTwo b2 ktmTT)
        (.impI (.eq tyTwo b3 ktmTT)
          (.impI (.eq tyTwo b4 ktmTT)
            (.impI (.eq tyTwo b5 ktmTT)
              (.impI (.eq tyTwo b6 ktmTT)
                (.impI (.eq tyN1 (count_ff w) ktmZeroN1) pDone)))))))

private def s_enc_blr0 : EnvEntry :=
  mkSpec [tySym4] (.eq tyTwo (_gBLR0 (_whEncode (.var 0))) ktmTT)
private theorem h_enc_blr0 : SpecValid s_enc_blr0 :=
  let a := KTm.var 0
  let pL := KTm.pair ktmFF (.snd a)
  let pR := KTm.pair (.fst a) (_bxor (.fst a) (.snd a))
  let p00 := mkEqTrans tyTwo (.fst (.fst (_whEncode a)))
    (mkCongClosed1 tyTwo .fst (.fst (_whEncode a)) (.ax (.d2Fst pL pR)))
    (.ax (.d2Fst ktmFF (.snd a)))
  let pBeq := mkCong tyTwo (_beq (.var 0) ktmFF) (.fst (.fst (_whEncode a))) p00
  proveSpec (h_beq_refl &> ev0) s_enc_blr0 (mkEqTrans tyTwo (_gBLR0 (_whEncode a)) pBeq (.lemma 0 [ktmFF]))

private def s_enc_blr1 : EnvEntry :=
  mkSpec [tySym4] (.eq tyTwo (_gBLR1 (_whEncode (.var 0))) ktmTT)
private theorem h_enc_blr1 : SpecValid s_enc_blr1 :=
  let a := KTm.var 0
  let xa := _bxor (.fst a) (.snd a)
  let pL := KTm.pair ktmFF (.snd a); let pR := KTm.pair (.fst a) xa
  let we := _whEncode a
  let p10 := mkEqTrans tyTwo (.fst (.snd we))
    (mkCongClosed1 tyTwo .fst (.snd we) (.ax (.d2Snd pL pR))) (.ax (.d2Fst (.fst a) xa))
  let p01 := mkEqTrans tyTwo (.snd (.fst we))
    (mkCongClosed1 tyTwo .snd (.fst we) (.ax (.d2Fst pL pR))) (.ax (.d2Snd ktmFF (.snd a)))
  let p11 := mkEqTrans tyTwo (.snd (.snd we))
    (mkCongClosed1 tyTwo .snd (.snd we) (.ax (.d2Snd pL pR))) (.ax (.d2Snd (.fst a) xa))
  let pXor := mkCongClosed2 tyTwo _bxor (.fst (.snd we)) (.fst a) (.snd (.fst we)) (.snd a) p10 p01
  let pBeq := mkCongClosed2 tyTwo _beq (_bxor (.fst (.snd we)) (.snd (.fst we))) xa (.snd (.snd we)) xa pXor p11
  proveSpec (h_beq_refl &> ev0) s_enc_blr1 (mkEqTrans tyTwo (_gBLR1 we) pBeq (.lemma 0 [xa]))

private def s_enc_xore : EnvEntry :=
  let ai := KTm.var 0; let aj := KTm.var 1; let d := KTm.var 2
  let wi := _whEncode ai; let wj := _whEncode aj
  mkSpec [tySym4, tySym4, tySym4]
    (.imp (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
          (.and (.eq tyTwo (_gXorE1 wi wj d) ktmTT) (.eq tyTwo (_gXorE12 wi wj d) ktmTT)))
private theorem h_enc_xore : SpecValid s_enc_xore :=
  let ai := KTm.var 0; let aj := KTm.var 1; let d := KTm.var 2
  let wi := _whEncode ai; let wj := _whEncode aj
  let xai := _bxor (.fst ai) (.snd ai); let xaj := _bxor (.fst aj) (.snd aj)
  let pLi := KTm.pair ktmFF (.snd ai); let pRi := KTm.pair (.fst ai) xai
  let pLj := KTm.pair ktmFF (.snd aj); let pRj := KTm.pair (.fst aj) xaj
  let e1 := _beq (_bxor (.fst ai) (.fst aj)) (.fst d)
  let e2 := _beq (_bxor (.snd ai) (.snd aj)) (.snd d)
  let pBand := KProof.impE (.lemma 0 [e1, e2]) (.hyp 0)
  let hE1 := KProof.andE1 pBand; let hE2 := KProof.andE2 pBand
  let pI10 := mkEqTrans tyTwo (.fst (.snd wi))
    (mkCongClosed1 tyTwo .fst (.snd wi) (.ax (.d2Snd pLi pRi))) (.ax (.d2Fst (.fst ai) xai))
  let pJ10 := mkEqTrans tyTwo (.fst (.snd wj))
    (mkCongClosed1 tyTwo .fst (.snd wj) (.ax (.d2Snd pLj pRj))) (.ax (.d2Fst (.fst aj) xaj))
  let pXor1 := mkCongClosed2 tyTwo _bxor (.fst (.snd wi)) (.fst ai) (.fst (.snd wj)) (.fst aj) pI10 pJ10
  let pBeq1 := mkCong tyTwo (_beq (.var 0) (ktmShift (.fst d))) (_bxor (.fst (.snd wi)) (.fst (.snd wj))) pXor1
  let pRes1 := mkEqTrans tyTwo (_gXorE1 wi wj d) pBeq1 hE1
  let pI11 := mkEqTrans tyTwo (.snd (.snd wi))
    (mkCongClosed1 tyTwo .snd (.snd wi) (.ax (.d2Snd pLi pRi))) (.ax (.d2Snd (.fst ai) xai))
  let pJ11 := mkEqTrans tyTwo (.snd (.snd wj))
    (mkCongClosed1 tyTwo .snd (.snd wj) (.ax (.d2Snd pLj pRj))) (.ax (.d2Snd (.fst aj) xaj))
  let pD1 := KProof.impE (.lemma 1 [_bxor (.fst ai) (.fst aj), .fst d]) hE1
  let pD2 := KProof.impE (.lemma 1 [_bxor (.snd ai) (.snd aj), .snd d]) hE2
  let pLhsEqRhs := mkEqChain tyTwo (_bxor (.snd (.snd wi)) (.snd (.snd wj)))
    [ mkCongClosed2 tyTwo _bxor (.snd (.snd wi)) xai (.snd (.snd wj)) xaj pI11 pJ11
    , .lemma 2 [.fst ai, .snd ai, .fst aj, .snd aj]
    , mkCongClosed2 tyTwo _bxor (_bxor (.fst ai) (.fst aj)) (.fst d) (_bxor (.snd ai) (.snd aj)) (.snd d) pD1 pD2 ]
  let xd := _bxor (.fst d) (.snd d)
  let pBeq2 := mkCong tyTwo (_beq (.var 0) (ktmShift xd)) (_bxor (.snd (.snd wi)) (.snd (.snd wj))) pLhsEqRhs
  let pRes2 := mkEqTrans tyTwo (_gXorE12 wi wj d) pBeq2 (.lemma 3 [xd])
  proveSpec (h_band_tt &> h_beq_sound &> h_xor4_swap &> h_beq_refl &> ev0) s_enc_xore
    (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT) (.andI pRes1 pRes2))

private def s_gadget_complete_step : EnvEntry :=
  let ai := KTm.var 0; let aj := KTm.var 1; let wi := KTm.var 2
  let wj := KTm.var 3; let d := KTm.var 4; let w := KTm.var 5
  mkSpec [tySym4, tySym4, tyWH4, tyWH4, tySym4, tyW2]
    (.imp (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
      (.imp (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
        (.imp (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
          (.imp (.eq tyN1 (count_ff w) ktmZeroN1)
                (.eq tyN1 (count_ff (_cons6Gadget wi wj d w)) ktmZeroN1)))))
private theorem h_gadget_complete_step : SpecValid s_gadget_complete_step :=
  let ai := KTm.var 0; let aj := KTm.var 1; let wi := KTm.var 2
  let wj := KTm.var 3; let d := KTm.var 4; let w := KTm.var 5
  let pWiEq := mkEqSym tyWH4 wi (.impE (.lemma 3 [wi, _whEncode ai]) (.hyp 2))
  let pWjEq := mkEqSym tyWH4 wj (.impE (.lemma 3 [wj, _whEncode aj]) (.hyp 1))
  let pXors := KProof.impE (.lemma 2 [ai, aj, d]) (.hyp 3)
  let c1 := KProof.eqE (.eq tyTwo (_gBLR0 (.var 0)) ktmTT) pWiEq (.lemma 0 [ai])
  let c2 := KProof.eqE (.eq tyTwo (_gBLR1 (.var 0)) ktmTT) pWiEq (.lemma 1 [ai])
  let c3 := KProof.eqE (.eq tyTwo (_gBLR0 (.var 0)) ktmTT) pWjEq (.lemma 0 [aj])
  let c4 := KProof.eqE (.eq tyTwo (_gBLR1 (.var 0)) ktmTT) pWjEq (.lemma 1 [aj])
  let c5a := KProof.eqE (.eq tyTwo (_gXorE1 (.var 0) (ktmShift (_whEncode aj)) (ktmShift d)) ktmTT) pWiEq (.andE1 pXors)
  let c5 := KProof.eqE (.eq tyTwo (_gXorE1 (ktmShift wi) (.var 0) (ktmShift d)) ktmTT) pWjEq c5a
  let c6a := KProof.eqE (.eq tyTwo (_gXorE12 (.var 0) (ktmShift (_whEncode aj)) (ktmShift d)) ktmTT) pWiEq (.andE2 pXors)
  let c6 := KProof.eqE (.eq tyTwo (_gXorE12 (ktmShift wi) (.var 0) (ktmShift d)) ktmTT) pWjEq c6a
  let pDone := KProof.impE (.impE (.impE (.impE (.impE (.impE (.impE
    (.lemma 4 [_gBLR0 wi, _gBLR1 wi, _gBLR0 wj, _gBLR1 wj, _gXorE1 wi wj d, _gXorE12 wi wj d, w])
    c1) c2) c3) c4) c5) c6) (.hyp 0)
  proveSpec (h_enc_blr0 &> h_enc_blr1 &> h_enc_xore &> h_wh4_eq_sound &> h_count_ff_cons6_tt &> ev0)
    s_gadget_complete_step
    (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
      (.impI (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
        (.impI (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
          (.impI (.eq tyN1 (count_ff w) ktmZeroN1) pDone))))

private def s_gadget_complete_arcons : EnvEntry :=
  let ai := KTm.var 0; let aj := KTm.var 1; let wi := KTm.var 2
  let wj := KTm.var 3; let d := KTm.var 4; let arCons := KTm.var 5; let arR := KTm.var 6
  mkSpec [tySym4, tySym4, tyWH4, tyWH4, tySym4, tyW2, tyW2]
    (.imp (.eq tyW2 arCons (_cons6Gadget wi wj d arR))
      (.imp (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
        (.imp (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
          (.imp (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
            (.imp (.eq tyN1 (count_ff arR) ktmZeroN1)
                  (.eq tyN1 (count_ff arCons) ktmZeroN1))))))
private theorem h_gadget_complete_arcons : SpecValid s_gadget_complete_arcons :=
  let ai := KTm.var 0; let aj := KTm.var 1; let wi := KTm.var 2
  let wj := KTm.var 3; let d := KTm.var 4; let arCons := KTm.var 5; let arR := KTm.var 6
  let pGad := KProof.impE (.impE (.impE (.impE
    (.lemma 0 [ai, aj, wi, wj, d, arR]) (.hyp 3)) (.hyp 2)) (.hyp 1)) (.hyp 0)
  let body := mkEqTrans tyN1 (count_ff arCons) (mkCongClosed1 tyN1 count_ff arCons (.hyp 4)) pGad
  proveSpec (h_gadget_complete_step &> ev0) s_gadget_complete_arcons
    (.impI (.eq tyW2 arCons (_cons6Gadget wi wj d arR))
      (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
        (.impI (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
          (.impI (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
            (.impI (.eq tyN1 (count_ff arR) ktmZeroN1) body)))))

private def s_complete_base_abs : EnvEntry :=
  let evNil := KTm.var 0; let arNil := KTm.var 1; let whNil := KTm.var 2
  mkSpec [tyW2, tyW2, tyTwo]
    (.imp (.eq tyW2 arNil (ktmNil tyTwo))
      (.imp (.eq tyN1 (count_ff evNil) ktmZeroN1)
        (.imp (.eq tyTwo whNil ktmTT)
              (.eq tyN1 (count_ff arNil) ktmZeroN1))))
private theorem h_complete_base_abs : SpecValid s_complete_base_abs :=
  let evNil := KTm.var 0; let arNil := KTm.var 1; let whNil := KTm.var 2
  proveSpec (h_count_ff_nil &> ev0) s_complete_base_abs
    (.impI (.eq tyW2 arNil (ktmNil tyTwo))
      (.impI (.eq tyN1 (count_ff evNil) ktmZeroN1)
        (.impI (.eq tyTwo whNil ktmTT)
          (mkEqTrans tyN1 (count_ff arNil)
            (mkCongClosed1 tyN1 count_ff arNil (.hyp 2)) (.lemma 0 [])))))

private def s_complete_step_abs : EnvEntry :=
  let bitU := KTm.var 0; let eqI := KTm.var 1; let eqJ := KTm.var 2
  let evCons := KTm.var 3; let evR := KTm.var 4; let arCons := KTm.var 5; let arR := KTm.var 6
  let whCons := KTm.var 7; let whR := KTm.var 8
  mkSpec [tyTwo, tyTwo, tyTwo, tyW2, tyW2, tyW2, tyW2, tyTwo, tyTwo]
    (.imp (.eq tyW2 evCons (ktmCons tyTwo bitU evR))
      (.imp (.eq tyTwo whCons (_band (_band eqI eqJ) whR))
        (.imp (.imp (.eq tyTwo bitU ktmTT)
                (.imp (.eq tyTwo eqI ktmTT)
                  (.imp (.eq tyTwo eqJ ktmTT)
                    (.imp (.eq tyN1 (count_ff arR) ktmZeroN1)
                          (.eq tyN1 (count_ff arCons) ktmZeroN1)))))
          (.imp (.imp (.eq tyN1 (count_ff evR) ktmZeroN1)
                      (.imp (.eq tyTwo whR ktmTT) (.eq tyN1 (count_ff arR) ktmZeroN1)))
            (.imp (.eq tyN1 (count_ff evCons) ktmZeroN1)
              (.imp (.eq tyTwo whCons ktmTT)
                    (.eq tyN1 (count_ff arCons) ktmZeroN1)))))))
private theorem h_complete_step_abs : SpecValid s_complete_step_abs :=
  let bitU := KTm.var 0; let eqI := KTm.var 1; let eqJ := KTm.var 2
  let evCons := KTm.var 3; let evR := KTm.var 4; let arCons := KTm.var 5; let arR := KTm.var 6
  let whCons := KTm.var 7; let whR := KTm.var 8
  let gadHyp := KFm.imp (.eq tyTwo bitU ktmTT)
    (.imp (.eq tyTwo eqI ktmTT)
      (.imp (.eq tyTwo eqJ ktmTT)
        (.imp (.eq tyN1 (count_ff arR) ktmZeroN1)
              (.eq tyN1 (count_ff arCons) ktmZeroN1))))
  let pEvEq := mkEqChain tyN1 (.case bitU (ktmSucc (ktmShift (count_ff evR))) (ktmShift (count_ff evR)))
    [ mkEqSym tyN1 (count_ff (ktmCons tyTwo bitU evR)) (.lemma 0 [bitU, evR])
    , mkEqSym tyN1 (count_ff evCons) (mkCongClosed1 tyN1 count_ff evCons (.hyp 5))
    , .hyp 1 ]
  let pSplitEv := KProof.impE (.lemma 1 [bitU, count_ff evR]) pEvEq
  let pWhEq := mkEqTrans tyTwo (_band (_band eqI eqJ) whR) (mkEqSym tyTwo whCons (.hyp 4)) (.hyp 0)
  let pWhTop := KProof.impE (.lemma 2 [_band eqI eqJ, whR]) pWhEq
  let pWhPair := KProof.impE (.lemma 2 [eqI, eqJ]) (.andE1 pWhTop)
  let pIHRes := KProof.impE (.impE (.hyp 2) (.andE2 pSplitEv)) (.andE2 pWhTop)
  let body := KProof.impE (.impE (.impE (.impE (.hyp 3) (.andE1 pSplitEv)) (.andE1 pWhPair)) (.andE2 pWhPair)) pIHRes
  let prf := KProof.impI (.eq tyW2 evCons (ktmCons tyTwo bitU evR))
    (.impI (.eq tyTwo whCons (_band (_band eqI eqJ) whR))
      (.impI gadHyp
        (.impI (.imp (.eq tyN1 (count_ff evR) ktmZeroN1) (.imp (.eq tyTwo whR ktmTT) (.eq tyN1 (count_ff arR) ktmZeroN1)))
          (.impI (.eq tyN1 (count_ff evCons) ktmZeroN1)
            (.impI (.eq tyTwo whCons ktmTT) body)))))
  proveSpec (h_count_ff_cons &> h_case_succ_eq_zero &> h_band_tt &> ev0)
    s_complete_step_abs prf

private def _completeMotive : KFm :=
  .imp (.eq tyN1 (count_ff (eval_2csp4 (.var 1) (.var 0))) ktmZeroN1)
    (.imp (.eq tyTwo (wh_consistent (.var 1) (.var 2) (.var 0)) ktmTT)
          (.eq tyN1 (count_ff (alpha_red (.var 2) (.var 0))) ktmZeroN1))

private def s_alpha_red_complete : EnvEntry :=
  let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
  mkSpec [tyAssign4, tyProofWH, tyCSP2_4]
    (.imp (.eq tyN1 (count_ff (eval_2csp4 u phi)) ktmZeroN1)
      (.imp (.eq tyTwo (wh_consistent u p phi) ktmTT)
            (.eq tyN1 (count_ff (alpha_red p phi)) ktmZeroN1)))
private theorem h_alpha_red_complete : SpecValid s_alpha_red_complete := by
  let G : Ctx := [tyAssign4, tyProofWH, tyCSP2_4]
  let Gc : Ctx := [tyCSP2_4, tyCon2_4, tyAssign4, tyProofWH, tyCSP2_4]
  let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
  let nilC := ktmNil tyCon2_4
  have hU : inferKType G u = some tyAssign4 := rfl
  have hP : inferKType G p = some tyProofWH := rfl
  have hPhi : inferKType G phi = some tyCSP2_4 := rfl
  have hGoalWf : checkKFm G s_alpha_red_complete.goal = true :=
    checkKFm_imp (checkKFm_eq (inferKType_count_ff (inferKType_eval_2csp4 hU hPhi)) rfl)
      (checkKFm_imp (checkKFm_eq (inferKType_wh_consistent hU hP hPhi) rfl)
        (checkKFm_eq (inferKType_count_ff (inferKType_alpha_red hP hPhi)) rfl))
  have hM0 : inferKType (tyCSP2_4 :: G) (.var 0) = some tyCSP2_4 := rfl
  have hM1 : inferKType (tyCSP2_4 :: G) (.var 1) = some tyAssign4 := rfl
  have hM2 : inferKType (tyCSP2_4 :: G) (.var 2) = some tyProofWH := rfl
  have hMotWf : checkKFm (tyCSP2_4 :: G) _completeMotive = true :=
    checkKFm_imp (checkKFm_eq (inferKType_count_ff (inferKType_eval_2csp4 hM1 hM0)) rfl)
      (checkKFm_imp (checkKFm_eq (inferKType_wh_consistent hM1 hM2 hM0) rfl)
        (checkKFm_eq (inferKType_count_ff (inferKType_alpha_red hM2 hM0)) rfl))
  let goalNil := KFm.imp (.eq tyN1 (count_ff (eval_2csp4 u nilC)) ktmZeroN1)
    (.imp (.eq tyTwo (wh_consistent u p nilC) ktmTT)
          (.eq tyN1 (count_ff (alpha_red p nilC)) ktmZeroN1))
  have hBaseInst : NDPrv Footprint.muIPV G []
      (.imp (.eq tyW2 (alpha_red p nilC) (ktmNil tyTwo)) goalNil) :=
    ndInst0Eq G h_complete_base_abs [eval_2csp4 u nilC, alpha_red p nilC, wh_consistent u p nilC] rfl
      (checkKArgs_cons (inferKType_eval_2csp4 hU rfl)
        (checkKArgs_cons (inferKType_alpha_red hP rfl)
          (checkKArgs_cons (inferKType_wh_consistent hU hP rfl) rfl)))
      (by simp only [s_complete_base_abs, mkSpec, kfmInstArgs, kfmSubst, ktmNil_subst,
            count_ff_subst, ktmZeroN1_subst, ktmTT_subst]; rfl)
  have hNil : NDPrv Footprint.muIPV G [] goalNil :=
    ndImpE hBaseInst (nd_alpha_red_nil rfl hP)
  let rest := KTm.var 0; let c := KTm.var 1; let uC := KTm.var 2; let pC := KTm.var 3
  let consCR := ktmCons tyCon2_4 c rest
  let ai := _sym4Nth uC (.fst (.fst c)); let aj := _sym4Nth uC (.snd (.fst c))
  let wi := _wh4Nth pC (.fst (.fst c)); let wj := _wh4Nth pC (.snd (.fst c)); let d := KTm.snd c
  let bitU := _evalCon2_4Vals ai aj d
  let eqI := _wh4Eq wi (_whEncode ai); let eqJ := _wh4Eq wj (_whEncode aj)
  have hR0 : inferKType Gc rest = some tyCSP2_4 := rfl
  have hC1 : inferKType Gc c = some tyCon2_4 := rfl
  have hUC : inferKType Gc uC = some tyAssign4 := rfl
  have hPC : inferKType Gc pC = some tyProofWH := rfl
  have hConsCR : inferKType Gc consCR = some tyCSP2_4 := inferKType_cons_con hC1 hR0
  have hIdx1 := inferKType_fst (inferKType_fst hC1)
  have hIdx2 := inferKType_snd (inferKType_fst hC1)
  have hAi : inferKType Gc ai = some tySym4 := inferKType_sym4Nth hUC hIdx1
  have hAj : inferKType Gc aj = some tySym4 := inferKType_sym4Nth hUC hIdx2
  have hWi : inferKType Gc wi = some tyWH4 := inferKType_wh4Nth hPC hIdx1
  have hWj : inferKType Gc wj = some tyWH4 := inferKType_wh4Nth hPC hIdx2
  have hD : inferKType Gc d = some tySym4 := inferKType_snd hC1
  have hBitU : inferKType Gc bitU = some tyTwo := inferKType_evalCon2_4Vals hAi hAj hD
  have hEqI : inferKType Gc eqI = some tyTwo := inferKType_wh4Eq hWi (inferKType_whEncode hAi)
  have hEqJ : inferKType Gc eqJ = some tyTwo := inferKType_wh4Eq hWj (inferKType_whEncode hAj)
  have hArCons : inferKType Gc (alpha_red pC consCR) = some tyW2 := inferKType_alpha_red hPC hConsCR
  have hArR : inferKType Gc (alpha_red pC rest) = some tyW2 := inferKType_alpha_red hPC hR0
  have hEvCons : inferKType Gc (eval_2csp4 uC consCR) = some tyW2 := inferKType_eval_2csp4 hUC hConsCR
  have hEvR : inferKType Gc (eval_2csp4 uC rest) = some tyW2 := inferKType_eval_2csp4 hUC hR0
  have hWhCons : inferKType Gc (wh_consistent uC pC consCR) = some tyTwo :=
    inferKType_wh_consistent hUC hPC hConsCR
  have hWhR : inferKType Gc (wh_consistent uC pC rest) = some tyTwo :=
    inferKType_wh_consistent hUC hPC hR0
  let gadHyp := KFm.imp (.eq tyTwo bitU ktmTT)
    (.imp (.eq tyTwo eqI ktmTT)
      (.imp (.eq tyTwo eqJ ktmTT)
        (.imp (.eq tyN1 (count_ff (alpha_red pC rest)) ktmZeroN1)
              (.eq tyN1 (count_ff (alpha_red pC consCR)) ktmZeroN1))))
  have hGadInst : NDPrv Footprint.muIPV Gc []
      (.imp (.eq tyW2 (alpha_red pC consCR) (_fAlphaRed pC c (alpha_red pC rest))) gadHyp) :=
    ndInst0Eq Gc h_gadget_complete_arcons
      [ai, aj, wi, wj, d, alpha_red pC consCR, alpha_red pC rest]
      rfl
      (checkKArgs_cons hAi (checkKArgs_cons hAj (checkKArgs_cons hWi
        (checkKArgs_cons hWj (checkKArgs_cons hD (checkKArgs_cons hArCons
          (checkKArgs_cons hArR rfl)))))))
      (by simp only [s_gadget_complete_arcons, mkSpec, kfmInstArgs, kfmSubst, _cons6Gadget_subst,
            _evalCon2_4Vals_subst, _wh4Eq_subst, _whEncode_subst, ktmTT_subst,
            count_ff_subst, ktmZeroN1_subst]; rfl)
  have hGad : NDPrv Footprint.muIPV Gc [] gadHyp :=
    ndImpE hGadInst (nd_alpha_red_cons rfl hPC hC1 hR0)
  let ihGoal := KFm.imp (.eq tyN1 (count_ff (eval_2csp4 uC rest)) ktmZeroN1)
    (.imp (.eq tyTwo (wh_consistent uC pC rest) ktmTT)
          (.eq tyN1 (count_ff (alpha_red pC rest)) ktmZeroN1))
  let stepGoal := KFm.imp (.eq tyN1 (count_ff (eval_2csp4 uC consCR)) ktmZeroN1)
    (.imp (.eq tyTwo (wh_consistent uC pC consCR) ktmTT)
          (.eq tyN1 (count_ff (alpha_red pC consCR)) ktmZeroN1))
  let goalCons := KFm.imp ihGoal stepGoal
  have hStepInst : NDPrv Footprint.muIPV Gc []
      (.imp (.eq tyW2 (eval_2csp4 uC consCR) (_fEval2CSP4 uC c (eval_2csp4 uC rest)))
        (.imp (.eq tyTwo (wh_consistent uC pC consCR) (_fWHConsistent uC pC c (wh_consistent uC pC rest)))
          (.imp gadHyp goalCons))) :=
    ndInst0Eq Gc h_complete_step_abs
      [bitU, eqI, eqJ, eval_2csp4 uC consCR, eval_2csp4 uC rest,
       alpha_red pC consCR, alpha_red pC rest, wh_consistent uC pC consCR, wh_consistent uC pC rest]
      rfl
      (checkKArgs_cons hBitU (checkKArgs_cons hEqI (checkKArgs_cons hEqJ
        (checkKArgs_cons hEvCons (checkKArgs_cons hEvR (checkKArgs_cons hArCons
          (checkKArgs_cons hArR (checkKArgs_cons hWhCons (checkKArgs_cons hWhR rfl)))))))))
      (by simp only [s_complete_step_abs, mkSpec, kfmInstArgs, kfmSubst, ktmCons_subst,
            _band_subst, count_ff_subst, ktmZeroN1_subst, ktmTT_subst]; rfl)
  have hCons : NDPrv Footprint.muIPV Gc [] goalCons :=
    ndImpE (ndImpE (ndImpE hStepInst (nd_eval_2csp4_cons rfl hUC hC1 hR0))
      (nd_wh_consistent_cons rfl hUC hPC hC1 hR0)) hGad
  exact ⟨rfl, hGoalWf,
    ndCSPIndEq phi _completeMotive s_alpha_red_complete.goal goalNil goalCons
      rfl hPhi hMotWf rfl
      (by simp only [s_alpha_red_complete, mkSpec, _completeMotive, kfmSubst0, kfmSubst,
            count_ff_subst, eval_2csp4_subst, wh_consistent_subst, alpha_red_subst,
            ktmZeroN1_subst, ktmTT_subst]; rfl)
      (by simp only [_completeMotive, kfmSubst0, kfmSubst, count_ff_subst, eval_2csp4_subst,
            wh_consistent_subst, alpha_red_subst, ktmZeroN1_subst, ktmTT_subst]; rfl)
      (by rw [kfmRen_as_subst]; simp only [_completeMotive, kfmSubst, count_ff_subst,
            eval_2csp4_subst, wh_consistent_subst, alpha_red_subst,
            ktmZeroN1_subst, ktmTT_subst]; rfl)
      hNil hCons⟩

-- Soundness helpers & `alpha_red_unsat_le`
private def s_case_succ_eq_ffbit_add : EnvEntry :=
  let bit := KTm.var 0; let n := KTm.var 1
  mkSpec [tyTwo, tyN1]
    (.eq tyN1 (.case bit (ktmSucc (ktmShift n)) (ktmShift n)) (.add (_ffBit bit) n))
private theorem h_case_succ_eq_ffbit_add : SpecValid s_case_succ_eq_ffbit_add :=
  let bit := KTm.var 0; let n := KTm.var 1
  let caseTm (x : KTm) := KTm.case x (ktmSucc (ktmShift n)) (ktmShift n)
  let motive := abstractVar 0 s_case_succ_eq_ffbit_add.goal
  let pFF := mkEqChain tyN1 (caseTm ktmFF)
    [ .ax (.d3BetaL .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
    , mkEqSym tyN1 (.add (ktmNat 1) n) (mkNatPlusTmEq 1 n)
    , mkCong tyN1 (.add (.var 0) (ktmShift n)) (ktmNat 1)
        (mkEqSym tyN1 (_ffBit ktmFF) (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1))) ]
  let pTT := mkEqChain tyN1 (caseTm ktmTT)
    [ .ax (.d3BetaR .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
    , mkEqSym tyN1 (.add ktmZeroN1 n) (.ax (.n1AddZero n))
    , mkCong tyN1 (.add (.var 0) (ktmShift n)) ktmZeroN1
        (mkEqSym tyN1 (_ffBit ktmTT) (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1))) ]
  proveSpec ev0 s_case_succ_eq_ffbit_add (mkFastTwoCases bit motive pFF pTT)

private def s_count_ff_cons_ffbit : EnvEntry :=
  let bit := KTm.var 0; let w := KTm.var 1
  mkSpec [tyTwo, tyW2] (.eq tyN1 (count_ff (ktmCons tyTwo bit w)) (.add (_ffBit bit) (count_ff w)))
private theorem h_count_ff_cons_ffbit : SpecValid s_count_ff_cons_ffbit :=
  let bit := KTm.var 0; let w := KTm.var 1
  proveSpec (h_count_ff_cons &> h_case_succ_eq_ffbit_add &> ev0) s_count_ff_cons_ffbit
    (mkEqTrans tyN1 (count_ff (ktmCons tyTwo bit w))
      (.lemma 0 [bit, w]) (.lemma 1 [bit, count_ff w]))

private def _ffBitSumRHS (f1 : KTm) : List KTm → KTm
  | []      => f1
  | x :: xs => .add (_ffBit x) (_ffBitSumRHS f1 xs)

private def s_count_ff_cons6_ffbit : EnvEntry :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2]
    (.eq tyN1 (count_ff (_cons6Bits b1 b2 b3 b4 b5 b6 w))
              (_ffBitSumRHS (count_ff w) [b1, b2, b3, b4, b5, b6]))
private theorem h_count_ff_cons6_ffbit : SpecValid s_count_ff_cons6_ffbit :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
  let w6 := ktmCons tyTwo b6 w; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3; let w1 := ktmCons tyTwo b1 w2
  let p6 := KProof.lemma 0 [b6, w]
  let p5 := mkEqTrans tyN1 (count_ff w5) (.lemma 0 [b5, w6])
    (mkCong tyN1 (.add (ktmShift (_ffBit b5)) (.var 0)) (count_ff w6) p6)
  let p4 := mkEqTrans tyN1 (count_ff w4) (.lemma 0 [b4, w5])
    (mkCong tyN1 (.add (ktmShift (_ffBit b4)) (.var 0)) (count_ff w5) p5)
  let p3 := mkEqTrans tyN1 (count_ff w3) (.lemma 0 [b3, w4])
    (mkCong tyN1 (.add (ktmShift (_ffBit b3)) (.var 0)) (count_ff w4) p4)
  let p2 := mkEqTrans tyN1 (count_ff w2) (.lemma 0 [b2, w3])
    (mkCong tyN1 (.add (ktmShift (_ffBit b2)) (.var 0)) (count_ff w3) p3)
  let p1 := mkEqTrans tyN1 (count_ff w1) (.lemma 0 [b1, w2])
    (mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.var 0)) (count_ff w2) p2)
  proveSpec (h_count_ff_cons_ffbit &> ev0) s_count_ff_cons6_ffbit p1

private def s_ffbit_le_one : EnvEntry := mkSpec [tyTwo] (.sub tyN1 tyN1 (_ffBit (.var 0)) (ktmNat 1))
private theorem h_ffbit_le_one : SpecValid s_ffbit_le_one :=
  let bit := KTm.var 0
  let mot1 := abstractVar 0 s_ffbit_le_one.goal
  let pFF1 := mkSubEqLe (_ffBit ktmFF) (ktmNat 1) (ktmNat 1)
    (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1)) ((mkSubReflOfTy tyN1 (ktmNat 1)).getD .topI)
  let pTT1 := mkSubEqLe (_ffBit ktmTT) ktmZeroN1 (ktmNat 1)
    (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1)) (.lemma 0 [ktmNat 1])
  proveSpec (h_le_zero &> ev0) s_ffbit_le_one (mkFastTwoCases bit mot1 pFF1 pTT1)

private def s_ffbit_ff_cover : EnvEntry :=
  let bit := KTm.var 0; let f0 := KTm.var 1; let rest := KTm.var 2
  mkSpec [tyTwo, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 f0 rest) (.sub tyN1 tyN1 (.add (_ffBit bit) f0) (.add (_ffBit ktmFF) rest)))
private theorem h_ffbit_ff_cover : SpecValid s_ffbit_ff_cover :=
  let bit := KTm.var 0; let f0 := KTm.var 1; let rest := KTm.var 2
  let pBitLeFF := mkLeEqSub (_ffBit bit) (ktmNat 1) (_ffBit ktmFF)
    (.lemma 0 [bit]) (mkEqSym tyN1 (_ffBit ktmFF) (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1)))
  proveSpec (h_ffbit_le_one &> h_add_le_mono &> ev0) s_ffbit_ff_cover
    (.impI (.sub tyN1 tyN1 f0 rest)
      (.impE (.impE (.lemma 1 [_ffBit bit, _ffBit ktmFF, f0, rest]) pBitLeFF) (.hyp 0)))

private def s_ffbit_tt_drop : EnvEntry :=
  let x := KTm.var 0; let rN := KTm.var 1
  mkSpec [tyN1, tyN1] (.imp (.sub tyN1 tyN1 x rN) (.sub tyN1 tyN1 x (.add (_ffBit ktmTT) rN)))
private theorem h_ffbit_tt_drop : SpecValid s_ffbit_tt_drop :=
  let x := KTm.var 0; let rN := KTm.var 1
  let pEqTT := mkEqTrans tyN1 (.add (_ffBit ktmTT) rN)
    (mkCong tyN1 (.add (.var 0) (ktmShift rN)) (_ffBit ktmTT) (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1)))
    (.ax (.n1AddZero rN))
  proveSpec ev0 s_ffbit_tt_drop
    (.impI (.sub tyN1 tyN1 x rN)
      (mkLeEqSub x rN (.add (_ffBit ktmTT) rN) (.hyp 0) (mkEqSym tyN1 (.add (_ffBit ktmTT) rN) pEqTT)))

private def s_ffbit_one_step : EnvEntry :=
  let b := KTm.var 0; let bdec := KTm.var 1; let f0 := KTm.var 2; let tailS := KTm.var 3
  mkSpec [tyTwo, tyTwo, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 f0 tailS)
      (.imp (.imp (.eq tyTwo b ktmTT) (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) tailS))
            (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) (.add (_ffBit b) tailS))))
private theorem h_ffbit_one_step : SpecValid s_ffbit_one_step :=
  let b := KTm.var 0; let bdec := KTm.var 1; let f0 := KTm.var 2; let tailS := KTm.var 3
  let mot := abstractVar 0 s_ffbit_one_step.goal
  let pFF := KProof.impI (.sub tyN1 tyN1 f0 tailS)
    (.impI (.imp (.eq tyTwo ktmFF ktmTT) (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) tailS))
      (.impE (.lemma 0 [bdec, f0, tailS]) (.hyp 1)))
  let pTT := KProof.impI (.sub tyN1 tyN1 f0 tailS)
    (.impI (.imp (.eq tyTwo ktmTT ktmTT) (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) tailS))
      (.impE (.lemma 1 [.add (_ffBit bdec) f0, tailS]) (.impE (.hyp 0) (.eqI ktmTT))))
  proveSpec (h_ffbit_ff_cover &> h_ffbit_tt_drop &> ev0) s_ffbit_one_step
    (mkFastTwoCases b mot pFF pTT)

private def _ffBitImpChain (bdec : KTm) : List KTm → KFm
  | []      => .eq tyTwo bdec ktmTT
  | x :: xs => .imp (.eq tyTwo x ktmTT) (_ffBitImpChain bdec xs)

private def _mkFFBitLeTailAt (hypIdx : Nat) (f0 f1 : KTm) : List KTm → KProof
  | []      => .hyp hypIdx
  | y :: ys =>
      let subT := _ffBitSumRHS f1 ys
      mkLeTransI 0 f0 subT (.add (_ffBit y) subT)
        (_mkFFBitLeTailAt hypIdx f0 f1 ys) (.lemma 1 [_ffBit y, subT])

private def _mkFFBitLinear (depth : Nat) (bdec f0 f1 : KTm) : List KTm → KProof → KProof
  | [], pAllTT =>
      let pEq0 := mkEqChain tyN1 (.add (_ffBit bdec) f0)
        [ mkCong tyN1 (.add (.var 0) (ktmShift f0)) (_ffBit bdec)
            (mkCongClosed1 tyN1 _ffBit bdec pAllTT)
        , mkCong tyN1 (.add (.var 0) (ktmShift f0)) (_ffBit ktmTT)
            (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1))
        , .ax (.n1AddZero f0) ]
      mkSubEqLe (.add (_ffBit bdec) f0) f0 f1 pEq0 (.hyp depth)
  | b :: bs, pImp =>
      let tailS := _ffBitSumRHS f1 bs
      let pF0LeTail := _mkFFBitLeTailAt depth f0 f1 bs
      let pNextImp := KProof.impE (kproofShiftHyps 0 1 pImp) (.hyp 0)
      let pIfTT := KProof.impI (.eq tyTwo b ktmTT) (_mkFFBitLinear (depth + 1) bdec f0 f1 bs pNextImp)
      .impE (.impE (.lemma 2 [b, bdec, f0, tailS]) pF0LeTail) pIfTT

private def s_ffbit6_step_le : EnvEntry :=
  let bdec := KTm.var 0; let f0 := KTm.var 7; let f1 := KTm.var 8
  let bs6 : List KTm := [1, 2, 3, 4, 5, 6].map KTm.var
  mkSpec [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyN1, tyN1]
    (.imp (_ffBitImpChain bdec bs6)
      (.imp (.sub tyN1 tyN1 f0 f1) (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) (_ffBitSumRHS f1 bs6))))
private theorem h_ffbit6_step_le : SpecValid s_ffbit6_step_le :=
  let bdec := KTm.var 0; let f0 := KTm.var 7; let f1 := KTm.var 8
  let bs6 : List KTm := [1, 2, 3, 4, 5, 6].map KTm.var
  let prf6 := KProof.impI (_ffBitImpChain bdec bs6)
    (.impI (.sub tyN1 tyN1 f0 f1) (_mkFFBitLinear 0 bdec f0 f1 bs6 (.hyp 1)))
  proveSpec (h_le_trans &> h_le_add_l &> h_ffbit_one_step &> ev0)
    s_ffbit6_step_le prf6

private def s_gadget_all_tt_imp_dec : EnvEntry :=
  let wi := KTm.var 0; let wj := KTm.var 1; let d := KTm.var 2
  let bdec := _evalCon2_4Vals (_whDecode wi) (_whDecode wj) d
  mkSpec [tyWH4, tyWH4, tySym4]
    (.imp (.eq tyTwo (_gBLR0 wi) ktmTT)
      (.imp (.eq tyTwo (_gBLR1 wi) ktmTT)
        (.imp (.eq tyTwo (_gBLR0 wj) ktmTT)
          (.imp (.eq tyTwo (_gBLR1 wj) ktmTT)
            (.imp (.eq tyTwo (_gXorE1 wi wj d) ktmTT)
              (.imp (.eq tyTwo (_gXorE12 wi wj d) ktmTT) (.eq tyTwo bdec ktmTT)))))))
private theorem h_gadget_all_tt_imp_dec : SpecValid s_gadget_all_tt_imp_dec :=
  let wi := KTm.var 0; let wj := KTm.var 1; let d := KTm.var 2
  let wi10 := KTm.fst (.snd wi); let wi01 := KTm.snd (.fst wi); let wi11 := KTm.snd (.snd wi)
  let wj10 := KTm.fst (.snd wj); let wj01 := KTm.snd (.fst wj); let wj11 := KTm.snd (.snd wj)
  let d1 := KTm.fst d; let d2 := KTm.snd d
  let b1 := _gBLR0 wi; let b2 := _gBLR1 wi; let b3 := _gBLR0 wj
  let b4 := _gBLR1 wj; let b5 := _gXorE1 wi wj d; let b6 := _gXorE12 wi wj d
  let pWi11 := KProof.impE (.lemma 0 [_bxor wi10 wi01, wi11]) (.hyp 4)
  let pWj11 := KProof.impE (.lemma 0 [_bxor wj10 wj01, wj11]) (.hyp 2)
  let pD1 := KProof.impE (.lemma 0 [_bxor wi10 wj10, d1]) (.hyp 1)
  let h6_1 := KProof.eqE (.eq tyTwo (_beq (_bxor (.var 0) (ktmShift wj11)) (ktmShift (_bxor d1 d2))) ktmTT)
    (mkEqSym tyTwo (_bxor wi10 wi01) pWi11) (.hyp 0)
  let h6_2 := KProof.eqE (.eq tyTwo (_beq (_bxor (ktmShift (_bxor wi10 wi01)) (.var 0)) (ktmShift (_bxor d1 d2))) ktmTT)
    (mkEqSym tyTwo (_bxor wj10 wj01) pWj11) h6_1
  let h6_3 := KProof.eqE (.eq tyTwo (_beq (ktmShift (_bxor (_bxor wi10 wi01) (_bxor wj10 wj01))) (_bxor (.var 0) (ktmShift d2))) ktmTT)
    (mkEqSym tyTwo (_bxor wi10 wj10) pD1) h6_2
  let pSwap := KProof.lemma 1 [wi10, wi01, wj10, wj01]
  let h6_4 := KProof.eqE (.eq tyTwo (_beq (.var 0) (ktmShift (_bxor (_bxor wi10 wj10) d2))) ktmTT) pSwap h6_3
  let pE2 := KProof.impE (.lemma 2 [_bxor wi10 wj10, _bxor wi01 wj01, d2]) h6_4
  let pDecI1 := mkEqSym tyTwo (.fst (_whDecode wi)) (.ax (.d2Fst wi10 wi01))
  let pDecJ1 := mkEqSym tyTwo (.fst (_whDecode wj)) (.ax (.d2Fst wj10 wj01))
  let pH1a := KProof.eqE (.eq tyTwo (_beq (_bxor (.var 0) (ktmShift wj10)) (ktmShift d1)) ktmTT) pDecI1 (.hyp 1)
  let pH1b := KProof.eqE (.eq tyTwo (_beq (_bxor (ktmShift (.fst (_whDecode wi))) (.var 0)) (ktmShift d1)) ktmTT) pDecJ1 pH1a
  let pDecI2 := mkEqSym tyTwo (.snd (_whDecode wi)) (.ax (.d2Snd wi10 wi01))
  let pDecJ2 := mkEqSym tyTwo (.snd (_whDecode wj)) (.ax (.d2Snd wj10 wj01))
  let pE2a := KProof.eqE (.eq tyTwo (_beq (_bxor (.var 0) (ktmShift wj01)) (ktmShift d2)) ktmTT) pDecI2 pE2
  let pE2b := KProof.eqE (.eq tyTwo (_beq (_bxor (ktmShift (.snd (_whDecode wi))) (.var 0)) (ktmShift d2)) ktmTT) pDecJ2 pE2a
  let pBdec := KProof.impE (.impE (.lemma 3
    [_beq (_bxor (.fst (_whDecode wi)) (.fst (_whDecode wj))) d1,
     _beq (_bxor (.snd (_whDecode wi)) (.snd (_whDecode wj))) d2]) pH1b) pE2b
  proveSpec (h_beq_sound &> h_xor4_swap &> h_xor_cancel_l &> h_band_intro &> ev0)
    s_gadget_all_tt_imp_dec
    (.impI (.eq tyTwo b1 ktmTT)
      (.impI (.eq tyTwo b2 ktmTT)
        (.impI (.eq tyTwo b3 ktmTT)
          (.impI (.eq tyTwo b4 ktmTT)
            (.impI (.eq tyTwo b5 ktmTT)
              (.impI (.eq tyTwo b6 ktmTT) pBdec))))))

private def s_unsat_base_abs : EnvEntry :=
  let evNil := KTm.var 0; let arNil := KTm.var 1
  mkSpec [tyW2, tyW2]
    (.imp (.eq tyW2 evNil (ktmNil tyTwo))
      (.imp (.eq tyW2 arNil (ktmNil tyTwo))
            (.sub tyN1 tyN1 (count_ff evNil) (count_ff arNil))))
private theorem h_unsat_base_abs : SpecValid s_unsat_base_abs :=
  let evNil := KTm.var 0; let arNil := KTm.var 1
  let pL := mkCongClosed1 tyN1 count_ff evNil (.hyp 1)
  let pR := mkCongClosed1 tyN1 count_ff arNil (.hyp 0)
  let body := mkSubEqLe (count_ff evNil) (count_ff (ktmNil tyTwo)) (count_ff arNil) pL
    (mkLeEqSub (count_ff (ktmNil tyTwo)) (count_ff (ktmNil tyTwo)) (count_ff arNil)
      ((mkSubReflOfTy tyN1 (count_ff (ktmNil tyTwo))).getD .topI)
      (mkEqSym tyN1 (count_ff arNil) pR))
  proveSpec ev0 s_unsat_base_abs
    (.impI (.eq tyW2 evNil (ktmNil tyTwo)) (.impI (.eq tyW2 arNil (ktmNil tyTwo)) body))

private def s_unsat_step_abs : EnvEntry :=
  let wi := KTm.var 0; let wj := KTm.var 1; let d := KTm.var 2
  let evCons := KTm.var 3; let evR := KTm.var 4; let arCons := KTm.var 5; let arR := KTm.var 6
  let bdec := _evalCon2_4Vals (_whDecode wi) (_whDecode wj) d
  mkSpec [tyWH4, tyWH4, tySym4, tyW2, tyW2, tyW2, tyW2]
    (.imp (.eq tyW2 evCons (ktmCons tyTwo bdec evR))
      (.imp (.eq tyW2 arCons (_cons6Gadget wi wj d arR))
        (.imp (.sub tyN1 tyN1 (count_ff evR) (count_ff arR))
              (.sub tyN1 tyN1 (count_ff evCons) (count_ff arCons)))))
private theorem h_unsat_step_abs : SpecValid s_unsat_step_abs :=
  let wi := KTm.var 0; let wj := KTm.var 1; let d := KTm.var 2
  let evCons := KTm.var 3; let evR := KTm.var 4; let arCons := KTm.var 5; let arR := KTm.var 6
  let bdec := _evalCon2_4Vals (_whDecode wi) (_whDecode wj) d
  let b1 := _gBLR0 wi; let b2 := _gBLR1 wi; let b3 := _gBLR0 wj
  let b4 := _gBLR1 wj; let b5 := _gXorE1 wi wj d; let b6 := _gXorE12 wi wj d
  let pEvCons := mkEqTrans tyN1 (count_ff evCons)
    (mkCongClosed1 tyN1 count_ff evCons (.hyp 2)) (.lemma 0 [bdec, evR])
  let s1 := _ffBitSumRHS (count_ff arR) [b1, b2, b3, b4, b5, b6]
  let pArCons := mkEqTrans tyN1 (count_ff arCons)
    (mkCongClosed1 tyN1 count_ff arCons (.hyp 1))
    (.lemma 1 [b1, b2, b3, b4, b5, b6, arR])
  let pStep := KProof.impE (.impE
    (.lemma 2 [bdec, b1, b2, b3, b4, b5, b6, count_ff evR, count_ff arR])
    (.lemma 3 [wi, wj, d])) (.hyp 0)
  let body := mkSubEqLe (count_ff evCons) (.add (_ffBit bdec) (count_ff evR)) (count_ff arCons)
    pEvCons
    (mkLeEqSub (.add (_ffBit bdec) (count_ff evR)) s1 (count_ff arCons)
      pStep (mkEqSym tyN1 (count_ff arCons) pArCons))
  proveSpec (h_count_ff_cons_ffbit &> h_count_ff_cons6_ffbit &> h_ffbit6_step_le &> h_gadget_all_tt_imp_dec &> ev0)
    s_unsat_step_abs
    (.impI (.eq tyW2 evCons (ktmCons tyTwo bdec evR))
      (.impI (.eq tyW2 arCons (_cons6Gadget wi wj d arR))
        (.impI (.sub tyN1 tyN1 (count_ff evR) (count_ff arR)) body)))

private def _unsatMotive : KFm :=
  .sub tyN1 tyN1 (count_ff (eval_2csp4_dec (.var 1) (.var 0))) (count_ff (alpha_red (.var 1) (.var 0)))

private def s_alpha_red_unsat_le : EnvEntry :=
  let p := KTm.var 0; let phi := KTm.var 1
  mkSpec [tyProofWH, tyCSP2_4]
    (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec p phi)) (count_ff (alpha_red p phi)))
private theorem h_alpha_red_unsat_le : SpecValid s_alpha_red_unsat_le := by
  let G : Ctx := [tyProofWH, tyCSP2_4]
  let Gc : Ctx := [tyCSP2_4, tyCon2_4, tyProofWH, tyCSP2_4]
  let p := KTm.var 0; let phi := KTm.var 1
  let nilC := ktmNil tyCon2_4
  have hP : inferKType G p = some tyProofWH := rfl
  have hPhi : inferKType G phi = some tyCSP2_4 := rfl
  have hGoalWf : checkKFm G s_alpha_red_unsat_le.goal = true :=
    checkKFm_sub (inferKType_count_ff (inferKType_eval_2csp4_dec hP hPhi))
      (inferKType_count_ff (inferKType_alpha_red hP hPhi))
  have hM0 : inferKType (tyCSP2_4 :: G) (.var 0) = some tyCSP2_4 := rfl
  have hM1 : inferKType (tyCSP2_4 :: G) (.var 1) = some tyProofWH := rfl
  have hMotWf : checkKFm (tyCSP2_4 :: G) _unsatMotive = true :=
    checkKFm_sub (inferKType_count_ff (inferKType_eval_2csp4_dec hM1 hM0))
      (inferKType_count_ff (inferKType_alpha_red hM1 hM0))
  let goalNil := KFm.sub tyN1 tyN1 (count_ff (eval_2csp4_dec p nilC)) (count_ff (alpha_red p nilC))
  have hBaseInst : NDPrv Footprint.muIPV G []
      (.imp (.eq tyW2 (eval_2csp4_dec p nilC) (ktmNil tyTwo))
        (.imp (.eq tyW2 (alpha_red p nilC) (ktmNil tyTwo)) goalNil)) :=
    ndInst0Eq G h_unsat_base_abs [eval_2csp4_dec p nilC, alpha_red p nilC] rfl
      (checkKArgs_cons (inferKType_eval_2csp4_dec hP rfl)
        (checkKArgs_cons (inferKType_alpha_red hP rfl) rfl))
      (by simp only [s_unsat_base_abs, mkSpec, kfmInstArgs, kfmSubst, ktmNil_subst, count_ff_subst]; rfl)
  have hNil : NDPrv Footprint.muIPV G [] goalNil :=
    ndImpE (ndImpE hBaseInst (nd_eval_2csp4_dec_nil rfl hP)) (nd_alpha_red_nil rfl hP)
  let rest := KTm.var 0; let c := KTm.var 1; let pC := KTm.var 2
  let consCR := ktmCons tyCon2_4 c rest
  let wi := _wh4Nth pC (.fst (.fst c)); let wj := _wh4Nth pC (.snd (.fst c)); let d := KTm.snd c
  have hR0 : inferKType Gc rest = some tyCSP2_4 := rfl
  have hC1 : inferKType Gc c = some tyCon2_4 := rfl
  have hPC : inferKType Gc pC = some tyProofWH := rfl
  have hConsCR : inferKType Gc consCR = some tyCSP2_4 := inferKType_cons_con hC1 hR0
  have hWi : inferKType Gc wi = some tyWH4 := inferKType_wh4Nth hPC (inferKType_fst (inferKType_fst hC1))
  have hWj : inferKType Gc wj = some tyWH4 := inferKType_wh4Nth hPC (inferKType_snd (inferKType_fst hC1))
  have hD : inferKType Gc d = some tySym4 := inferKType_snd hC1
  let goalCons := KFm.imp
    (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec pC rest)) (count_ff (alpha_red pC rest)))
    (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec pC consCR)) (count_ff (alpha_red pC consCR)))
  have hStepInst : NDPrv Footprint.muIPV Gc []
      (.imp (.eq tyW2 (eval_2csp4_dec pC consCR) (_fEval2CSP4Dec pC c (eval_2csp4_dec pC rest)))
        (.imp (.eq tyW2 (alpha_red pC consCR) (_fAlphaRed pC c (alpha_red pC rest))) goalCons)) :=
    ndInst0Eq Gc h_unsat_step_abs
      [wi, wj, d, eval_2csp4_dec pC consCR, eval_2csp4_dec pC rest, alpha_red pC consCR, alpha_red pC rest]
      rfl
      (checkKArgs_cons hWi (checkKArgs_cons hWj (checkKArgs_cons hD
        (checkKArgs_cons (inferKType_eval_2csp4_dec hPC hConsCR)
          (checkKArgs_cons (inferKType_eval_2csp4_dec hPC hR0)
            (checkKArgs_cons (inferKType_alpha_red hPC hConsCR)
              (checkKArgs_cons (inferKType_alpha_red hPC hR0) rfl)))))))
      (by simp only [s_unsat_step_abs, mkSpec, kfmInstArgs, kfmSubst, ktmCons_subst,
            _evalCon2_4Vals_subst, _whDecode_subst, _cons6Gadget_subst, count_ff_subst]; rfl)
  have hCons : NDPrv Footprint.muIPV Gc [] goalCons :=
    ndImpE (ndImpE hStepInst (nd_eval_2csp4_dec_cons rfl hPC hC1 hR0))
      (nd_alpha_red_cons rfl hPC hC1 hR0)
  exact ⟨rfl, hGoalWf,
    ndCSPIndEq phi _unsatMotive s_alpha_red_unsat_le.goal goalNil goalCons
      rfl hPhi hMotWf rfl
      (by simp only [s_alpha_red_unsat_le, mkSpec, _unsatMotive, kfmSubst0, kfmSubst,
            count_ff_subst, eval_2csp4_dec_subst, alpha_red_subst]; rfl)
      (by simp only [_unsatMotive, kfmSubst0, kfmSubst, count_ff_subst,
            eval_2csp4_dec_subst, alpha_red_subst]; rfl)
      (by rw [kfmRen_as_subst]; simp only [_unsatMotive, kfmSubst, count_ff_subst,
            eval_2csp4_dec_subst, alpha_red_subst]; rfl)
      hNil hCons⟩

-- Factored 1-node variable gap lemma & `alpha_red_gap_preserve`
private def s_gap_abs : EnvEntry :=
  let a := KTm.var 0; let m := KTm.var 1; let l0 := KTm.var 2
  let l1 := KTm.var 3; let f0 := KTm.var 4; let f1 := KTm.var 5
  let six := ktmNat 6
  mkSpec [tyN1, tyN1, tyN1, tyN1, tyN1, tyN1]
    (.imp (.eq tyN1 l1 (.mul six l0))
      (.imp (.sub tyN1 tyN1 f0 f1)
        (.imp (.sub tyN1 tyN1 (.mul a l0) (.mul m f0))
              (.sub tyN1 tyN1 (.mul a l1) (.mul (.mul six m) f1)))))
private theorem h_gap_abs : SpecValid s_gap_abs :=
  let a := KTm.var 0; let m := KTm.var 1; let l0 := KTm.var 2
  let l1 := KTm.var 3; let f0 := KTm.var 4; let f1 := KTm.var 5
  let six := ktmNat 6
  let pAL1Eq := mkEqChain tyN1 (.mul a l1)
    [ mkCong tyN1 (.mul (ktmShift a) (.var 0)) l1 (.hyp 2)
    , mkEqSym tyN1 (.mul (.mul a six) l0) (.lemma 1 [a, six, l0])
    , mkCong tyN1 (.mul (.var 0) (ktmShift l0)) (.mul a six) (.lemma 2 [a, six])
    , .lemma 1 [six, a, l0] ]
  let pLe1 := KProof.impE (.lemma 3 [six, .mul a l0, .mul m f0]) (.hyp 0)
  let pLe2 := mkLeEqSub (.mul six (.mul a l0)) (.mul six (.mul m f0)) (.mul (.mul six m) f0)
    pLe1 (mkEqSym tyN1 (.mul (.mul six m) f0) (.lemma 1 [six, m, f0]))
  let pLe3 := KProof.impE (.lemma 3 [.mul six m, f0, f1]) (.hyp 1)
  let pChain := mkSubEqLe (.mul a l1) (.mul six (.mul a l0)) (.mul (.mul six m) f1)
    pAL1Eq (mkLeTransI 0 (.mul six (.mul a l0)) (.mul (.mul six m) f0) (.mul (.mul six m) f1) pLe2 pLe3)
  proveSpec (h_le_trans &> h_mul_assoc &> h_mul_comm &> h_mul_le_mono_l &> ev0)
    s_gap_abs
    (.impI (.eq tyN1 l1 (.mul six l0))
      (.impI (.sub tyN1 tyN1 f0 f1)
        (.impI (.sub tyN1 tyN1 (.mul a l0) (.mul m f0)) pChain)))

private def s_alpha_red_gap_preserve : EnvEntry :=
  let a := KTm.var 0; let m := KTm.var 1; let u := KTm.var 2; let p := KTm.var 3; let phi := KTm.var 4
  let l0 := w2_len (eval_2csp4 u phi); let l1 := w2_len (alpha_red p phi)
  let f0 := count_ff (eval_2csp4_dec p phi); let f1 := count_ff (alpha_red p phi)
  mkSpec [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.mul a l0) (.mul m f0))
          (.sub tyN1 tyN1 (.mul a l1) (.mul (.mul (ktmNat 6) m) f1)))
private theorem h_alpha_red_gap_preserve : SpecValid s_alpha_red_gap_preserve := by
  let G : Ctx := [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4]
  let a := KTm.var 0; let m := KTm.var 1; let u := KTm.var 2; let p := KTm.var 3; let phi := KTm.var 4
  let l0 := w2_len (eval_2csp4 u phi); let l1 := w2_len (alpha_red p phi)
  let f0 := count_ff (eval_2csp4_dec p phi); let f1 := count_ff (alpha_red p phi)
  have hA : inferKType G a = some tyN1 := rfl
  have hM : inferKType G m = some tyN1 := rfl
  have hU : inferKType G u = some tyAssign4 := rfl
  have hP : inferKType G p = some tyProofWH := rfl
  have hPhi : inferKType G phi = some tyCSP2_4 := rfl
  have hL0 : inferKType G l0 = some tyN1 := inferKType_w2_len (inferKType_eval_2csp4 hU hPhi)
  have hL1 : inferKType G l1 = some tyN1 := inferKType_w2_len (inferKType_alpha_red hP hPhi)
  have hF0 : inferKType G f0 = some tyN1 := inferKType_count_ff (inferKType_eval_2csp4_dec hP hPhi)
  have hF1 : inferKType G f1 = some tyN1 := inferKType_count_ff (inferKType_alpha_red hP hPhi)
  have hGoalWf : checkKFm G s_alpha_red_gap_preserve.goal = true :=
    checkKFm_imp (checkKFm_sub (inferKType_mul hA hL0) (inferKType_mul hM hF0))
      (checkKFm_sub (inferKType_mul hA hL1) (inferKType_mul (inferKType_mul rfl hM) hF1))
  have hCount : NDPrv Footprint.muIPV G [] (.eq tyN1 l1 (.mul (ktmNat 6) l0)) :=
    ndInst0Eq G h_alpha_red_count [u, p, phi] rfl
      (checkKArgs_cons hU (checkKArgs_cons hP (checkKArgs_cons hPhi rfl)))
      (by simp only [s_alpha_red_count, mkSpec, kfmInstArgs, kfmSubst, w2_len_subst,
            alpha_red_subst, eval_2csp4_subst, ktmNat6_subst, ktmSubst]; rfl)
  have hUnsat : NDPrv Footprint.muIPV G [] (.sub tyN1 tyN1 f0 f1) :=
    ndInst0Eq G h_alpha_red_unsat_le [p, phi] rfl
      (checkKArgs_cons hP (checkKArgs_cons hPhi rfl))
      (by simp only [s_alpha_red_unsat_le, mkSpec, kfmInstArgs, kfmSubst, count_ff_subst,
            eval_2csp4_dec_subst, alpha_red_subst]; rfl)
  have hGap : NDPrv Footprint.muIPV G []
      (.imp (.eq tyN1 l1 (.mul (ktmNat 6) l0))
        (.imp (.sub tyN1 tyN1 f0 f1) s_alpha_red_gap_preserve.goal)) :=
    ndInst0Eq G h_gap_abs [a, m, l0, l1, f0, f1] rfl
      (checkKArgs_cons hA (checkKArgs_cons hM (checkKArgs_cons hL0
        (checkKArgs_cons hL1 (checkKArgs_cons hF0 (checkKArgs_cons hF1 rfl))))))
      (by simp only [s_gap_abs, mkSpec, kfmInstArgs, kfmSubst, ktmNat6_subst, ktmSubst]; rfl)
  exact ⟨rfl, hGoalWf, ndImpE (ndImpE hGap hCount) hUnsat⟩

-- ============================================================================
-- Part 9: Exported `[IPV]` Theorems
-- ============================================================================

theorem w2_len_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  h_w2_len_nil.2.2

theorem w2_len_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  h_w2_len_cons.2.2

theorem count_ff_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1) :=
  h_count_ff_nil.2.2

theorem count_ff_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1))))) :=
  h_count_ff_cons.2.2

theorem eval_2csp4_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyAssign4] []
      (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  h_eval_2csp4_at_nil.2.2

theorem eval_2csp4_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyAssign4, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo
                (_evalCon2_4Vals (_sym4Nth (.var 1) (.fst (.fst (.var 2))))
                                 (_sym4Nth (.var 1) (.snd (.fst (.var 2))))
                                 (.snd (.var 2)))
                (eval_2csp4_at (.var 0) (.var 1) (.var 3))))) :=
  h_eval_2csp4_at_cons.2.2

theorem eval_2csp4_dec_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyProofWH] []
      (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  h_eval_2csp4_dec_at_nil.2.2

theorem eval_2csp4_dec_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo
                (_evalCon2_4Vals (_whDecode (_wh4Nth (.var 1) (.fst (.fst (.var 2)))))
                                 (_whDecode (_wh4Nth (.var 1) (.snd (.fst (.var 2)))))
                                 (.snd (.var 2)))
                (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3))))) :=
  h_eval_2csp4_dec_at_cons.2.2

theorem alpha_red_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyProofWH] []
      (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  h_alpha_red_at_nil.2.2

theorem alpha_red_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.add (.norm (ktmCons tyCon2_4 (.var 2) (.var 3)))
                                  (.norm (ktmCons tyCon2_4 (.var 2) (.var 3)))) (.var 0))
            (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo (_chkBLR0I (.var 1) (.var 2))
                (ktmCons tyTwo (_chkBLR1I (.var 1) (.var 2))
                  (ktmCons tyTwo (_chkBLR0J (.var 1) (.var 2))
                    (ktmCons tyTwo (_chkBLR1J (.var 1) (.var 2))
                      (ktmCons tyTwo (_chkXorE1 (.var 1) (.var 2))
                        (ktmCons tyTwo (_chkXorE12 (.var 1) (.var 2))
                          (alpha_red_at (.var 0) (.var 1) (.var 3)))))))))) :=
  h_alpha_red_at_cons.2.2

theorem wh_consistent_nil :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmNil tyCon2_4)) ktmTT) :=
  h_wh_consistent_nil.2.2

theorem wh_consistent_cons :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
        (_band
          (_band (_wh4Eq (_wh4Nth (.var 1) (.fst (.fst (.var 2))))
                         (_whEncode (_sym4Nth (.var 0) (.fst (.fst (.var 2))))))
                 (_wh4Eq (_wh4Nth (.var 1) (.snd (.fst (.var 2))))
                         (_whEncode (_sym4Nth (.var 0) (.snd (.fst (.var 2)))))))
          (wh_consistent (.var 0) (.var 1) (.var 3)))) :=
  h_wh_consistent_cons.2.2

theorem wh_blr_iff_codeword :
    NDPrv Footprint.muIPV [tyWH4] []
      (.and (.imp (.eq tyTwo (_whIsLinear (.var 0)) ktmTT)
                  (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0)))))
            (.imp (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0))))
                  (.eq tyTwo (_whIsLinear (.var 0)) ktmTT))) :=
  h_wh_blr_iff_codeword.2.2

theorem alpha_red_count :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] []
      (.eq tyN1 (w2_len (alpha_red (.var 1) (.var 2)))
                (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 0) (.var 2))))) :=
  h_alpha_red_count.2.2

theorem alpha_red_complete :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] []
      (.imp (.eq tyN1 (count_ff (eval_2csp4 (.var 0) (.var 2))) ktmZeroN1)
            (.imp (.eq tyTwo (wh_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
                  (.eq tyN1 (count_ff (alpha_red (.var 1) (.var 2))) ktmZeroN1))) :=
  h_alpha_red_complete.2.2

theorem alpha_red_unsat_le :
    NDPrv Footprint.muIPV [tyProofWH, tyCSP2_4] []
      (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec (.var 0) (.var 1)))
                      (count_ff (alpha_red (.var 0) (.var 1)))) :=
  h_alpha_red_unsat_le.2.2

theorem alpha_red_gap_preserve :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_2csp4 (.var 2) (.var 4))))
                            (.mul (.var 1) (count_ff (eval_2csp4_dec (.var 3) (.var 4)))))
            (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (alpha_red (.var 3) (.var 4))))
                            (.mul (.mul (ktmNat 6) (.var 1)) (count_ff (alpha_red (.var 3) (.var 4)))))) :=
  h_alpha_red_gap_preserve.2.2
