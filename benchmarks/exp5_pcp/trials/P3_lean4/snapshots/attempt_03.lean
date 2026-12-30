import MuPVLean
open MuPVLean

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
-- Part 2: Per-Lemma Isolated Kernel Verification Bridge (`VLem`)
-- ============================================================================

private structure VLem where
  spec  : EnvEntry
  valid : wfCtx spec.ctx = true ∧ checkKFm spec.ctx spec.goal = true ∧ NDPrv spec.fp spec.ctx [] spec.goal

private def vEnvOf : List VLem → List EnvEntry
  | []      => []
  | l :: ls => l.spec :: vEnvOf ls

private theorem vEnvOf_valid : ∀ (ls : List VLem), EnvValid (vEnvOf ls)
  | []      => fun _ h => False.elim (List.not_mem_nil h)
  | l :: ls => by
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact l.valid
      · exact vEnvOf_valid ls e hmem

private def checkVLem (deps : List VLem) (ctx : Ctx) (goal : KFm) (prf : KProof) : Bool :=
  match checkEntry (vEnvOf deps) { ctx := ctx, goal := goal, budget := some Footprint.muIPV, proof := prf } with
  | some _ => true
  | none   => false

private theorem mkVLemValid (deps : List VLem) (ctx : Ctx) (goal : KFm) (prf : KProof)
    (hchk : checkVLem deps ctx goal prf = true) :
    wfCtx ctx = true ∧ checkKFm ctx goal = true ∧ NDPrv Footprint.muIPV ctx [] goal := by
  unfold checkVLem at hchk
  cases he : checkEntry (vEnvOf deps) { ctx := ctx, goal := goal, budget := some Footprint.muIPV, proof := prf } with
  | none => simp [he] at hchk
  | some item =>
      have ⟨_, hval⟩ := checkEntry_sound (vEnvOf_valid deps) he
      exact hval

private def mkVLem (deps : List VLem) (ctx : Ctx) (goal : KFm) (prf : KProof)
    (hchk : checkVLem deps ctx goal prf = true) : VLem :=
  ⟨⟨ctx, goal, Footprint.muIPV⟩, mkVLemValid deps ctx goal prf hchk⟩

-- ============================================================================
-- Part 3: Proof Combinators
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

-- ============================================================================
-- Part 4: Ground Boolean Evaluator & Truth-Table Prover
-- ============================================================================

private def evalGround (G : Ctx) : Nat → KTm → Option (KTm × KProof)
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .unit => some (.unit, .eqI .unit)
    | .inl .one .one .unit => some (ktmFF, .eqI ktmFF)
    | .inr .one .one .unit => some (ktmTT, .eqI ktmTT)
    | .inl sig1 sig2 r => do
        let (r', pR) ← evalGround G fuel r
        some (.inl sig1 sig2 r', mkCong (.sum sig1 sig2) (.inl sig1 sig2 (.var 0)) r pR)
    | .inr sig1 sig2 r => do
        let (r', pR) ← evalGround G fuel r
        some (.inr sig1 sig2 r', mkCong (.sum sig1 sig2) (.inr sig1 sig2 (.var 0)) r pR)
    | .pair a b => do
        let sigA ← inferKType G a
        let sigB ← inferKType G b
        let (a', pA) ← evalGround G fuel a
        let (b', pB) ← evalGround G fuel b
        some (.pair a' b', mkCongClosed2 (.prod sigA sigB) .pair a a' b b' pA pB)
    | .fst r => do
        let (r', pR) ← evalGround G fuel r
        match r' with
        | .pair a' b' => do
            let sigA ← inferKType G a'
            let p1 := mkCong sigA (.fst (.var 0)) r pR
            let p2 := KProof.ax (.d2Fst a' b')
            some (a', mkEqTrans sigA (.fst r) p1 p2)
        | _ => none
    | .snd r => do
        let (r', pR) ← evalGround G fuel r
        match r' with
        | .pair a' b' => do
            let sigB ← inferKType G b'
            let p1 := mkCong sigB (.snd (.var 0)) r pR
            let p2 := KProof.ax (.d2Snd a' b')
            some (b', mkEqTrans sigB (.snd r) p1 p2)
        | _ => none
    | .case r u v => do
        let rho ← inferKType G t
        let (r', pR) ← evalGround G fuel r
        let uL := ktmRen (upRen Nat.succ) u
        let vL := ktmRen (upRen Nat.succ) v
        let pCase := mkCong rho (.case (.var 0) uL vL) r pR
        match r' with
        | .inl _ sig2 s0 => do
            let pBeta := KProof.ax (.d3BetaL sig2 s0 u v)
            let (res, pRes) ← evalGround G fuel (ktmSubst0 s0 u)
            some (res, mkEqChain rho t [pCase, pBeta, pRes])
        | .inr sig1 _ t0 => do
            let pBeta := KProof.ax (.d3BetaR sig1 t0 u v)
            let (res, pRes) ← evalGround G fuel (ktmSubst0 t0 v)
            some (res, mkEqChain rho t [pCase, pBeta, pRes])
        | _ => none
    | _ => none

private def mkGroundNeq (G : Ctx) : Nat → KTm → KTm → KProof → Option KProof
  | 0, _, _, _ => none
  | fuel + 1, v1, v2, pEq =>
    match v1, v2 with
    | .inl .one .one .unit, .inr .one .one .unit =>
        some (.impE (.ax (.d3Disj .unit .unit)) pEq)
    | .inr .one .one .unit, .inl .one .one .unit =>
        some (.impE (.ax (.d3Disj .unit .unit)) (mkEqSym tyTwo ktmTT pEq))
    | .pair a1 b1, .pair a2 b2 =>
        if !ktmEqErased a1 a2 then do
          let sigA ← inferKType G a1
          let pFst := mkCong sigA (.fst (.var 0)) (.pair a1 b1) pEq
          let pA := mkEqChain sigA a1
            [mkEqSym sigA (.fst (.pair a1 b1)) (.ax (.d2Fst a1 b1)), pFst, .ax (.d2Fst a2 b2)]
          mkGroundNeq G fuel a1 a2 pA
        else do
          let sigB ← inferKType G b1
          let pSnd := mkCong sigB (.snd (.var 0)) (.pair a1 b1) pEq
          let pB := mkEqChain sigB b1
            [mkEqSym sigB (.snd (.pair a1 b1)) (.ax (.d2Snd a1 b1)), pSnd, .ax (.d2Snd a2 b2)]
          mkGroundNeq G fuel b1 b2 pB
    | _, _ => none

private def proveGroundFm (G : Ctx) : KFm → Option KProof
  | .eq sig lhs rhs => do
      let (vL, pL) ← evalGround G 32 lhs
      let (vR, pR) ← evalGround G 32 rhs
      if ktmEqErased vL vR then
        some (mkEqTrans sig lhs pL (mkEqSym sig rhs pR))
      else none
  | .and a b => do
      let pA ← proveGroundFm G a
      let pB ← proveGroundFm G b
      some (.andI pA pB)
  | .imp (.eq sig lhs rhs) psi => do
      let (vL, pL) ← evalGround G 32 lhs
      let (vR, pR) ← evalGround G 32 rhs
      if ktmEqErased vL vR then do
        let pPsi ← proveGroundFm G psi
        some (.impI (.eq sig lhs rhs) pPsi)
      else do
        let pValEq := mkEqChain sig vL [mkEqSym sig lhs pL, .hyp 0, pR]
        let pBot ← mkGroundNeq G 16 vL vR pValEq
        some (.impI (.eq sig lhs rhs) (.botE psi pBot))
  | _ => none

private def proveBoolVars (G : Ctx) : List Nat → KFm → Option KProof
  | [], phi => proveGroundFm G phi
  | k :: ks, phi => do
      let motive := abstractVar k phi
      let pFF ← proveBoolVars G ks (kfmSubst0 ktmFF motive)
      let pTT ← proveBoolVars G ks (kfmSubst0 ktmTT motive)
      some (mkTwoCases (.var k) motive pFF pTT)

-- ============================================================================
-- Part 5: Closed-Type `map` Identity & List Iterator Unfolding Combinators
-- ============================================================================

private def mkClosedMapId : Nat → Ty → List Ty → List KTm → KTm → Option KProof
  | 0, _, _, _, _ => none
  | fuel + 1, g, alphas, bs, x =>
    match g with
    | .one =>
        let pXUnit := KProof.ax (.d1One x)
        let bsL := ktmRenList (upRen Nat.succ) bs
        let pCong := mkCong .one (.map .one alphas (.var 0) bsL) x pXUnit
        let pD5 := KProof.ax (.d5One alphas bs)
        some (mkEqChain .one (.map .one alphas x bs) [pCong, pD5, mkEqSym .one x pXUnit])
    | .sum g1 g2 => do
        let bsL := ktmRenList (upRen Nat.succ) bs
        let motive := KFm.eq g (.map g alphas (.var 0) bsL) (.var 0)
        let pRecL ← mkClosedMapId fuel g1 alphas bsL (.var 0)
        let pD5L := KProof.ax (.d5SumL g1 g2 alphas bsL (.var 0))
        let leftBr := mkEqTrans g (.map g alphas (.inl g1 g2 (.var 0)) bsL)
          pD5L (mkCong g (.inl g1 g2 (.var 0)) (.map g1 alphas (.var 0) bsL) pRecL)
        let pRecR ← mkClosedMapId fuel g2 alphas bsL (.var 0)
        let pD5R := KProof.ax (.d5SumR g1 g2 alphas bsL (.var 0))
        let rightBr := mkEqTrans g (.map g alphas (.inr g1 g2 (.var 0)) bsL)
          pD5R (mkCong g (.inr g1 g2 (.var 0)) (.map g2 alphas (.var 0) bsL) pRecR)
        some (mkSumCases g1 g2 x motive leftBr rightBr)
    | .prod g1 g2 => do
        let pEta := KProof.ax (.d2Eta x)
        let bsL := ktmRenList (upRen Nat.succ) bs
        let pCong := mkCong g (.map g alphas (.var 0) bsL) x pEta
        let pD5 := KProof.ax (.d5Prod g1 g2 alphas bs (.fst x) (.snd x))
        let pRec1 ← mkClosedMapId fuel g1 alphas bs (.fst x)
        let pRec2 ← mkClosedMapId fuel g2 alphas bs (.snd x)
        let pPair := mkCongClosed2 g .pair
          (.map g1 alphas (.fst x) bs) (.fst x)
          (.map g2 alphas (.snd x) bs) (.snd x) pRec1 pRec2
        some (mkEqChain g (.map g alphas x bs) [pCong, pD5, pPair, mkEqSym g x pEta])
    | .mu _ =>
        if g == tyN1 then
          let bs1 := ktmRenList (upRen Nat.succ) bs
          let phi := KFm.eq tyN1 (.map tyN1 alphas (.var 0) bs1) (.var 0)
          let recMap0 := KTm.map tyN1 alphas (.var 0) bs1
          let oAlphas := tyN1 :: alphas
          let oBs0 := recMap0 :: bs
          let v0 := KTm.inl .one tyN1 .unit
          let pMu0 := KProof.ax (.d5Mu fN1 alphas bs v0)
          let pSum0 := KProof.ax (.d5SumL .one (.var 0) oAlphas oBs0 .unit)
          let pOne0 := KProof.ax (.d5One oAlphas oBs0)
          let pInl0 := mkCong (.sum .one tyN1) (.inl .one tyN1 (.var 0)) (.map .one oAlphas .unit oBs0) pOne0
          let pIn0 := mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 oAlphas v0 oBs0)
            (mkEqTrans (.sum .one tyN1) (.map fN1 oAlphas v0 oBs0) pSum0 pInl0)
          let pBase := mkEqTrans tyN1 (.map tyN1 alphas ktmZeroN1 bs) pMu0 pIn0
          let bs2 := ktmRenList (upRen Nat.succ) bs1
          let recMap1 := KTm.map tyN1 alphas (.var 0) bs2
          let oBs1 := recMap1 :: bs1
          let vk := KTm.inr .one tyN1 (.var 0)
          let pMuS := KProof.ax (.d5Mu fN1 alphas bs1 vk)
          let pSumS := KProof.ax (.d5SumR .one (.var 0) oAlphas oBs1 (.var 0))
          let pVarS := KProof.ax (.d5Var oAlphas oBs1 0 (.var 0))
          let pVarEqK := mkEqTrans tyN1 (.map (.var 0) oAlphas (.var 0) oBs1) pVarS (.hyp 0)
          let pInrS := mkCong (.sum .one tyN1) (.inr .one tyN1 (.var 0))
            (.map (.var 0) oAlphas (.var 0) oBs1) pVarEqK
          let pInS := mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 oAlphas vk oBs1)
            (mkEqTrans (.sum .one tyN1) (.map fN1 oAlphas vk oBs1) pSumS pInrS)
          let pStep := mkEqTrans tyN1 (.map tyN1 alphas (ktmSucc (.var 0)) bs1) pMuS pInS
          mkN1Ind x phi pBase pStep
        else none
    | _ => none

private def mkListIterNilCandEq (elt sig : Ty) (nilVal consBr bound : KTm) : KProof :=
  let fBody := fList elt
  let listTy := tyList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  let v := KTm.inl .one (.prod elt listTy) .unit
  let mapped := KTm.map fBody [listTy] v [iterBranch]
  let inlUnit := KTm.inl .one (.prod elt sig) .unit
  let p1 := KProof.ax (.d5SumL .one (.prod (tyShift elt) (.var 0)) [listTy] [iterBranch] .unit)
  let p2 := KProof.ax (.d5One [listTy] [iterBranch])
  let pInl := mkCong (.sum .one (.prod elt sig)) (.inl .one (.prod elt sig) (.var 0))
    (.map .one [listTy] .unit [iterBranch]) p2
  let pMapped := mkEqTrans (.sum .one (.prod elt sig)) mapped p1 pInl
  let pCand1 := mkCong sig step mapped pMapped
  let nilSub := ktmSubst (upKtm (scons inlUnit KTm.var)) nilVal
  let consSub := ktmSubst (upKtm (scons inlUnit KTm.var)) consBr
  let pBeta := KProof.ax (.d3BetaL (.prod elt sig) .unit nilSub consSub)
  mkEqTrans sig (iterStepCand fBody sig v step bound) pCand1 pBeta

private def mkListIterConsCandEq (elt sig : Ty) (nilVal consBr : KTm)
    (fCur fShift : KTm → KTm → KTm) (c rest bound : KTm) : KProof :=
  let fBody := fList elt
  let listTy := tyList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift bound)
  let v := KTm.inr .one (.prod elt listTy) (.pair c rest)
  let mapped := KTm.map fBody [listTy] v [iterBranch]
  let recTm := KTm.iter fBody sig rest step bound
  let inrPair := KTm.inr .one (.prod elt sig) (.pair c recTm)
  let p1 := KProof.ax (.d5SumR .one (.prod (tyShift elt) (.var 0)) [listTy] [iterBranch] (.pair c rest))
  let p2 := KProof.ax (.d5Prod (tyShift elt) (.var 0) [listTy] [iterBranch] c rest)
  let pMapC := (mkClosedMapId 16 elt [listTy] [iterBranch] c).getD .topI
  let pMapR := KProof.ax (.d5Var [listTy] [iterBranch] 0 rest)
  let pPair := mkCongClosed2 (.prod elt sig) .pair
    (.map (tyShift elt) [listTy] c [iterBranch]) c
    (.map (.var 0) [listTy] rest [iterBranch]) recTm pMapC pMapR
  let pProd := mkEqTrans (.prod elt sig)
    (.map (.prod (tyShift elt) (.var 0)) [listTy] (.pair c rest) [iterBranch]) p2 pPair
  let pInr := mkCong (.sum .one (.prod elt sig)) (.inr .one (.prod elt sig) (.var 0))
    (.map (.prod (tyShift elt) (.var 0)) [listTy] (.pair c rest) [iterBranch]) pProd
  let pMapped := mkEqTrans (.sum .one (.prod elt sig)) mapped p1 pInr
  let pCand1 := mkCong sig step mapped pMapped
  let nilSub := ktmSubst (upKtm (scons inrPair KTm.var)) nilVal
  let consSub := ktmSubst (upKtm (scons inrPair KTm.var)) consBr
  let pBeta := KProof.ax (.d3BetaR .one (.pair c recTm) nilSub consSub)
  let fstP := KTm.fst (.pair c recTm)
  let sndP := KTm.snd (.pair c recTm)
  let pCongA := mkCong sig (fShift (.var 0) (ktmShift sndP)) fstP (.ax (.d2Fst c recTm))
  let pCongB := mkCong sig (fShift (ktmShift c) (.var 0)) sndP (.ax (.d2Snd c recTm))
  let pF := mkEqTrans sig (fCur fstP sndP) pCongA pCongB
  mkEqChain sig (iterStepCand fBody sig v step bound) [pCand1, pBeta, pF]

private def mkFireListIterNil (elt sig : Ty) (nilVal consBr bound : KTm)
    (pNilValNormLeBound : KProof) : KProof :=
  let fBody := fList elt
  let step := KTm.case (.var 0) nilVal consBr
  let v := KTm.inl .one (.prod elt (tyList elt)) .unit
  let cand := iterStepCand fBody sig v step bound
  let pCandEq := mkListIterNilCandEq elt sig nilVal consBr bound
  let pNormEq := mkCongClosed1 tyN1 .norm cand pCandEq
  let pCandLe := mkSubEqLe (.norm cand) (.norm nilVal) (.norm bound) pNormEq pNilValNormLeBound
  let pI1 := KProof.impE (.ax (.i1 fBody sig v step bound)) pCandLe
  mkEqTrans sig (.iter fBody sig (ktmNil elt) step bound) pI1 pCandEq

private def mkFireListIterCons (elt sig : Ty) (nilVal consBr : KTm)
    (fCur fShift : KTm → KTm → KTm) (c rest bound : KTm)
    (pFNormLeBound : KProof) : KProof :=
  let fBody := fList elt
  let step := KTm.case (.var 0) nilVal consBr
  let v := KTm.inr .one (.prod elt (tyList elt)) (.pair c rest)
  let cand := iterStepCand fBody sig v step bound
  let recTm := KTm.iter fBody sig rest step bound
  let pCandEq := mkListIterConsCandEq elt sig nilVal consBr fCur fShift c rest bound
  let pNormEq := mkCongClosed1 tyN1 .norm cand pCandEq
  let pCandLe := mkSubEqLe (.norm cand) (.norm (fCur c recTm)) (.norm bound) pNormEq pFNormLeBound
  let pI1 := KProof.impE (.ax (.i1 fBody sig v step bound)) pCandLe
  mkEqTrans sig (.iter fBody sig (ktmCons elt c rest) step bound) pI1 pCandEq

-- ============================================================================
-- Part 6: Section 1 — N1 Arithmetic & Order Lemmas (Isolated Top-Level `VLem`s)
-- ============================================================================

private def v_add_zero_r : VLem :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let pBase := KProof.ax (.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc := mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1)
    (.ax (.n1AddSucc k ktmZeroN1))
    (mkCongClosed1 tyN1 ktmSucc (.add k ktmZeroN1) (.hyp 0))
  mkVLem [] [tyN1] (.eq tyN1 (.add m ktmZeroN1) m)
    ((mkN1Ind m phi pBase pSucc).getD .topI) rfl

private def v_add_succ_r : VLem :=
  let m := KTm.var 0; let n := KTm.var 1; let nS := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc nS)) (ktmSucc (.add (.var 0) nS))
  let pBase := mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc n))
    (.ax (.n1AddZero (ktmSucc n)))
    (mkCongClosed1 tyN1 ktmSucc n (mkEqSym tyN1 (.add ktmZeroN1 n) (.ax (.n1AddZero n))))
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.add (ktmSucc k) (ktmSucc nS))
    [ .ax (.n1AddSucc k (ktmSucc nS))
    , mkCongClosed1 tyN1 ktmSucc (.add k (ktmSucc nS)) (.hyp 0)
    , mkCongClosed1 tyN1 ktmSucc (ktmSucc (.add k nS))
        (mkEqSym tyN1 (.add (ktmSucc k) nS) (.ax (.n1AddSucc k nS))) ]
  mkVLem [] [tyN1, tyN1] (.eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n)))
    ((mkN1Ind m phi pBase pSucc).getD .topI) rfl

private def v_add_comm : VLem :=
  let m := KTm.var 0; let n := KTm.var 1; let nS := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) nS) (.add nS (.var 0))
  let pBase := mkEqTrans tyN1 (.add ktmZeroN1 n)
    (.ax (.n1AddZero n))
    (mkEqSym tyN1 (.add n ktmZeroN1) (.lemma 0 [n]))
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.add (ktmSucc k) nS)
    [ .ax (.n1AddSucc k nS)
    , mkCongClosed1 tyN1 ktmSucc (.add k nS) (.hyp 0)
    , mkEqSym tyN1 (.add nS (ktmSucc k)) (.lemma 1 [nS, k]) ]
  mkVLem [v_add_zero_r, v_add_succ_r] [tyN1, tyN1] (.eq tyN1 (.add m n) (.add n m))
    ((mkN1Ind m phi pBase pSucc).getD .topI) rfl

private def v_add_assoc : VLem :=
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
  mkVLem [] [tyN1, tyN1, tyN1] (.eq tyN1 (.add (.add x y) z) (.add x (.add y z)))
    ((mkN1Ind x phi pBase pSucc).getD .topI) rfl

private def v_add_left_comm : VLem :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let prf := mkEqChain tyN1 (.add x (.add y z))
    [ mkEqSym tyN1 (.add (.add x y) z) (.lemma 0 [x, y, z])
    , mkCong tyN1 (.add (.var 0) (ktmShift z)) (.add x y) (.lemma 1 [x, y])
    , .lemma 0 [y, x, z] ]
  mkVLem [v_add_assoc, v_add_comm] [tyN1, tyN1, tyN1]
    (.eq tyN1 (.add x (.add y z)) (.add y (.add x z))) prf rfl

private def v_mul_zero_r : VLem :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1
  let pBase := KProof.ax (.n1MulZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc := mkEqChain tyN1 (.mul (ktmSucc k) ktmZeroN1)
    [ .ax (.n1MulSucc k ktmZeroN1)
    , .ax (.n1AddZero (.mul k ktmZeroN1))
    , .hyp 0 ]
  mkVLem [] [tyN1] (.eq tyN1 (.mul m ktmZeroN1) ktmZeroN1)
    ((mkN1Ind m phi pBase pSucc).getD .topI) rfl

private def v_mul_succ_r : VLem :=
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
  mkVLem [v_add_left_comm] [tyN1, tyN1] (.eq tyN1 (.mul m (ktmSucc n)) (.add m (.mul m n)))
    ((mkN1Ind m phi pBase pSucc).getD .topI) rfl

private def v_mul_comm : VLem :=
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
  mkVLem [v_mul_zero_r, v_mul_succ_r] [tyN1, tyN1] (.eq tyN1 (.mul m n) (.mul n m))
    ((mkN1Ind m phi pBase pSucc).getD .topI) rfl

private def v_mul_add_distr_r : VLem :=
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
  mkVLem [v_add_assoc] [tyN1, tyN1, tyN1]
    (.eq tyN1 (.mul (.add x y) z) (.add (.mul x z) (.mul y z)))
    ((mkN1Ind x phi pBase pSucc).getD .topI) rfl

private def v_mul_assoc : VLem :=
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
  mkVLem [v_mul_add_distr_r] [tyN1, tyN1, tyN1]
    (.eq tyN1 (.mul (.mul x y) z) (.mul x (.mul y z)))
    ((mkN1Ind x phi pBase pSucc).getD .topI) rfl

private def v_le_succ : VLem :=
  let x := KTm.var 0
  let s3r := KProof.ax (.s3R .one x x)
  let xRefl := (mkSubReflOfTy tyN1 x).getD .topI
  let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot xRefl)
  let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
  let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
  mkVLem [] [tyN1] (.sub tyN1 tyN1 x (ktmSucc x)) prf rfl

private def v_le_zero : VLem :=
  let n := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
  let k := KTm.var 0
  let pSucc := KProof.impE (.ax (.s5Trans ktmZeroN1 k (ktmSucc k)))
    (.andI (.hyp 0) (.lemma 0 [k]))
  mkVLem [v_le_succ] [tyN1] (.sub tyN1 tyN1 ktmZeroN1 n)
    ((mkN1Ind n phi pBase pSucc).getD .topI) rfl

private def v_le_trans : VLem :=
  let x := KTm.var 0; let y := KTm.var 1; let z := KTm.var 2
  let prf := KProof.impI (.sub tyN1 tyN1 x y)
    (.impI (.sub tyN1 tyN1 y z)
      (.impE (.ax (.s5Trans x y z)) (.andI (.hyp 1) (.hyp 0))))
  mkVLem [] [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 x y) (.imp (.sub tyN1 tyN1 y z) (.sub tyN1 tyN1 x z))) prf rfl

private def v_succ_le_mono_swap : VLem :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 0))
    (.sub tyN1 tyN1 (ktmSucc (.var 2)) (ktmSucc (.var 0)))
  let pBase : KProof :=
    let m0 := KTm.var 1
    let s4 := KProof.ax (.s4 fN1 m0 (.inl .one tyN1 .unit))
    let hMSubInlOr := KProof.impE (.andE1 s4) (.hyp 0)
    let refl0 := (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1)).getD .topI
    let eqCase := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1))
      (mkEqSym tyN1 m0 (.hyp 0)) refl0
    let hS3L := KProof.ax (.s3L tyN1 m0 .unit)
    let hS1 := KProof.ax (.s1 m0)
    let goalBase := KFm.sub tyN1 tyN1 (ktmSucc m0) (ktmSucc ktmZeroN1)
    let hBotOrSub1 := KProof.impE (.andE1 hS3L) (.hyp 0)
    let br1 := KProof.botE goalBase (.hyp 0)
    let br2 := KProof.botE goalBase (KProof.impE (.andE1 hS1) (.hyp 0))
    .impI (.sub tyN1 tyN1 m0 ktmZeroN1) (.orE hMSubInlOr eqCase (.orE hBotOrSub1 br1 br2))
  let pSucc : KProof :=
    let k := KTm.var 0; let mS := KTm.var 2
    let goalS := KFm.sub tyN1 tyN1 (ktmSucc mS) (ktmSucc (ktmSucc k))
    let s4 := KProof.ax (.s4 fN1 mS (.inr .one tyN1 k))
    let hOr := KProof.impE (.andE1 s4) (.hyp 0)
    let reflSucc := (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc k))).getD .topI
    let brEq := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k))))
      (mkEqSym tyN1 mS (.hyp 0)) reflSucc
    let s3r := KProof.ax (.s3R .one mS k)
    let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0)
    let brBot := KProof.botE goalS (.hyp 0)
    let brSub := KProof.impE (.ax (.s5Trans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))))
      (.andI (.impE (.hyp 3) (.hyp 0)) (.lemma 0 [ktmSucc k]))
    .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq (.orE hOr2 brBot brSub))
  mkVLem [v_le_succ] [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0))))
    ((mkN1Ind (.var 0) phi pBase pSucc).getD .topI) rfl

private def v_succ_le_mono : VLem :=
  mkVLem [v_succ_le_mono_swap] [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))))
    (.lemma 0 [.var 1, .var 0]) rfl

private def v_le_add_l : VLem :=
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
  mkVLem [v_le_trans, v_le_succ] [tyN1, tyN1] (.sub tyN1 tyN1 y (.add x y))
    ((mkN1Ind x phi pBase pSucc).getD .topI) rfl

private def v_le_add_r : VLem :=
  let x := KTm.var 0; let y := KTm.var 1
  mkVLem [v_le_add_l, v_add_comm] [tyN1, tyN1] (.sub tyN1 tyN1 x (.add x y))
    (mkLeEqSub x (.add y x) (.add x y) (.lemma 0 [y, x]) (.lemma 1 [y, x])) rfl

private def v_add_le_mono_r : VLem :=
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
  mkVLem [v_succ_le_mono] [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 y z) (.sub tyN1 tyN1 (.add x y) (.add x z)))
    ((mkN1Ind x phi pBase pSucc).getD .topI) rfl

private def v_add_le_mono : VLem :=
  let x1 := KTm.var 0; let x2 := KTm.var 1; let y1 := KTm.var 2; let y2 := KTm.var 3
  let body :=
    let h1 := KProof.impE (.lemma 1 [x1, y1, y2]) (.hyp 0)
    let h2raw := KProof.impE (.lemma 1 [y2, x1, x2]) (.hyp 1)
    let h2 := mkSubEqLe (.add x1 y2) (.add y2 x1) (.add x2 y2)
      (.lemma 2 [x1, y2])
      (mkLeEqSub (.add y2 x1) (.add y2 x2) (.add x2 y2) h2raw (.lemma 2 [y2, x2]))
    mkLeTransI 0 (.add x1 y1) (.add x1 y2) (.add x2 y2) h1 h2
  mkVLem [v_le_trans, v_add_le_mono_r, v_add_comm] [tyN1, tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 x1 x2) (.imp (.sub tyN1 tyN1 y1 y2) (.sub tyN1 tyN1 (.add x1 y1) (.add x2 y2))))
    (.impI (.sub tyN1 tyN1 x1 x2) (.impI (.sub tyN1 tyN1 y1 y2) body)) rfl

private def v_mul_le_mono_l : VLem :=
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
  mkVLem [v_le_zero, v_add_le_mono] [tyN1, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 x y) (.sub tyN1 tyN1 (.mul c x) (.mul c y)))
    ((mkN1Ind c phi pBase pSucc).getD .topI) rfl

private def v_succ_ne_zero : VLem :=
  let n := KTm.var 0
  let outTy := Ty.sum .one tyN1
  let pOut := mkCong outTy (.out (.var 0)) (ktmSucc n) (.hyp 0)
  let pChain := mkEqChain outTy (.inl .one tyN1 .unit)
    [ mkEqSym outTy (.out ktmZeroN1) (.ax (.d4Beta fN1 (.inl .one tyN1 .unit)))
    , mkEqSym outTy (.out (ktmSucc n)) pOut
    , .ax (.d4Beta fN1 (.inr .one tyN1 n)) ]
  let pBot := KProof.impE (.ax (.d3Disj .unit n)) pChain
  mkVLem [] [tyN1] (kfmNot (.eq tyN1 (ktmSucc n) ktmZeroN1))
    (.impI (.eq tyN1 (ktmSucc n) ktmZeroN1) pBot) rfl

private def v_n_le_norm : VLem :=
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
  mkVLem [v_le_trans, v_le_zero, v_le_succ, v_succ_le_mono] [tyN1] (.sub tyN1 tyN1 n (.norm n))
    ((mkN1Ind n phi pBase pSucc).getD .topI) rfl

-- ============================================================================
-- Part 7: Section 2 — Structural Norm Lemmas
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

private def v_norm_zero_eq_3 : VLem :=
  mkVLem [] [] (.eq tyN1 (.norm ktmZeroN1) (ktmNat 3)) (mkNormInInlUnitEq3 fN1 tyN1) rfl

private def v_norm_nil_two : VLem :=
  mkVLem [] [] (.eq tyN1 (.norm (ktmNil tyTwo)) (ktmNat 3))
    (mkNormInInlUnitEq3 (fList tyTwo) (.prod tyTwo tyW2)) rfl

private def v_norm_nil_con : VLem :=
  mkVLem [] [] (.eq tyN1 (.norm (ktmNil tyCon2_4)) (ktmNat 3))
    (mkNormInInlUnitEq3 (fList tyCon2_4) (.prod tyCon2_4 tyCSP2_4)) rfl

private def v_three_le_norm_n1 : VLem :=
  let n := KTm.var 0
  let pMono := KProof.impE (.ax (.s5NormMono ktmZeroN1 n)) (.lemma 0 [n])
  mkVLem [v_le_zero, v_norm_zero_eq_3] [tyN1] (.sub tyN1 tyN1 (ktmNat 3) (.norm n))
    (mkRwLeL (.norm ktmZeroN1) (.norm n) (.lemma 1 []) pMono) rfl

private def v_norm_ff_eq_2 : VLem :=
  mkVLem [] [] (.eq tyN1 (.norm ktmFF) (ktmNat 2))
    (mkEqTrans tyN1 (.norm ktmFF) (.ax (.n2Inl .one .unit))
      (mkCongClosed1 tyN1 ktmSucc (.norm .unit) (.ax .n2Unit))) rfl

private def v_norm_tt_eq_2 : VLem :=
  mkVLem [] [] (.eq tyN1 (.norm ktmTT) (ktmNat 2))
    (mkEqTrans tyN1 (.norm ktmTT) (.ax (.n2Inr .one .unit))
      (mkCongClosed1 tyN1 ktmSucc (.norm .unit) (.ax .n2Unit))) rfl

private def v_norm_two_eq_2 : VLem :=
  let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
  mkVLem [v_norm_ff_eq_2, v_norm_tt_eq_2] [tyTwo] (.eq tyN1 (.norm (.var 0)) (ktmNat 2))
    (mkTwoCases (.var 0) motive (.lemma 0 []) (.lemma 1 [])) rfl

private def v_norm_two_le_tt : VLem :=
  let pLeTT := mkSubEqLe (.norm (.var 0)) (ktmNat 2) (.norm ktmTT)
    (.lemma 0 [.var 0])
    (mkLeEqSub (ktmNat 2) (ktmNat 2) (.norm ktmTT)
      ((mkSubReflOfTy tyN1 (ktmNat 2)).getD .topI)
      (mkEqSym tyN1 (.norm ktmTT) (.lemma 1 [])))
  mkVLem [v_norm_two_eq_2, v_norm_tt_eq_2] [tyTwo]
    (.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT)) pLeTT rfl

private def v_norm_cons_w2 : VLem :=
  let bit := KTm.var 0; let r := KTm.var 1
  let p1 := mkNormConsEq tyTwo bit r
  let pBit := mkCong tyN1 (ktmAddConst 3 (.add (.var 0) (ktmShift (.norm r))))
    (.norm bit) (.lemma 0 [bit])
  let p2Plus := mkCongClosed1 tyN1 (ktmAddConst 3) (.add (ktmNat 2) (.norm r))
    (mkNatPlusTmEq 2 (.norm r))
  let p5Plus := mkEqSym tyN1 (.add (ktmNat 5) (.norm r)) (mkNatPlusTmEq 5 (.norm r))
  mkVLem [v_norm_two_eq_2] [tyTwo, tyW2]
    (.eq tyN1 (.norm (ktmCons tyTwo bit r)) (.add (ktmNat 5) (.norm r)))
    (mkEqChain tyN1 (.norm (ktmCons tyTwo bit r)) [p1, pBit, p2Plus, p5Plus]) rfl

private def v_norm_rest_le_cons_w2 : VLem :=
  let bit := KTm.var 0; let r := KTm.var 1
  mkVLem [v_le_add_l, v_norm_cons_w2] [tyTwo, tyW2]
    (.sub tyN1 tyN1 (.norm r) (.norm (ktmCons tyTwo bit r)))
    (mkLeEqSub (.norm r) (.add (ktmNat 5) (.norm r)) (.norm (ktmCons tyTwo bit r))
      (.lemma 0 [ktmNat 5, .norm r])
      (mkEqSym tyN1 (.norm (ktmCons tyTwo bit r)) (.lemma 1 [bit, r]))) rfl

private def v_norm_succ_le_cons_w2 : VLem :=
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
  mkVLem [v_le_trans, v_le_succ, v_add_le_mono, v_norm_cons_w2] [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm acc) (.norm r))
          (.sub tyN1 tyN1 (.norm (ktmSucc acc)) (.norm (ktmCons tyTwo bit r))))
    (.impI (.sub tyN1 tyN1 (.norm acc) (.norm r)) pBody) rfl

private def v_norm_case_le_cons_w2 : VLem :=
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
  mkVLem [v_le_trans, v_norm_succ_le_cons_w2, v_norm_rest_le_cons_w2] [tyN1, tyTwo, tyW2] goal
    (mkTwoCases bit motive pFF pTT) rfl

private def v_ge13_norm_con : VLem :=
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
  mkVLem [v_three_le_norm_n1, v_norm_two_eq_2, v_add_le_mono, v_succ_le_mono]
    [tyCon2_4] (.sub tyN1 tyN1 (ktmNat 13) (.norm c)) p13Le rfl

private def v_ge16_norm_cons_con : VLem :=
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
  mkVLem [v_ge13_norm_con, v_succ_le_mono, v_add_le_mono] [tyCon2_4, tyCSP2_4]
    (.sub tyN1 tyN1 (.add (ktmNat 16) nr) (.norm (ktmCons tyCon2_4 c rest)))
    (mkLeEqSub (.add (ktmNat 16) nr) (.add (ktmAddConst 3 nc) nr) (.norm (ktmCons tyCon2_4 c rest)) pAdd pShiftSucc3) rfl

private def v_norm_rest_le_cons_con : VLem :=
  let c := KTm.var 0; let rest := KTm.var 1; let nr := KTm.norm rest
  mkVLem [v_le_trans, v_le_add_l, v_ge16_norm_cons_con] [tyCon2_4, tyCSP2_4]
    (.sub tyN1 tyN1 nr (.norm (ktmCons tyCon2_4 c rest)))
    (mkLeTransI 0 nr (.add (ktmNat 16) nr) (.norm (ktmCons tyCon2_4 c rest))
      (.lemma 1 [ktmNat 16, nr]) (.lemma 2 [c, rest])) rfl

private def v_norm_rest2_le_2cons_con : VLem :=
  let c := KTm.var 0; let rest := KTm.var 1
  let nr := KTm.norm rest; let nc := KTm.norm (ktmCons tyCon2_4 c rest)
  let p1 := KProof.lemma 0 [c, rest]
  mkVLem [v_norm_rest_le_cons_con, v_add_le_mono] [tyCon2_4, tyCSP2_4]
    (.sub tyN1 tyN1 (.add nr nr) (.add nc nc))
    (.impE (.impE (.lemma 1 [nr, nc, nr, nc]) p1) p1) rfl

private def v_norm_cons1_le_cons_con : VLem :=
  let bit := KTm.var 0; let recW := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
  let p5Le16 := mkLeAddConstI 0 1 (ktmNat 5) 11
  let p5Add := KProof.impE (.impE (.lemma 2 [ktmNat 5, ktmNat 16, .norm recW, .norm rest]) p5Le16) (.hyp 0)
  let p1 := mkSubEqLe (.norm (ktmCons tyTwo bit recW)) (.add (ktmNat 5) (.norm recW)) (.add (ktmNat 16) (.norm rest))
    (.lemma 3 [bit, recW]) p5Add
  let p2 := mkLeTransI 0 (.norm (ktmCons tyTwo bit recW)) (.add (ktmNat 16) (.norm rest)) (.norm (ktmCons tyCon2_4 c rest))
    p1 (.lemma 4 [c, rest])
  mkVLem [v_le_trans, v_le_succ, v_add_le_mono, v_norm_cons_w2, v_ge16_norm_cons_con]
    [tyTwo, tyW2, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm recW) (.norm rest))
          (.sub tyN1 tyN1 (.norm (ktmCons tyTwo bit recW)) (.norm (ktmCons tyCon2_4 c rest))))
    (.impI (.sub tyN1 tyN1 (.norm recW) (.norm rest)) p2) rfl

private def v_norm_cons6_w2 : VLem :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
  let w6 := ktmCons tyTwo b6 w; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3; let w1 := ktmCons tyTwo b1 w2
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
  mkVLem [v_norm_cons_w2, v_add_assoc] [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2]
    (.eq tyN1 (.norm w1) (.add (ktmNat 30) (.norm w))) p1 rfl

private def v_norm_cons6_le_2cons_con : VLem :=
  let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
  let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5
  let recW := KTm.var 6; let c := KTm.var 7; let rest := KTm.var 8
  let nr := KTm.norm rest
  let nCons := KTm.norm (ktmCons tyCon2_4 c rest)
  let w1 := ktmCons tyTwo b1 (ktmCons tyTwo b2 (ktmCons tyTwo b3 (ktmCons tyTwo b4 (ktmCons tyTwo b5 (ktmCons tyTwo b6 recW)))))
  let t16r := KTm.add (ktmNat 16) nr
  let pRearr := mkEqChain tyN1 (.add t16r t16r)
    [ .lemma 2 [ktmNat 16, nr, t16r]
    , mkCong tyN1 (.add (ktmNat 16) (.var 0)) (.add nr t16r)
        (.lemma 3 [nr, ktmNat 16, nr])
    , mkEqSym tyN1 (.add (.add (ktmNat 16) (ktmNat 16)) (.add nr nr))
        (.lemma 2 [ktmNat 16, ktmNat 16, .add nr nr])
    , mkCong tyN1 (.add (.var 0) (ktmShift (.add nr nr))) (.add (ktmNat 16) (ktmNat 16))
        (mkNatPlusTmEq 16 (ktmNat 16)) ]
  let p16 := KProof.lemma 5 [c, rest]
  let p32Le2Cons := mkRwLeL (.add t16r t16r) (.add nCons nCons) pRearr
    (.impE (.impE (.lemma 4 [t16r, nCons, t16r, nCons]) p16) p16)
  let p30Le32 := mkLeAddConstI 0 1 (ktmNat 30) 2
  let p30Add := KProof.impE (.impE (.lemma 4 [ktmNat 30, ktmNat 32, .norm recW, .add nr nr]) p30Le32) (.hyp 0)
  let pW1Le32 := mkSubEqLe (.norm w1) (.add (ktmNat 30) (.norm recW)) (.add (ktmNat 32) (.add nr nr))
    (.lemma 6 [b1, b2, b3, b4, b5, b6, recW]) p30Add
  let pDone := mkLeTransI 0 (.norm w1) (.add (ktmNat 32) (.add nr nr)) (.add nCons nCons) pW1Le32 p32Le2Cons
  mkVLem [v_le_trans, v_le_succ, v_add_assoc, v_add_left_comm, v_add_le_mono, v_ge16_norm_cons_con, v_norm_cons6_w2]
    [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm recW) (.add nr nr))
          (.sub tyN1 tyN1 (.norm w1) (.add nCons nCons)))
    (.impI (.sub tyN1 tyN1 (.norm recW) (.add nr nr)) pDone) rfl

-- ============================================================================
-- Part 8: Section 3 — Unfolding Equations for All 6 Recursive Functions
-- ============================================================================

-- 0-param bounded list iterator proof generators (`w2_len`, `count_ff`)
-- deps for AtNil: [0: nilValNorm3, 1: three_le_norm_n1]
private def mkIter0AtNilPrf (elt sig : Ty) (nilVal consBr : KTm) : KProof :=
  let cap := KTm.var 0
  let pNilLe := mkSubEqLe (.norm nilVal) (ktmNat 3) (.norm cap) (.lemma 0 []) (.lemma 1 [cap])
  mkFireListIterNil elt sig nilVal consBr cap pNilLe

-- deps for AtBnd: [0: le_trans, 1: n_le_norm, 2: nilValNorm3, 3: norm_nil_two, 4: at_nil, 5: rest_le_cons, 6: step_le]
private def mkIter0AtBndPrf (elt sig : Ty) (nilVal consBr : KTm) (fOp : KTm → KTm → KTm) : KProof :=
  let fBody := fList elt; let listTy := tyList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterAt (cap xs : KTm) : KTm := .iter fBody sig xs step cap
  let v := KTm.var 0; let cap := KTm.var 1
  let goal := KFm.imp (.sub tyN1 tyN1 (.norm v) cap) (.sub tyN1 tyN1 (.norm (iterAt cap v)) (.norm v))
  let phi := abstractVar 0 goal
  let pNilNorm := mkEqChain tyN1 (.norm (iterAt cap (ktmNil elt)))
    [ mkCongClosed1 tyN1 .norm (iterAt cap (ktmNil elt)) (.lemma 4 [cap])
    , .lemma 2 []
    , mkEqSym tyN1 (.norm (ktmNil elt)) (.lemma 3 []) ]
  let pNil := KProof.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap)
    (mkSubEqLe (.norm (iterAt cap (ktmNil elt))) (.norm (ktmNil elt)) (.norm (ktmNil elt))
      pNilNorm ((mkSubReflOfTy tyN1 (.norm (ktmNil elt))).getD .topI))
  let rest := KTm.var 0; let h := KTm.var 1; let capC := KTm.var 3
  let consHR := ktmCons elt h rest
  let recTm := iterAt capC rest
  let pRestLeCap := mkLeTransI 0 (.norm rest) (.norm consHR) capC (.lemma 5 [h, rest]) (.hyp 0)
  let pIH := KProof.impE (.hyp 1) pRestLeCap
  let pStepLe := KProof.impE (.lemma 6 [recTm, h, rest]) pIH
  let pFLeCap := mkLeTransI 0 (.norm (fOp h recTm)) (.norm consHR) (.norm capC)
    pStepLe (mkLeTransI 0 (.norm consHR) capC (.norm capC) (.hyp 0) (.lemma 1 [capC]))
  let pUnfold := mkFireListIterCons elt sig nilVal consBr fOp fOp h rest capC pFLeCap
  let pCons := KProof.impI (.sub tyN1 tyN1 (.norm consHR) capC)
    (mkSubEqLe (.norm (iterAt capC consHR)) (.norm (fOp h recTm)) (.norm consHR)
      (mkCongClosed1 tyN1 .norm (iterAt capC consHR) pUnfold) pStepLe)
  (mkListInd elt v phi pNil pCons).getD .topI

-- deps for AtCons: [0: le_trans, 1: n_le_norm, 2: at_bnd, 3: rest_le_cons, 4: step_le]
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
  let pUnfold := mkFireListIterCons elt sig nilVal consBr fOp fOp h rest cap pFLeCap
  .impI (.sub tyN1 tyN1 (.norm consHR) cap) pUnfold

-- deps for AtInv: [0: le_trans, 1: at_nil, 2: at_cons, 3: rest_le_cons]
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
  (mkListInd elt v phi pNil pCons).getD .topI

-- deps for Cons: [0: at_cons, 1: at_inv, 2: rest_le_cons]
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

private def v_w2_len_at_nil : VLem :=
  mkVLem [v_norm_zero_eq_3, v_three_le_norm_n1] [tyN1]
    (.eq tyN1 (_w2LenAt (.var 0) (ktmNil tyTwo)) ktmZeroN1)
    (mkIter0AtNilPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr) rfl

private def v_w2_len_at_bnd : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_norm_zero_eq_3, v_norm_nil_two, v_w2_len_at_nil, v_norm_rest_le_cons_w2, v_norm_succ_le_cons_w2]
    [tyW2, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (_w2LenAt (.var 1) (.var 0))) (.norm (.var 0))))
    (mkIter0AtBndPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len) rfl

private def v_w2_len_at_cons : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_w2_len_at_bnd, v_norm_rest_le_cons_w2, v_norm_succ_le_cons_w2]
    [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (_w2LenAt (.var 0) (ktmCons tyTwo (.var 1) (.var 2))) (ktmSucc (_w2LenAt (.var 0) (.var 2)))))
    (mkIter0AtConsPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len) rfl

private def v_w2_len_at_inv : VLem :=
  mkVLem [v_le_trans, v_w2_len_at_nil, v_w2_len_at_cons, v_norm_rest_le_cons_w2]
    [tyW2, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (_w2LenAt (.var 1) (.var 0)) (_w2LenAt (.var 2) (.var 0)))))
    (mkIter0AtInvPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len) rfl

private def v_w2_len_nil : VLem :=
  mkVLem [v_w2_len_at_nil] []
    (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)
    (.lemma 0 [.norm (ktmNil tyTwo)]) rfl

private def v_w2_len_cons : VLem :=
  mkVLem [v_w2_len_at_cons, v_w2_len_at_inv, v_norm_rest_le_cons_w2] [tyTwo, tyW2]
    (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))
    (mkIter0ConsPrf tyTwo tyN1 ktmZeroN1 _w2LenConsBr _fW2Len) rfl

-- 2. count_ff unfolding lemmas
private def _countFFConsBr : KTm := .case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1))
private def _fCountFF (h recN : KTm) : KTm := .case h (ktmSucc (ktmShift recN)) (ktmShift recN)

private def v_count_ff_at_nil : VLem :=
  mkVLem [v_norm_zero_eq_3, v_three_le_norm_n1] [tyN1]
    (.eq tyN1 (_countFFAt (.var 0) (ktmNil tyTwo)) ktmZeroN1)
    (mkIter0AtNilPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr) rfl

private def v_count_ff_at_bnd : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_norm_zero_eq_3, v_norm_nil_two, v_count_ff_at_nil, v_norm_rest_le_cons_w2, v_norm_case_le_cons_w2]
    [tyW2, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (_countFFAt (.var 1) (.var 0))) (.norm (.var 0))))
    (mkIter0AtBndPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF) rfl

private def v_count_ff_at_cons : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_count_ff_at_bnd, v_norm_rest_le_cons_w2, v_norm_case_le_cons_w2]
    [tyN1, tyTwo, tyW2]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyTwo (.var 1) (.var 2))) (.var 0))
          (.eq tyN1 (_countFFAt (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
            (_fCountFF (.var 1) (_countFFAt (.var 0) (.var 2)))))
    (mkIter0AtConsPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF) rfl

private def v_count_ff_at_inv : VLem :=
  mkVLem [v_le_trans, v_count_ff_at_nil, v_count_ff_at_cons, v_norm_rest_le_cons_w2]
    [tyW2, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyN1 (_countFFAt (.var 1) (.var 0)) (_countFFAt (.var 2) (.var 0)))))
    (mkIter0AtInvPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF) rfl

private def v_count_ff_nil : VLem :=
  mkVLem [v_count_ff_at_nil] []
    (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1)
    (.lemma 0 [.norm (ktmNil tyTwo)]) rfl

private def v_count_ff_cons : VLem :=
  mkVLem [v_count_ff_at_cons, v_count_ff_at_inv, v_norm_rest_le_cons_w2] [tyTwo, tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
      (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1)))))
    (mkIter0ConsPrf tyTwo tyN1 ktmZeroN1 _countFFConsBr _fCountFF) rfl

-- 1-param bounded list iterator proof generators (`eval_2csp4`, `eval_2csp4_dec`, `alpha_red`)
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
  ktmCons tyTwo (_chkBLR0I p c)
    (ktmCons tyTwo (_chkBLR1I p c)
      (ktmCons tyTwo (_chkBLR0J p c)
        (ktmCons tyTwo (_chkBLR1J p c)
          (ktmCons tyTwo (_chkXorE1 p c)
            (ktmCons tyTwo (_chkXorE12 p c)
              recW)))))

private def _fWHConsistent (u p c recB : KTm) : KTm :=
  _band
    (_band (_wh4Eq (_wh4Nth p (.fst (.fst c)))
                   (_whEncode (_sym4Nth u (.fst (.fst c)))))
           (_wh4Eq (_wh4Nth p (.snd (.fst c)))
                   (_whEncode (_sym4Nth u (.snd (.fst c))))))
    recB

-- deps for Iter1AtNil: [0: norm_nil_two, 1: three_le_norm_n1]
private def mkIter1AtNilPrf (consBrOfParam2 : KTm → KTm) : KProof :=
  let cap := KTm.var 0; let param := KTm.var 1
  let nilVal := ktmNil tyTwo
  let pNilLe := mkSubEqLe (.norm nilVal) (ktmNat 3) (.norm cap) (.lemma 0 []) (.lemma 1 [cap])
  mkFireListIterNil tyCon2_4 tyW2 nilVal (consBrOfParam2 (ktmShift (ktmShift param))) cap pNilLe

-- deps for Iter1AtBnd: [0: le_trans, 1: n_le_norm, 2: norm_nil_two, 3: norm_nil_con, 4: at_nil, 5: rest_scale_le, ...]
private def mkIter1AtBndPrf (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
    (scaleNorm : KTm → KTm) (pNilScale : KProof)
    (mkStepLe : KTm → KTm → KTm → KTm → KProof → KProof) : KProof :=
  let elt := tyCon2_4; let sig := tyW2; let fBody := fList elt; let nilVal := ktmNil tyTwo
  let iterAt (cap param phi : KTm) : KTm :=
    .iter fBody sig phi (.case (.var 0) nilVal (consBrOfParam2 (ktmShift (ktmShift param)))) cap
  let v := KTm.var 0; let cap := KTm.var 1; let param := KTm.var 2
  let goal := KFm.imp (.sub tyN1 tyN1 (scaleNorm v) cap)
    (.sub tyN1 tyN1 (.norm (iterAt cap param v)) (scaleNorm v))
  let phi := abstractVar 0 goal
  let pNilNorm := mkEqChain tyN1 (.norm (iterAt cap param (ktmNil elt)))
    [ mkCongClosed1 tyN1 .norm (iterAt cap param (ktmNil elt)) (.lemma 4 [cap, param])
    , .lemma 2 []
    , mkEqSym tyN1 (.norm (ktmNil elt)) (.lemma 3 []) ]
  let pNil := KProof.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap)
    (mkSubEqLe (.norm (iterAt cap param (ktmNil elt))) (.norm (ktmNil elt)) (scaleNorm (ktmNil elt))
      pNilNorm pNilScale)
  let rest := KTm.var 0; let c := KTm.var 1; let capC := KTm.var 3; let paramC := KTm.var 4
  let consCR := ktmCons elt c rest; let recTm := iterAt capC paramC rest
  let pRestLeCap := mkLeTransI 0 (scaleNorm rest) (scaleNorm consCR) capC (.lemma 5 [c, rest]) (.hyp 0)
  let pIH := KProof.impE (.hyp 1) pRestLeCap
  let pStepLe := mkStepLe paramC recTm c rest pIH
  let pFLeCap := mkLeTransI 0 (.norm (fOp paramC c recTm)) (scaleNorm consCR) (.norm capC)
    pStepLe (mkLeTransI 0 (scaleNorm consCR) capC (.norm capC) (.hyp 0) (.lemma 1 [capC]))
  let pUnfold := mkFireListIterCons elt sig nilVal (consBrOfParam2 (ktmShift (ktmShift paramC)))
    (fOp paramC) (fOp (ktmShift paramC)) c rest capC pFLeCap
  let pCons := KProof.impI (.sub tyN1 tyN1 (scaleNorm consCR) capC)
    (mkSubEqLe (.norm (iterAt capC paramC consCR)) (.norm (fOp paramC c recTm)) (scaleNorm consCR)
      (mkCongClosed1 tyN1 .norm (iterAt capC paramC consCR) pUnfold) pStepLe)
  (mkListInd elt v phi pNil pCons).getD .topI

-- deps for Iter1AtCons: [0: le_trans, 1: n_le_norm, 2: at_bnd, 3: rest_scale_le, ...]
private def mkIter1AtConsPrf (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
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
  let pUnfold := mkFireListIterCons elt sig nilVal (consBrOfParam2 (ktmShift (ktmShift param)))
    (fOp param) (fOp (ktmShift param)) c rest cap pFLeCap
  .impI (.sub tyN1 tyN1 (scaleNorm consCR) cap) pUnfold

-- deps for Iter1AtInv: [0: le_trans, 1: at_nil, 2: at_cons, 3: rest_scale_le]
private def mkIter1AtInvPrf (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
    (scaleNorm : KTm → KTm) : KProof :=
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
  let pCongF := mkCong sig (fOp (ktmShift pC) (ktmShift c) (.var 0)) (iterAt c1 pC rest) pIH
  let pCons := KProof.impI (.sub tyN1 tyN1 (scaleNorm consCR) c1)
    (.impI (.sub tyN1 tyN1 (scaleNorm consCR) c2)
      (mkEqChain sig (iterAt c1 pC consCR) [pU1, pCongF, mkEqSym sig (iterAt c2 pC consCR) pU2]))
  (mkListInd elt v phi pNil pCons).getD .topI

-- deps for Iter1Cons: [0: at_cons, 1: at_inv, 2: rest_scale_le]
private def mkIter1ConsPrf (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
    (scaleNorm : KTm → KTm) : KProof :=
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
  let pCongF := mkCong sig (fOp (ktmShift param) (ktmShift c) (.var 0)) (iterAt (scaleNorm consCR) param rest) pInv
  mkEqTrans sig (iterAt (scaleNorm consCR) param consCR) pU pCongF

-- 3. eval_2csp4 unfolding lemmas
private def _eval2ConsBr (u2 : KTm) : KTm := _fEval2CSP4 u2 (.fst (.var 0)) (.snd (.var 0))

private def v_eval_2csp4_at_nil : VLem :=
  mkVLem [v_norm_nil_two, v_three_le_norm_n1] [tyN1, tyAssign4]
    (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo))
    (mkIter1AtNilPrf _eval2ConsBr) rfl

private def v_eval_2csp4_at_bnd : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_norm_nil_two, v_norm_nil_con, v_eval_2csp4_at_nil, v_norm_rest_le_cons_con, v_norm_cons1_le_cons_con]
    [tyCSP2_4, tyN1, tyAssign4]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (eval_2csp4_at (.var 1) (.var 2) (.var 0))) (.norm (.var 0))))
    (mkIter1AtBndPrf _eval2ConsBr _fEval2CSP4 .norm
      ((mkSubReflOfTy tyN1 (.norm (ktmNil tyCon2_4))).getD .topI)
      (fun u recW c rest pIH =>
        let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
        .impE (.lemma 6 [bit, recW, c, rest]) pIH)) rfl

private def v_eval_2csp4_at_cons : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_eval_2csp4_at_bnd, v_norm_rest_le_cons_con, v_norm_cons1_le_cons_con]
    [tyN1, tyAssign4, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fEval2CSP4 (.var 1) (.var 2) (eval_2csp4_at (.var 0) (.var 1) (.var 3)))))
    (mkIter1AtConsPrf _eval2ConsBr _fEval2CSP4 .norm
      (fun u recW c rest pIH =>
        let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
        .impE (.lemma 4 [bit, recW, c, rest]) pIH)) rfl

private def v_eval_2csp4_at_inv : VLem :=
  mkVLem [v_le_trans, v_eval_2csp4_at_nil, v_eval_2csp4_at_cons, v_norm_rest_le_cons_con]
    [tyCSP2_4, tyN1, tyN1, tyAssign4]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyW2 (eval_2csp4_at (.var 1) (.var 3) (.var 0)) (eval_2csp4_at (.var 2) (.var 3) (.var 0)))))
    (mkIter1AtInvPrf _eval2ConsBr _fEval2CSP4 .norm) rfl

private def v_eval_2csp4_nil : VLem :=
  mkVLem [v_eval_2csp4_at_nil] [tyAssign4]
    (.eq tyW2 (eval_2csp4 (.var 0) (ktmNil tyCon2_4)) (ktmNil tyTwo))
    (.lemma 0 [.norm (ktmNil tyCon2_4), .var 0]) rfl

private def v_eval_2csp4_cons : VLem :=
  mkVLem [v_eval_2csp4_at_cons, v_eval_2csp4_at_inv, v_norm_rest_le_cons_con]
    [tyAssign4, tyCon2_4, tyCSP2_4]
    (.eq tyW2 (eval_2csp4 (.var 0) (ktmCons tyCon2_4 (.var 1) (.var 2)))
      (_fEval2CSP4 (.var 0) (.var 1) (eval_2csp4 (.var 0) (.var 2))))
    (mkIter1ConsPrf _eval2ConsBr _fEval2CSP4 .norm) rfl

-- 4. eval_2csp4_dec unfolding lemmas
private def _eval2DecConsBr (p2 : KTm) : KTm := _fEval2CSP4Dec p2 (.fst (.var 0)) (.snd (.var 0))

private def v_eval_2csp4_dec_at_nil : VLem :=
  mkVLem [v_norm_nil_two, v_three_le_norm_n1] [tyN1, tyProofWH]
    (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo))
    (mkIter1AtNilPrf _eval2DecConsBr) rfl

private def v_eval_2csp4_dec_at_bnd : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_norm_nil_two, v_norm_nil_con, v_eval_2csp4_dec_at_nil, v_norm_rest_le_cons_con, v_norm_cons1_le_cons_con]
    [tyCSP2_4, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (eval_2csp4_dec_at (.var 1) (.var 2) (.var 0))) (.norm (.var 0))))
    (mkIter1AtBndPrf _eval2DecConsBr _fEval2CSP4Dec .norm
      ((mkSubReflOfTy tyN1 (.norm (ktmNil tyCon2_4))).getD .topI)
      (fun p recW c rest pIH =>
        let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                   (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
        .impE (.lemma 6 [bit, recW, c, rest]) pIH)) rfl

private def v_eval_2csp4_dec_at_cons : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_eval_2csp4_dec_at_bnd, v_norm_rest_le_cons_con, v_norm_cons1_le_cons_con]
    [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fEval2CSP4Dec (.var 1) (.var 2) (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3)))))
    (mkIter1AtConsPrf _eval2DecConsBr _fEval2CSP4Dec .norm
      (fun p recW c rest pIH =>
        let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                   (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
        .impE (.lemma 4 [bit, recW, c, rest]) pIH)) rfl

private def v_eval_2csp4_dec_at_inv : VLem :=
  mkVLem [v_le_trans, v_eval_2csp4_dec_at_nil, v_eval_2csp4_dec_at_cons, v_norm_rest_le_cons_con]
    [tyCSP2_4, tyN1, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.var 2))
            (.eq tyW2 (eval_2csp4_dec_at (.var 1) (.var 3) (.var 0)) (eval_2csp4_dec_at (.var 2) (.var 3) (.var 0)))))
    (mkIter1AtInvPrf _eval2DecConsBr _fEval2CSP4Dec .norm) rfl

private def v_eval_2csp4_dec_nil : VLem :=
  mkVLem [v_eval_2csp4_dec_at_nil] [tyProofWH]
    (.eq tyW2 (eval_2csp4_dec (.var 0) (ktmNil tyCon2_4)) (ktmNil tyTwo))
    (.lemma 0 [.norm (ktmNil tyCon2_4), .var 0]) rfl

private def v_eval_2csp4_dec_cons : VLem :=
  mkVLem [v_eval_2csp4_dec_at_cons, v_eval_2csp4_dec_at_inv, v_norm_rest_le_cons_con]
    [tyProofWH, tyCon2_4, tyCSP2_4]
    (.eq tyW2 (eval_2csp4_dec (.var 0) (ktmCons tyCon2_4 (.var 1) (.var 2)))
      (_fEval2CSP4Dec (.var 0) (.var 1) (eval_2csp4_dec (.var 0) (.var 2))))
    (mkIter1ConsPrf _eval2DecConsBr _fEval2CSP4Dec .norm) rfl

-- 5. alpha_red unfolding lemmas
private def _alphaRedConsBr (p2 : KTm) : KTm := _fAlphaRed p2 (.fst (.var 0)) (.snd (.var 0))
private def _doubleNorm (v : KTm) : KTm := .add (.norm v) (.norm v)

private def v_alpha_red_at_nil : VLem :=
  mkVLem [v_norm_nil_two, v_three_le_norm_n1] [tyN1, tyProofWH]
    (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo))
    (mkIter1AtNilPrf _alphaRedConsBr) rfl

private def v_alpha_red_at_bnd : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_norm_nil_two, v_norm_nil_con, v_alpha_red_at_nil, v_norm_rest2_le_2cons_con, v_norm_cons6_le_2cons_con, v_le_add_r]
    [tyCSP2_4, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (_doubleNorm (.var 0)) (.var 1))
          (.sub tyN1 tyN1 (.norm (alpha_red_at (.var 1) (.var 2) (.var 0))) (_doubleNorm (.var 0))))
    (mkIter1AtBndPrf _alphaRedConsBr _fAlphaRed _doubleNorm
      (.lemma 7 [.norm (ktmNil tyCon2_4), .norm (ktmNil tyCon2_4)])
      (fun p recW c rest pIH =>
        .impE (.lemma 6 [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, recW, c, rest]) pIH)) rfl

private def v_alpha_red_at_cons : VLem :=
  mkVLem [v_le_trans, v_n_le_norm, v_alpha_red_at_bnd, v_norm_rest2_le_2cons_con, v_norm_cons6_le_2cons_con]
    [tyN1, tyProofWH, tyCon2_4, tyCSP2_4]
    (.imp (.sub tyN1 tyN1 (_doubleNorm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
          (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
            (_fAlphaRed (.var 1) (.var 2) (alpha_red_at (.var 0) (.var 1) (.var 3)))))
    (mkIter1AtConsPrf _alphaRedConsBr _fAlphaRed _doubleNorm
      (fun p recW c rest pIH =>
        .impE (.lemma 4 [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, recW, c, rest]) pIH)) rfl

private def v_alpha_red_at_inv : VLem :=
  mkVLem [v_le_trans, v_alpha_red_at_nil, v_alpha_red_at_cons, v_norm_rest2_le_2cons_con]
    [tyCSP2_4, tyN1, tyN1, tyProofWH]
    (.imp (.sub tyN1 tyN1 (_doubleNorm (.var 0)) (.var 1))
      (.imp (.sub tyN1 tyN1 (_doubleNorm (.var 0)) (.var 2))
            (.eq tyW2 (alpha_red_at (.var 1) (.var 3) (.var 0)) (alpha_red_at (.var 2) (.var 3) (.var 0)))))
    (mkIter1AtInvPrf _alphaRedConsBr _fAlphaRed _doubleNorm) rfl

private def v_alpha_red_nil : VLem :=
  mkVLem [v_alpha_red_at_nil] [tyProofWH]
    (.eq tyW2 (alpha_red (.var 0) (ktmNil tyCon2_4)) (ktmNil tyTwo))
    (.lemma 0 [_doubleNorm (ktmNil tyCon2_4), .var 0]) rfl

private def v_alpha_red_cons : VLem :=
  mkVLem [v_alpha_red_at_cons, v_alpha_red_at_inv, v_norm_rest2_le_2cons_con]
    [tyProofWH, tyCon2_4, tyCSP2_4]
    (.eq tyW2 (alpha_red (.var 0) (ktmCons tyCon2_4 (.var 1) (.var 2)))
      (_fAlphaRed (.var 0) (.var 1) (alpha_red (.var 0) (.var 2))))
    (mkIter1ConsPrf _alphaRedConsBr _fAlphaRed _doubleNorm) rfl

-- 6. wh_consistent unfolding lemmas
private def v_wh_consistent_nil : VLem :=
  let u := KTm.var 0; let p := KTm.var 1
  let consBr := _fWHConsistent (ktmShift (ktmShift u)) (ktmShift (ktmShift p)) (.fst (.var 0)) (.snd (.var 0))
  mkVLem [] [tyAssign4, tyProofWH]
    (.eq tyTwo (wh_consistent u p (ktmNil tyCon2_4)) ktmTT)
    (mkFireListIterNil tyCon2_4 tyTwo ktmTT consBr ktmTT ((mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI)) rfl

private def v_wh_consistent_cons : VLem :=
  let u := KTm.var 0; let p := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
  let consBr := _fWHConsistent (ktmShift (ktmShift u)) (ktmShift (ktmShift p)) (.fst (.var 0)) (.snd (.var 0))
  let resTm := _fWHConsistent u p c (wh_consistent u p rest)
  mkVLem [v_norm_two_le_tt] [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4]
    (.eq tyTwo (wh_consistent u p (ktmCons tyCon2_4 c rest)) resTm)
    (mkFireListIterCons tyCon2_4 tyTwo ktmTT consBr
      (_fWHConsistent u p) (_fWHConsistent (ktmShift u) (ktmShift p)) c rest ktmTT
      (.lemma 0 [resTm])) rfl

-- ============================================================================
-- Part 9: Section 4 — Walsh-Hadamard / BLR Gadget & Alphabet Reduction Theorems
-- ============================================================================

private def _ffBit (x : KTm) : KTm := .case x (ktmNat 1) ktmZeroN1

private def _gBLR0 (w : KTm) : KTm := _beq (.fst (.fst w)) ktmFF
private def _gBLR1 (w : KTm) : KTm := _beq (_bxor (.fst (.snd w)) (.snd (.fst w))) (.snd (.snd w))
private def _gXorE1 (wi wj d : KTm) : KTm := _beq (_bxor (.fst (.snd wi)) (.fst (.snd wj))) (.fst d)
private def _gXorE12 (wi wj d : KTm) : KTm :=
  _beq (_bxor (.snd (.snd wi)) (.snd (.snd wj))) (_bxor (.fst d) (.snd d))

private def v_beq_refl : VLem :=
  let g := KFm.eq tyTwo (_beq (.var 0) (.var 0)) ktmTT
  mkVLem [] [tyTwo] g ((proveBoolVars [tyTwo] [0] g).getD .topI) rfl

private def v_beq_sound : VLem :=
  let g := KFm.imp (.eq tyTwo (_beq (.var 0) (.var 1)) ktmTT) (.eq tyTwo (.var 0) (.var 1))
  mkVLem [] [tyTwo, tyTwo] g ((proveBoolVars [tyTwo, tyTwo] [0, 1] g).getD .topI) rfl

private def v_band_tt : VLem :=
  let g := KFm.imp (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT)
    (.and (.eq tyTwo (.var 0) ktmTT) (.eq tyTwo (.var 1) ktmTT))
  mkVLem [] [tyTwo, tyTwo] g ((proveBoolVars [tyTwo, tyTwo] [0, 1] g).getD .topI) rfl

private def v_band_intro : VLem :=
  let g := KFm.imp (.eq tyTwo (.var 0) ktmTT)
    (.imp (.eq tyTwo (.var 1) ktmTT) (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT))
  mkVLem [] [tyTwo, tyTwo] g ((proveBoolVars [tyTwo, tyTwo] [0, 1] g).getD .topI) rfl

private def v_xor4_swap : VLem :=
  let x0 := KTm.var 0; let x1 := KTm.var 1; let y0 := KTm.var 2; let y1 := KTm.var 3
  let g := KFm.eq tyTwo (_bxor (_bxor x0 x1) (_bxor y0 y1)) (_bxor (_bxor x0 y0) (_bxor x1 y1))
  let ctx4 := [tyTwo, tyTwo, tyTwo, tyTwo]
  mkVLem [] ctx4 g ((proveBoolVars ctx4 [0, 1, 2, 3] g).getD .topI) rfl

private def v_xor_cancel_l : VLem :=
  let u := KTm.var 0; let v := KTm.var 1; let w := KTm.var 2
  let g := KFm.imp (.eq tyTwo (_beq (_bxor u v) (_bxor u w)) ktmTT) (.eq tyTwo (_beq v w) ktmTT)
  let ctx3 := [tyTwo, tyTwo, tyTwo]
  mkVLem [] ctx3 g ((proveBoolVars ctx3 [0, 1, 2] g).getD .topI) rfl

private def v_wh4_eta : VLem :=
  let w := KTm.var 0
  let p0 := KProof.ax (.d2Eta w)
  let p1 := KProof.ax (.d2Eta (.fst w))
  let p2 := KProof.ax (.d2Eta (.snd w))
  let pPair := mkCongClosed2 tyWH4 .pair (.fst w) (.pair (.fst (.fst w)) (.snd (.fst w)))
    (.snd w) (.pair (.fst (.snd w)) (.snd (.snd w))) p1 p2
  mkVLem [] [tyWH4]
    (.eq tyWH4 w (.pair (.pair (.fst (.fst w)) (.snd (.fst w))) (.pair (.fst (.snd w)) (.snd (.snd w)))))
    (mkEqTrans tyWH4 w p0 pPair) rfl

private def v_wh_blr_bits : VLem :=
  let t := KTm.pair (.pair (.var 0) (.var 1)) (.pair (.var 2) (.var 3))
  let g := KFm.and
    (.imp (.eq tyTwo (_whIsLinear t) ktmTT) (.eq tyWH4 t (_whEncode (_whDecode t))))
    (.imp (.eq tyWH4 t (_whEncode (_whDecode t))) (.eq tyTwo (_whIsLinear t) ktmTT))
  let ctx4 := [tyTwo, tyTwo, tyTwo, tyTwo]
  mkVLem [] ctx4 g ((proveBoolVars ctx4 [0, 1, 2, 3] g).getD .topI) rfl

private def v_wh_blr_iff_codeword : VLem :=
  let w := KTm.var 0
  let goalW := KFm.and
    (.imp (.eq tyTwo (_whIsLinear w) ktmTT) (.eq tyWH4 w (_whEncode (_whDecode w))))
    (.imp (.eq tyWH4 w (_whEncode (_whDecode w))) (.eq tyTwo (_whIsLinear w) ktmTT))
  let pBits := KProof.lemma 0 [.fst (.fst w), .snd (.fst w), .fst (.snd w), .snd (.snd w)]
  let pEtaSym := mkEqSym tyWH4 w (.lemma 1 [w])
  mkVLem [v_wh_blr_bits, v_wh4_eta] [tyWH4] goalW (.eqE goalW pEtaSym pBits) rfl

-- alpha_red_count
-- deps: [0: alpha_red_nil, 1: w2_len_nil, 2: eval_2csp4_nil, 3: mul_zero_r,
--        4: alpha_red_cons, 5: w2_len_cons, 6: mul_succ_r, 7: eval_2csp4_cons]
private def v_alpha_red_count : VLem :=
  let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
  let goal := KFm.eq tyN1 (w2_len (alpha_red p phi)) (.mul (ktmNat 6) (w2_len (eval_2csp4 u phi)))
  let motive := abstractVar 2 goal
  let nilC := ktmNil tyCon2_4
  let pBaseL := mkEqChain tyN1 (w2_len (alpha_red p nilC))
    [ mkCongClosed1 tyN1 w2_len (alpha_red p nilC) (.lemma 0 [p])
    , .lemma 1 [] ]
  let pBaseR := mkEqChain tyN1 (.mul (ktmNat 6) (w2_len (eval_2csp4 u nilC)))
    [ mkCong tyN1 (.mul (ktmNat 6) (.var 0)) (w2_len (eval_2csp4 u nilC))
        (mkEqTrans tyN1 (w2_len (eval_2csp4 u nilC))
          (mkCongClosed1 tyN1 w2_len (eval_2csp4 u nilC) (.lemma 2 [u]))
          (.lemma 1 []))
    , .lemma 3 [ktmNat 6] ]
  let pBase := mkEqTrans tyN1 (w2_len (alpha_red p nilC)) pBaseL
    (mkEqSym tyN1 (.mul (ktmNat 6) (w2_len (eval_2csp4 u nilC))) pBaseR)
  let rest := KTm.var 0; let c := KTm.var 1; let uC := KTm.var 2; let pC := KTm.var 3
  let consCR := ktmCons tyCon2_4 c rest
  let b1 := _chkBLR0I pC c; let b2 := _chkBLR1I pC c; let b3 := _chkBLR0J pC c
  let b4 := _chkBLR1J pC c; let b5 := _chkXorE1 pC c; let b6 := _chkXorE12 pC c
  let arR := alpha_red pC rest
  let w6 := ktmCons tyTwo b6 arR; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3
  let pLen6 := mkEqChain tyN1 (w2_len (alpha_red pC consCR))
    [ mkCongClosed1 tyN1 w2_len (alpha_red pC consCR) (.lemma 4 [pC, c, rest])
    , .lemma 5 [b1, w2]
    , mkCongClosed1 tyN1 ktmSucc (w2_len w2) (.lemma 5 [b2, w3])
    , mkCongClosed1 tyN1 (ktmAddConst 2) (w2_len w3) (.lemma 5 [b3, w4])
    , mkCongClosed1 tyN1 (ktmAddConst 3) (w2_len w4) (.lemma 5 [b4, w5])
    , mkCongClosed1 tyN1 (ktmAddConst 4) (w2_len w5) (.lemma 5 [b5, w6])
    , mkCongClosed1 tyN1 (ktmAddConst 5) (w2_len w6) (.lemma 5 [b6, arR])
    , mkCongClosed1 tyN1 (ktmAddConst 6) (w2_len arR) (.hyp 0)
    , mkEqSym tyN1 (.add (ktmNat 6) (.mul (ktmNat 6) (w2_len (eval_2csp4 uC rest))))
        (mkNatPlusTmEq 6 (.mul (ktmNat 6) (w2_len (eval_2csp4 uC rest))))
    , mkEqSym tyN1 (.mul (ktmNat 6) (ktmSucc (w2_len (eval_2csp4 uC rest))))
        (.lemma 6 [ktmNat 6, w2_len (eval_2csp4 uC rest)]) ]
  let bitU := _evalCon2_4Vals (_sym4Nth uC (.fst (.fst c))) (_sym4Nth uC (.snd (.fst c))) (.snd c)
  let pEvalConsLen := mkEqTrans tyN1 (w2_len (eval_2csp4 uC consCR))
    (mkCongClosed1 tyN1 w2_len (eval_2csp4 uC consCR) (.lemma 7 [uC, c, rest]))
    (.lemma 5 [bitU, eval_2csp4 uC rest])
  let pCons := mkEqTrans tyN1 (w2_len (alpha_red pC consCR)) pLen6
    (mkCong tyN1 (.mul (ktmNat 6) (.var 0)) (ktmSucc (w2_len (eval_2csp4 uC rest)))
      (mkEqSym tyN1 (w2_len (eval_2csp4 uC consCR)) pEvalConsLen))
  mkVLem [v_alpha_red_nil, v_w2_len_nil, v_eval_2csp4_nil, v_mul_zero_r,
          v_alpha_red_cons, v_w2_len_cons, v_mul_succ_r, v_eval_2csp4_cons]
    [tyAssign4, tyProofWH, tyCSP2_4] goal
    ((mkListInd tyCon2_4 phi motive pBase pCons).getD .topI) rfl

-- Completeness helpers & alpha_red_complete
private def v_wh4_eq_sound : VLem :=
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
  mkVLem [v_band_tt, v_beq_sound, v_wh4_eta] [tyWH4, tyWH4]
    (.imp (.eq tyTwo (_wh4Eq w1 w2) ktmTT) (.eq tyWH4 w1 w2))
    (.impI (.eq tyTwo (_wh4Eq w1 w2) ktmTT) pEq) rfl

private def v_case_succ_eq_zero : VLem :=
  let bit := KTm.var 0; let n := KTm.var 1
  let caseTm (x : KTm) := KTm.case x (ktmSucc (ktmShift n)) (ktmShift n)
  let goal := KFm.imp (.eq tyN1 (caseTm bit) ktmZeroN1)
    (.and (.eq tyTwo bit ktmTT) (.eq tyN1 n ktmZeroN1))
  let motive := abstractVar 0 goal
  let pBetaFF := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
  let pSucc0 := mkEqTrans tyN1 (ktmSucc n) (mkEqSym tyN1 (caseTm ktmFF) pBetaFF) (.hyp 0)
  let pBot := KProof.impE (.lemma 0 [n]) pSucc0
  let pFF := KProof.impI (.eq tyN1 (caseTm ktmFF) ktmZeroN1)
    (.botE (.and (.eq tyTwo ktmFF ktmTT) (.eq tyN1 n ktmZeroN1)) pBot)
  let pBetaTT := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
  let pN0 := mkEqTrans tyN1 n (mkEqSym tyN1 (caseTm ktmTT) pBetaTT) (.hyp 0)
  let pTT := KProof.impI (.eq tyN1 (caseTm ktmTT) ktmZeroN1) (.andI (.eqI ktmTT) pN0)
  mkVLem [v_succ_ne_zero] [tyTwo, tyN1] goal (mkTwoCases bit motive pFF pTT) rfl

private def v_count_ff_cons_tt : VLem :=
  let bit := KTm.var 0; let w := KTm.var 1; let cw := count_ff w
  let p1 := KProof.lemma 0 [bit, w]
  let p2 := mkCong tyN1 (.case (.var 0) (ktmSucc (ktmShift (ktmShift cw))) (ktmShift (ktmShift cw))) bit (.hyp 0)
  let p3 := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift cw)) (ktmShift cw))
  mkVLem [v_count_ff_cons] [tyTwo, tyW2]
    (.imp (.eq tyTwo bit ktmTT) (.eq tyN1 (count_ff (ktmCons tyTwo bit w)) cw))
    (.impI (.eq tyTwo bit ktmTT) (mkEqChain tyN1 (count_ff (ktmCons tyTwo bit w)) [p1, p2, p3])) rfl

private def v_enc_blr0 : VLem :=
  let a := KTm.var 0
  let pL := KTm.pair ktmFF (.snd a)
  let pR := KTm.pair (.fst a) (_bxor (.fst a) (.snd a))
  let p00 := mkEqTrans tyTwo (.fst (.fst (_whEncode a)))
    (mkCongClosed1 tyTwo .fst (.fst (_whEncode a)) (.ax (.d2Fst pL pR)))
    (.ax (.d2Fst ktmFF (.snd a)))
  let pBeq := mkCong tyTwo (_beq (.var 0) ktmFF) (.fst (.fst (_whEncode a))) p00
  mkVLem [v_beq_refl] [tySym4] (.eq tyTwo (_gBLR0 (_whEncode a)) ktmTT)
    (mkEqTrans tyTwo (_gBLR0 (_whEncode a)) pBeq (.lemma 0 [ktmFF])) rfl

private def v_enc_blr1 : VLem :=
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
  mkVLem [v_beq_refl] [tySym4] (.eq tyTwo (_gBLR1 we) ktmTT)
    (mkEqTrans tyTwo (_gBLR1 we) pBeq (.lemma 0 [xa])) rfl

private def v_enc_xore : VLem :=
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
  mkVLem [v_band_tt, v_beq_sound, v_xor4_swap, v_beq_refl] [tySym4, tySym4, tySym4]
    (.imp (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
          (.and (.eq tyTwo (_gXorE1 wi wj d) ktmTT) (.eq tyTwo (_gXorE12 wi wj d) ktmTT)))
    (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT) (.andI pRes1 pRes2)) rfl

-- deps: [0: enc_blr0, 1: enc_blr1, 2: enc_xore, 3: wh4_eq_sound, 4: count_ff_cons_tt]
private def v_gadget_complete_step : VLem :=
  let ai := KTm.var 0; let aj := KTm.var 1; let wi := KTm.var 2
  let wj := KTm.var 3; let d := KTm.var 4; let w := KTm.var 5
  let cons6 (x1 x2 z tailW : KTm) : KTm :=
    ktmCons tyTwo (_gBLR0 x1)
      (ktmCons tyTwo (_gBLR1 x1)
        (ktmCons tyTwo (_gBLR0 x2)
          (ktmCons tyTwo (_gBLR1 x2)
            (ktmCons tyTwo (_gXorE1 x1 x2 z)
              (ktmCons tyTwo (_gXorE12 x1 x2 z) tailW)))))
  let conj6 (x1 x2 z : KTm) : KFm :=
    .and (.eq tyTwo (_gBLR0 x1) ktmTT)
      (.and (.eq tyTwo (_gBLR1 x1) ktmTT)
        (.and (.eq tyTwo (_gBLR0 x2) ktmTT)
          (.and (.eq tyTwo (_gBLR1 x2) ktmTT)
            (.and (.eq tyTwo (_gXorE1 x1 x2 z) ktmTT)
                  (.eq tyTwo (_gXorE12 x1 x2 z) ktmTT)))))
  let goal := KFm.imp (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
    (.imp (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
      (.imp (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
        (.imp (.eq tyN1 (count_ff w) ktmZeroN1)
              (.eq tyN1 (count_ff (cons6 wi wj d w)) ktmZeroN1))))
  let pXors := KProof.impE (.lemma 2 [ai, aj, d]) (.hyp 3)
  let pConjEnc := KProof.andI (.lemma 0 [ai])
    (.andI (.lemma 1 [ai])
      (.andI (.lemma 0 [aj])
        (.andI (.lemma 1 [aj]) pXors)))
  let pWiEq := KProof.impE (.lemma 3 [wi, _whEncode ai]) (.hyp 2)
  let pWjEq := KProof.impE (.lemma 3 [wj, _whEncode aj]) (.hyp 1)
  let pConj1 := KProof.eqE (conj6 (.var 0) (ktmShift (_whEncode aj)) (ktmShift d))
    (mkEqSym tyWH4 wi pWiEq) pConjEnc
  let pConj := KProof.eqE (conj6 (ktmShift wi) (.var 0) (ktmShift d))
    (mkEqSym tyWH4 wj pWjEq) pConj1
  let c1 := KProof.andE1 pConj
  let c2 := KProof.andE1 (.andE2 pConj)
  let c3 := KProof.andE1 (.andE2 (.andE2 pConj))
  let c4 := KProof.andE1 (.andE2 (.andE2 (.andE2 pConj)))
  let c5 := KProof.andE1 (.andE2 (.andE2 (.andE2 (.andE2 pConj))))
  let c6 := KProof.andE2 (.andE2 (.andE2 (.andE2 (.andE2 pConj))))
  let w6 := ktmCons tyTwo (_gXorE12 wi wj d) w
  let w5 := ktmCons tyTwo (_gXorE1 wi wj d) w6
  let w4 := ktmCons tyTwo (_gBLR1 wj) w5
  let w3 := ktmCons tyTwo (_gBLR0 wj) w4
  let w2 := ktmCons tyTwo (_gBLR1 wi) w3
  let w1 := ktmCons tyTwo (_gBLR0 wi) w2
  let pDone := mkEqChain tyN1 (count_ff w1)
    [ .impE (.lemma 4 [_gBLR0 wi, w2]) c1
    , .impE (.lemma 4 [_gBLR1 wi, w3]) c2
    , .impE (.lemma 4 [_gBLR0 wj, w4]) c3
    , .impE (.lemma 4 [_gBLR1 wj, w5]) c4
    , .impE (.lemma 4 [_gXorE1 wi wj d, w6]) c5
    , .impE (.lemma 4 [_gXorE12 wi wj d, w]) c6
    , .hyp 0 ]
  mkVLem [v_enc_blr0, v_enc_blr1, v_enc_xore, v_wh4_eq_sound, v_count_ff_cons_tt]
    [tySym4, tySym4, tyWH4, tyWH4, tySym4, tyW2] goal
    (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
      (.impI (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
        (.impI (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
          (.impI (.eq tyN1 (count_ff w) ktmZeroN1) pDone)))) rfl

-- deps: [0: alpha_red_nil, 1: count_ff_nil, 2: count_ff_cons, 3: eval_2csp4_cons,
--        4: case_succ_eq_zero, 5: wh_consistent_cons, 6: band_tt, 7: gadget_complete_step, 8: alpha_red_cons]
private def v_alpha_red_complete : VLem :=
  let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
  let goal := KFm.imp (.eq tyN1 (count_ff (eval_2csp4 u phi)) ktmZeroN1)
    (.imp (.eq tyTwo (wh_consistent u p phi) ktmTT)
          (.eq tyN1 (count_ff (alpha_red p phi)) ktmZeroN1))
  let motive := abstractVar 2 goal
  let nilC := ktmNil tyCon2_4
  let pBase := KProof.impI (.eq tyN1 (count_ff (eval_2csp4 u nilC)) ktmZeroN1)
    (.impI (.eq tyTwo (wh_consistent u p nilC) ktmTT)
      (mkEqTrans tyN1 (count_ff (alpha_red p nilC))
        (mkCongClosed1 tyN1 count_ff (alpha_red p nilC) (.lemma 0 [p]))
        (.lemma 1 [])))
  let rest := KTm.var 0; let c := KTm.var 1; let uC := KTm.var 2; let pC := KTm.var 3
  let consCR := ktmCons tyCon2_4 c rest
  let ai := _sym4Nth uC (.fst (.fst c)); let aj := _sym4Nth uC (.snd (.fst c))
  let wi := _wh4Nth pC (.fst (.fst c)); let wj := _wh4Nth pC (.snd (.fst c))
  let d := KTm.snd c; let bitU := _evalCon2_4Vals ai aj d; let evRest := eval_2csp4 uC rest
  let pEvEq := mkEqChain tyN1 (.case bitU (ktmSucc (ktmShift (count_ff evRest))) (ktmShift (count_ff evRest)))
    [ mkEqSym tyN1 (count_ff (ktmCons tyTwo bitU evRest)) (.lemma 2 [bitU, evRest])
    , mkEqSym tyN1 (count_ff (eval_2csp4 uC consCR))
        (mkCongClosed1 tyN1 count_ff (eval_2csp4 uC consCR) (.lemma 3 [uC, c, rest]))
    , .hyp 1 ]
  let pSplitEv := KProof.impE (.lemma 4 [bitU, count_ff evRest]) pEvEq
  let eqI := _wh4Eq wi (_whEncode ai); let eqJ := _wh4Eq wj (_whEncode aj)
  let whR := wh_consistent uC pC rest
  let pWhEq := mkEqTrans tyTwo (_band (_band eqI eqJ) whR)
    (mkEqSym tyTwo (wh_consistent uC pC consCR) (.lemma 5 [uC, pC, c, rest])) (.hyp 0)
  let pWhTop := KProof.impE (.lemma 6 [_band eqI eqJ, whR]) pWhEq
  let pWhPair := KProof.impE (.lemma 6 [eqI, eqJ]) (.andE1 pWhTop)
  let pIHRes := KProof.impE (.impE (.hyp 2) (.andE2 pSplitEv)) (.andE2 pWhTop)
  let pStep6 := KProof.impE (.impE (.impE (.impE
    (.lemma 7 [ai, aj, wi, wj, d, alpha_red pC rest])
    (.andE1 pSplitEv)) (.andE1 pWhPair)) (.andE2 pWhPair)) pIHRes
  let pConsBody := mkEqTrans tyN1 (count_ff (alpha_red pC consCR))
    (mkCongClosed1 tyN1 count_ff (alpha_red pC consCR) (.lemma 8 [pC, c, rest])) pStep6
  let pCons := KProof.impI (.eq tyN1 (count_ff (eval_2csp4 uC consCR)) ktmZeroN1)
    (.impI (.eq tyTwo (wh_consistent uC pC consCR) ktmTT) pConsBody)
  mkVLem [v_alpha_red_nil, v_count_ff_nil, v_count_ff_cons, v_eval_2csp4_cons,
          v_case_succ_eq_zero, v_wh_consistent_cons, v_band_tt, v_gadget_complete_step, v_alpha_red_cons]
    [tyAssign4, tyProofWH, tyCSP2_4] goal
    ((mkListInd tyCon2_4 phi motive pBase pCons).getD .topI) rfl

-- Soundness helpers & alpha_red_unsat_le
private def v_case_succ_eq_ffbit_add : VLem :=
  let bit := KTm.var 0; let n := KTm.var 1
  let caseTm (x : KTm) := KTm.case x (ktmSucc (ktmShift n)) (ktmShift n)
  let goalAux := KFm.eq tyN1 (caseTm bit) (.add (_ffBit bit) n)
  let motive := abstractVar 0 goalAux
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
  mkVLem [] [tyTwo, tyN1] goalAux (mkTwoCases bit motive pFF pTT) rfl

private def v_count_ff_cons_ffbit : VLem :=
  let bit := KTm.var 0; let w := KTm.var 1
  mkVLem [v_count_ff_cons, v_case_succ_eq_ffbit_add] [tyTwo, tyW2]
    (.eq tyN1 (count_ff (ktmCons tyTwo bit w)) (.add (_ffBit bit) (count_ff w)))
    (mkEqTrans tyN1 (count_ff (ktmCons tyTwo bit w))
      (.lemma 0 [bit, w]) (.lemma 1 [bit, count_ff w])) rfl

private def v_ffbit_le_one : VLem :=
  let bit := KTm.var 0
  let goal1 := KFm.sub tyN1 tyN1 (_ffBit bit) (ktmNat 1)
  let mot1 := abstractVar 0 goal1
  let pFF1 := mkSubEqLe (_ffBit ktmFF) (ktmNat 1) (ktmNat 1)
    (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1)) ((mkSubReflOfTy tyN1 (ktmNat 1)).getD .topI)
  let pTT1 := mkSubEqLe (_ffBit ktmTT) ktmZeroN1 (ktmNat 1)
    (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1)) (.lemma 0 [ktmNat 1])
  mkVLem [v_le_zero] [tyTwo] goal1 (mkTwoCases bit mot1 pFF1 pTT1) rfl

private def v_ffbit_ff_cover : VLem :=
  let bit := KTm.var 0; let f0 := KTm.var 1; let rest := KTm.var 2
  let pBitLeFF := mkLeEqSub (_ffBit bit) (ktmNat 1) (_ffBit ktmFF)
    (.lemma 0 [bit]) (mkEqSym tyN1 (_ffBit ktmFF) (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1)))
  mkVLem [v_ffbit_le_one, v_add_le_mono] [tyTwo, tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 f0 rest) (.sub tyN1 tyN1 (.add (_ffBit bit) f0) (.add (_ffBit ktmFF) rest)))
    (.impI (.sub tyN1 tyN1 f0 rest)
      (.impE (.impE (.lemma 1 [_ffBit bit, _ffBit ktmFF, f0, rest]) pBitLeFF) (.hyp 0))) rfl

private def v_ffbit_tt_drop : VLem :=
  let x := KTm.var 0; let rN := KTm.var 1
  let pEqTT := mkEqTrans tyN1 (.add (_ffBit ktmTT) rN)
    (mkCong tyN1 (.add (.var 0) (ktmShift rN)) (_ffBit ktmTT) (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1)))
    (.ax (.n1AddZero rN))
  mkVLem [] [tyN1, tyN1]
    (.imp (.sub tyN1 tyN1 x rN) (.sub tyN1 tyN1 x (.add (_ffBit ktmTT) rN)))
    (.impI (.sub tyN1 tyN1 x rN)
      (mkLeEqSub x rN (.add (_ffBit ktmTT) rN) (.hyp 0) (mkEqSym tyN1 (.add (_ffBit ktmTT) rN) pEqTT))) rfl

private def _ffBitSumRHS (f1 : KTm) : List KTm → KTm
  | []      => f1
  | x :: xs => .add (_ffBit x) (_ffBitSumRHS f1 xs)

private def _ffBitImpChain (bdec : KTm) : List KTm → KFm
  | []      => .eq tyTwo bdec ktmTT
  | x :: xs => .imp (.eq tyTwo x ktmTT) (_ffBitImpChain bdec xs)

-- deps: [0: le_trans, 1: le_add_l, 2: ffbit_ff_cover, 3: ffbit_tt_drop]
private def _mkFFBitLeTailI (f0 f1 : KTm) : List KTm → KProof
  | []      => .hyp 0
  | y :: ys =>
      let subT := _ffBitSumRHS f1 ys
      mkLeTransI 0 f0 subT (.add (_ffBit y) subT)
        (_mkFFBitLeTailI f0 f1 ys) (.lemma 1 [_ffBit y, subT])

private def _mkFFBitStepLeGoI (bdec f0 f1 : KTm) : List Nat → KProof → KProof
  | [], pAllTT =>
      let pEq0 := mkEqChain tyN1 (.add (_ffBit bdec) f0)
        [ mkCong tyN1 (.add (.var 0) (ktmShift f0)) (_ffBit bdec)
            (mkCongClosed1 tyN1 _ffBit bdec pAllTT)
        , mkCong tyN1 (.add (.var 0) (ktmShift f0)) (_ffBit ktmTT)
            (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1))
        , .ax (.n1AddZero f0) ]
      mkSubEqLe (.add (_ffBit bdec) f0) f0 f1 pEq0 (.hyp 0)
  | k :: ks, pImp =>
      let xs := ks.map KTm.var
      let tailSum := _ffBitSumRHS f1 xs
      let goalK := KFm.imp (_ffBitImpChain bdec ((.var k) :: xs))
        (.imp (.sub tyN1 tyN1 f0 f1)
              (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) (.add (_ffBit (.var k)) tailSum)))
      let motK := abstractVar k goalK
      let pFF := KProof.impI (_ffBitImpChain bdec (ktmFF :: xs))
        (.impI (.sub tyN1 tyN1 f0 f1)
          (.impE (.lemma 2 [bdec, f0, tailSum]) (_mkFFBitLeTailI f0 f1 xs)))
      let pSub := _mkFFBitStepLeGoI bdec f0 f1 ks (.impE (.hyp 1) (.eqI ktmTT))
      let pTT := KProof.impI (_ffBitImpChain bdec (ktmTT :: xs))
        (.impI (.sub tyN1 tyN1 f0 f1)
          (.impE (.lemma 3 [.add (_ffBit bdec) f0, tailSum]) pSub))
      let pSplit := mkTwoCases (.var k) motK pFF pTT
      .impE (.impE pSplit pImp) (.hyp 0)

private def v_ffbit6_step_le : VLem :=
  let bdec := KTm.var 0; let f0 := KTm.var 7; let f1 := KTm.var 8
  let ks6 : List Nat := [1, 2, 3, 4, 5, 6]
  let bs6 : List KTm := ks6.map KTm.var
  let goal6 := KFm.imp (_ffBitImpChain bdec bs6)
    (.imp (.sub tyN1 tyN1 f0 f1) (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) (_ffBitSumRHS f1 bs6)))
  let prf6 := KProof.impI (_ffBitImpChain bdec bs6)
    (.impI (.sub tyN1 tyN1 f0 f1) (_mkFFBitStepLeGoI bdec f0 f1 ks6 (.hyp 1)))
  mkVLem [v_le_trans, v_le_add_l, v_ffbit_ff_cover, v_ffbit_tt_drop]
    [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyN1, tyN1] goal6 prf6 rfl

-- deps: [0: beq_sound, 1: xor4_swap, 2: xor_cancel_l, 3: band_intro]
private def v_gadget_all_tt_imp_dec : VLem :=
  let wi := KTm.var 0; let wj := KTm.var 1; let d := KTm.var 2
  let wi10 := KTm.fst (.snd wi); let wi01 := KTm.snd (.fst wi); let wi11 := KTm.snd (.snd wi)
  let wj10 := KTm.fst (.snd wj); let wj01 := KTm.snd (.fst wj); let wj11 := KTm.snd (.snd wj)
  let d1 := KTm.fst d; let d2 := KTm.snd d
  let bdec := _evalCon2_4Vals (_whDecode wi) (_whDecode wj) d
  let b1 := _gBLR0 wi; let b2 := _gBLR1 wi; let b3 := _gBLR0 wj
  let b4 := _gBLR1 wj; let b5 := _gXorE1 wi wj d; let b6 := _gXorE12 wi wj d
  let goal := KFm.imp (.eq tyTwo b1 ktmTT)
    (.imp (.eq tyTwo b2 ktmTT)
      (.imp (.eq tyTwo b3 ktmTT)
        (.imp (.eq tyTwo b4 ktmTT)
          (.imp (.eq tyTwo b5 ktmTT)
            (.imp (.eq tyTwo b6 ktmTT) (.eq tyTwo bdec ktmTT))))))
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
  mkVLem [v_beq_sound, v_xor4_swap, v_xor_cancel_l, v_band_intro] [tyWH4, tyWH4, tySym4] goal
    (.impI (.eq tyTwo b1 ktmTT)
      (.impI (.eq tyTwo b2 ktmTT)
        (.impI (.eq tyTwo b3 ktmTT)
          (.impI (.eq tyTwo b4 ktmTT)
            (.impI (.eq tyTwo b5 ktmTT)
              (.impI (.eq tyTwo b6 ktmTT) pBdec)))))) rfl

-- deps: [0: eval_2csp4_dec_nil, 1: alpha_red_nil, 2: eval_2csp4_dec_cons,
--        3: count_ff_cons_ffbit, 4: alpha_red_cons, 5: ffbit6_step_le, 6: gadget_all_tt_imp_dec]
private def v_alpha_red_unsat_le : VLem :=
  let p := KTm.var 0; let phi := KTm.var 1
  let goal := KFm.sub tyN1 tyN1 (count_ff (eval_2csp4_dec p phi)) (count_ff (alpha_red p phi))
  let motive := abstractVar 1 goal
  let nilC := ktmNil tyCon2_4
  let pBaseL := mkCongClosed1 tyN1 count_ff (eval_2csp4_dec p nilC) (.lemma 0 [p])
  let pBaseR := mkCongClosed1 tyN1 count_ff (alpha_red p nilC) (.lemma 1 [p])
  let pBase := mkSubEqLe (count_ff (eval_2csp4_dec p nilC)) (count_ff (ktmNil tyTwo)) (count_ff (alpha_red p nilC))
    pBaseL
    (mkLeEqSub (count_ff (ktmNil tyTwo)) (count_ff (ktmNil tyTwo)) (count_ff (alpha_red p nilC))
      ((mkSubReflOfTy tyN1 (count_ff (ktmNil tyTwo))).getD .topI)
      (mkEqSym tyN1 (count_ff (alpha_red p nilC)) pBaseR))
  let rest := KTm.var 0; let c := KTm.var 1; let pC := KTm.var 2
  let consCR := ktmCons tyCon2_4 c rest
  let wi := _wh4Nth pC (.fst (.fst c)); let wj := _wh4Nth pC (.snd (.fst c)); let d := KTm.snd c
  let bdec := _evalCon2_4Vals (_whDecode wi) (_whDecode wj) d
  let b1 := _chkBLR0I pC c; let b2 := _chkBLR1I pC c; let b3 := _chkBLR0J pC c
  let b4 := _chkBLR1J pC c; let b5 := _chkXorE1 pC c; let b6 := _chkXorE12 pC c
  let evR := eval_2csp4_dec pC rest; let arR := alpha_red pC rest
  let pEvCons := mkEqTrans tyN1 (count_ff (eval_2csp4_dec pC consCR))
    (mkCongClosed1 tyN1 count_ff (eval_2csp4_dec pC consCR) (.lemma 2 [pC, c, rest]))
    (.lemma 3 [bdec, evR])
  let w6 := ktmCons tyTwo b6 arR; let w5 := ktmCons tyTwo b5 w6; let w4 := ktmCons tyTwo b4 w5
  let w3 := ktmCons tyTwo b3 w4; let w2 := ktmCons tyTwo b2 w3
  let s6 := KTm.add (_ffBit b6) (count_ff arR)
  let s5 := KTm.add (_ffBit b5) s6; let s4 := KTm.add (_ffBit b4) s5
  let s3 := KTm.add (_ffBit b3) s4; let s2 := KTm.add (_ffBit b2) s3
  let s1 := KTm.add (_ffBit b1) s2
  let pArCons := mkEqChain tyN1 (count_ff (alpha_red pC consCR))
    [ mkCongClosed1 tyN1 count_ff (alpha_red pC consCR) (.lemma 4 [pC, c, rest])
    , .lemma 3 [b1, w2]
    , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.var 0)) (count_ff w2) (.lemma 3 [b2, w3])
    , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.var 0))) (count_ff w3)
        (.lemma 3 [b3, w4])
    , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.add (ktmShift (_ffBit b3)) (.var 0))))
        (count_ff w4) (.lemma 3 [b4, w5])
    , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.add (ktmShift (_ffBit b3)) (.add (ktmShift (_ffBit b4)) (.var 0)))))
        (count_ff w5) (.lemma 3 [b5, w6])
    , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.add (ktmShift (_ffBit b3)) (.add (ktmShift (_ffBit b4)) (.add (ktmShift (_ffBit b5)) (.var 0))))))
        (count_ff w6) (.lemma 3 [b6, arR]) ]
  let pStep := KProof.impE (.impE
    (.lemma 5 [bdec, b1, b2, b3, b4, b5, b6, count_ff evR, count_ff arR])
    (.lemma 6 [wi, wj, d])) (.hyp 0)
  let pCons := mkSubEqLe (count_ff (eval_2csp4_dec pC consCR)) (.add (_ffBit bdec) (count_ff evR)) (count_ff (alpha_red pC consCR))
    pEvCons
    (mkLeEqSub (.add (_ffBit bdec) (count_ff evR)) s1 (count_ff (alpha_red pC consCR))
      pStep (mkEqSym tyN1 (count_ff (alpha_red pC consCR)) pArCons))
  mkVLem [v_eval_2csp4_dec_nil, v_alpha_red_nil, v_eval_2csp4_dec_cons,
          v_count_ff_cons_ffbit, v_alpha_red_cons, v_ffbit6_step_le, v_gadget_all_tt_imp_dec]
    [tyProofWH, tyCSP2_4] goal
    ((mkListInd tyCon2_4 phi motive pBase pCons).getD .topI) rfl

-- deps: [0: le_trans, 1: alpha_red_count, 2: mul_assoc, 3: mul_comm, 4: mul_le_mono_l, 5: alpha_red_unsat_le]
private def v_alpha_red_gap_preserve : VLem :=
  let a := KTm.var 0; let m := KTm.var 1; let u := KTm.var 2; let p := KTm.var 3; let phi := KTm.var 4
  let l0 := w2_len (eval_2csp4 u phi); let l1 := w2_len (alpha_red p phi)
  let f0 := count_ff (eval_2csp4_dec p phi); let f1 := count_ff (alpha_red p phi)
  let six := ktmNat 6
  let pAL1Eq := mkEqChain tyN1 (.mul a l1)
    [ mkCong tyN1 (.mul (ktmShift a) (.var 0)) l1 (.lemma 1 [u, p, phi])
    , mkEqSym tyN1 (.mul (.mul a six) l0) (.lemma 2 [a, six, l0])
    , mkCong tyN1 (.mul (.var 0) (ktmShift l0)) (.mul a six) (.lemma 3 [a, six])
    , .lemma 2 [six, a, l0] ]
  let pLe1 := KProof.impE (.lemma 4 [six, .mul a l0, .mul m f0]) (.hyp 0)
  let pLe2 := mkLeEqSub (.mul six (.mul a l0)) (.mul six (.mul m f0)) (.mul (.mul six m) f0)
    pLe1 (mkEqSym tyN1 (.mul (.mul six m) f0) (.lemma 2 [six, m, f0]))
  let pLe3 := KProof.impE (.lemma 4 [.mul six m, f0, f1]) (.lemma 5 [p, phi])
  let pChain := mkSubEqLe (.mul a l1) (.mul six (.mul a l0)) (.mul (.mul six m) f1)
    pAL1Eq (mkLeTransI 0 (.mul six (.mul a l0)) (.mul (.mul six m) f0) (.mul (.mul six m) f1) pLe2 pLe3)
  let goal := KFm.imp (.sub tyN1 tyN1 (.mul a l0) (.mul m f0))
    (.sub tyN1 tyN1 (.mul a l1) (.mul (.mul six m) f1))
  mkVLem [v_le_trans, v_alpha_red_count, v_mul_assoc, v_mul_comm, v_mul_le_mono_l, v_alpha_red_unsat_le]
    [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] goal
    (.impI (.sub tyN1 tyN1 (.mul a l0) (.mul m f0)) pChain) rfl

-- ============================================================================
-- Part 10: Exported `[IPV]` Theorems
-- ============================================================================

theorem w2_len_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  v_w2_len_nil.valid.2.2

theorem w2_len_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  v_w2_len_cons.valid.2.2

theorem count_ff_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1) :=
  v_count_ff_nil.valid.2.2

theorem count_ff_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1))))) :=
  v_count_ff_cons.valid.2.2

theorem eval_2csp4_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyAssign4] []
      (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  v_eval_2csp4_at_nil.valid.2.2

theorem eval_2csp4_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyAssign4, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo
                (_evalCon2_4Vals (_sym4Nth (.var 1) (.fst (.fst (.var 2))))
                                 (_sym4Nth (.var 1) (.snd (.fst (.var 2))))
                                 (.snd (.var 2)))
                (eval_2csp4_at (.var 0) (.var 1) (.var 3))))) :=
  v_eval_2csp4_at_cons.valid.2.2

theorem eval_2csp4_dec_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyProofWH] []
      (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  v_eval_2csp4_dec_at_nil.valid.2.2

theorem eval_2csp4_dec_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo
                (_evalCon2_4Vals (_whDecode (_wh4Nth (.var 1) (.fst (.fst (.var 2)))))
                                 (_whDecode (_wh4Nth (.var 1) (.snd (.fst (.var 2)))))
                                 (.snd (.var 2)))
                (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3))))) :=
  v_eval_2csp4_dec_at_cons.valid.2.2

theorem alpha_red_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyProofWH] []
      (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  v_alpha_red_at_nil.valid.2.2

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
  v_alpha_red_at_cons.valid.2.2

theorem wh_consistent_nil :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmNil tyCon2_4)) ktmTT) :=
  v_wh_consistent_nil.valid.2.2

theorem wh_consistent_cons :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
        (_band
          (_band (_wh4Eq (_wh4Nth (.var 1) (.fst (.fst (.var 2))))
                         (_whEncode (_sym4Nth (.var 0) (.fst (.fst (.var 2))))))
                 (_wh4Eq (_wh4Nth (.var 1) (.snd (.fst (.var 2))))
                         (_whEncode (_sym4Nth (.var 0) (.snd (.fst (.var 2)))))))
          (wh_consistent (.var 0) (.var 1) (.var 3)))) :=
  v_wh_consistent_cons.valid.2.2

theorem wh_blr_iff_codeword :
    NDPrv Footprint.muIPV [tyWH4] []
      (.and (.imp (.eq tyTwo (_whIsLinear (.var 0)) ktmTT)
                  (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0)))))
            (.imp (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0))))
                  (.eq tyTwo (_whIsLinear (.var 0)) ktmTT))) :=
  v_wh_blr_iff_codeword.valid.2.2

theorem alpha_red_count :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] []
      (.eq tyN1 (w2_len (alpha_red (.var 1) (.var 2)))
                (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 0) (.var 2))))) :=
  v_alpha_red_count.valid.2.2

theorem alpha_red_complete :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] []
      (.imp (.eq tyN1 (count_ff (eval_2csp4 (.var 0) (.var 2))) ktmZeroN1)
            (.imp (.eq tyTwo (wh_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
                  (.eq tyN1 (count_ff (alpha_red (.var 1) (.var 2))) ktmZeroN1))) :=
  v_alpha_red_complete.valid.2.2

theorem alpha_red_unsat_le :
    NDPrv Footprint.muIPV [tyProofWH, tyCSP2_4] []
      (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec (.var 0) (.var 1)))
                      (count_ff (alpha_red (.var 0) (.var 1)))) :=
  v_alpha_red_unsat_le.valid.2.2

theorem alpha_red_gap_preserve :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_2csp4 (.var 2) (.var 4))))
                            (.mul (.var 1) (count_ff (eval_2csp4_dec (.var 3) (.var 4)))))
            (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (alpha_red (.var 3) (.var 4))))
                            (.mul (.mul (ktmNat 6) (.var 1)) (count_ff (alpha_red (.var 3) (.var 4)))))) :=
  v_alpha_red_gap_preserve.valid.2.2
