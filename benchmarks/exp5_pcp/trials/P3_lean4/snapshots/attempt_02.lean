import MuPVLean
open MuPVLean

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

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
-- Part 2: Module Builder & Proof Metaprogramming Combinators
-- ============================================================================

private structure ModBuilder where
  count    : Nat
  revIdx   : List (String × Nat)
  revItems : List (String × KThmEntry)

private def ModBuilder.empty : ModBuilder := ⟨0, [], []⟩

private def findIdxRev (nm : String) : List (String × Nat) → Nat
  | []              => 0
  | (x, idx) :: xs  => if x == nm then idx else findIdxRev nm xs

private def ModBuilder.lem (b : ModBuilder) (nm : String) (args : List KTm) : KProof :=
  .lemma (findIdxRev nm b.revIdx) args

private def ModBuilder.add (b : ModBuilder) (nm : String) (ctx : Ctx) (goal : KFm) (prf : KProof) : ModBuilder :=
  let e : KThmEntry := { ctx := ctx, goal := goal, budget := some Footprint.muIPV, proof := prf }
  ⟨b.count + 1, (nm, b.count) :: b.revIdx, (nm, e) :: b.revItems⟩

private def getEntrySpec? : List KThmEntry → Nat → Option (Ctx × KFm × Option Footprint)
  | [], _          => none
  | e :: _, 0      => some (e.ctx, e.goal, e.budget)
  | _ :: es, n + 1 => getEntrySpec? es n

private theorem moduleValid_get_spec :
    ∀ (es : List KThmEntry) (n : Nat) (ctx : Ctx) (goal : KFm) (fp : Footprint),
      ModuleValid es →
      getEntrySpec? es n = some (ctx, goal, some fp) →
      NDPrv fp ctx [] goal
  | [], _, _, _, _, _, hget => by simp [getEntrySpec?] at hget
  | _ :: _, 0, _, _, _, hm, hget => by
      simp only [getEntrySpec?, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl, hfp⟩
      have h1 := hm.1
      simp only [hfp] at h1
      exact h1.2.2
  | _ :: es, n + 1, ctx, goal, fp, hm, hget =>
      moduleValid_get_spec es n ctx goal fp hm.2 hget

private def firstFailingGo (env : List EnvEntry) : List (String × KThmEntry) → Option String
  | [] => none
  | (nm, e) :: rest =>
      match checkEntry env e with
      | some item => firstFailingGo (env ++ [item]) rest
      | none      => some nm

private theorem firstFailingGo_sound :
    ∀ (nes : List (String × KThmEntry)) (env : List EnvEntry),
      firstFailingGo env nes = none →
      checkModuleGo env (nes.map Prod.snd) = true
  | [], _, _ => rfl
  | (_, e) :: rest, env, h => by
      simp only [firstFailingGo] at h
      simp only [List.map, checkModuleGo]
      cases hchk : checkEntry env e with
      | none => simp [hchk] at h
      | some item =>
          simp only [hchk] at h
          exact firstFailingGo_sound rest (env ++ [item]) h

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

private def mkLeTrans (b : ModBuilder) (x y z : KTm) (pXY pYZ : KProof) : KProof :=
  .impE (.impE (b.lem "le_trans" [x, y, z]) pXY) pYZ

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

-- Proves `x <= ktmAddConst d x`
private def mkLeAddConst (b : ModBuilder) (x : KTm) : Nat → KProof
  | 0     => (mkSubReflOfTy tyN1 x).getD .topI
  | d + 1 =>
      let prev := ktmAddConst d x
      mkLeTrans b x prev (ktmSucc prev) (mkLeAddConst b x d) (b.lem "le_succ" [prev])

-- ============================================================================
-- Part 3: Ground Boolean Evaluator & Truth-Table Prover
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
-- Part 4: Closed-Type `map` Identity & List Iterator Unfolding Combinators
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
          -- Base case: ktmZeroN1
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
          -- Step case: ktmSucc (.var 0) in tyN1 :: G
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

-- Reduces `iterStepCand (fList elt) sig (inl unit) (.case (.var 0) nilVal consBr) bound` to `nilVal`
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

-- Reduces `iterStepCand (fList elt) sig (inr (pair c rest)) step bound` to `fCur c rec`,
-- where `fShift` is `fCur` with any captured outer context variables shifted once (`ktmShift`).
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
-- Part 5: Section 1 — N1 Arithmetic & Order Lemmas
-- ============================================================================

private def buildN1Theory : ModBuilder :=
  let b := ModBuilder.empty
  -- 1. add_zero_r : [m] |- m + 0 = m
  let b :=
    let m := KTm.var 0
    let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
    let pBase := KProof.ax (.n1AddZero ktmZeroN1)
    let k := KTm.var 0
    let pSucc := mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1)
      (.ax (.n1AddSucc k ktmZeroN1))
      (mkCongClosed1 tyN1 ktmSucc (.add k ktmZeroN1) (.hyp 0))
    b.add "add_zero_r" [tyN1] (.eq tyN1 (.add m ktmZeroN1) m)
      ((mkN1Ind m phi pBase pSucc).getD .topI)
  -- 2. add_succ_r : [m, n] |- m + succ(n) = succ(m + n)
  let b :=
    let m := KTm.var 0
    let n := KTm.var 1
    let nS := KTm.var 2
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
    b.add "add_succ_r" [tyN1, tyN1] (.eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n)))
      ((mkN1Ind m phi pBase pSucc).getD .topI)
  -- 3. add_comm : [m, n] |- m + n = n + m
  let b :=
    let m := KTm.var 0
    let n := KTm.var 1
    let nS := KTm.var 2
    let phi := KFm.eq tyN1 (.add (.var 0) nS) (.add nS (.var 0))
    let pBase := mkEqTrans tyN1 (.add ktmZeroN1 n)
      (.ax (.n1AddZero n))
      (mkEqSym tyN1 (.add n ktmZeroN1) (b.lem "add_zero_r" [n]))
    let k := KTm.var 0
    let pSucc := mkEqChain tyN1 (.add (ktmSucc k) nS)
      [ .ax (.n1AddSucc k nS)
      , mkCongClosed1 tyN1 ktmSucc (.add k nS) (.hyp 0)
      , mkEqSym tyN1 (.add nS (ktmSucc k)) (b.lem "add_succ_r" [nS, k]) ]
    b.add "add_comm" [tyN1, tyN1] (.eq tyN1 (.add m n) (.add n m))
      ((mkN1Ind m phi pBase pSucc).getD .topI)
  -- 4. add_assoc : [x, y, z] |- (x + y) + z = x + (y + z)
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let z := KTm.var 2
    let yS := KTm.var 2
    let zS := KTm.var 3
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
    b.add "add_assoc" [tyN1, tyN1, tyN1] (.eq tyN1 (.add (.add x y) z) (.add x (.add y z)))
      ((mkN1Ind x phi pBase pSucc).getD .topI)
  -- 5. add_left_comm : [x, y, z] |- x + (y + z) = y + (x + z)
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let z := KTm.var 2
    let prf := mkEqChain tyN1 (.add x (.add y z))
      [ mkEqSym tyN1 (.add (.add x y) z) (b.lem "add_assoc" [x, y, z])
      , mkCong tyN1 (.add (.var 0) (ktmShift z)) (.add x y) (b.lem "add_comm" [x, y])
      , b.lem "add_assoc" [y, x, z] ]
    b.add "add_left_comm" [tyN1, tyN1, tyN1] (.eq tyN1 (.add x (.add y z)) (.add y (.add x z))) prf
  -- 6. mul_zero_r : [m] |- m * 0 = 0
  let b :=
    let m := KTm.var 0
    let phi := KFm.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1
    let pBase := KProof.ax (.n1MulZero ktmZeroN1)
    let k := KTm.var 0
    let pSucc := mkEqChain tyN1 (.mul (ktmSucc k) ktmZeroN1)
      [ .ax (.n1MulSucc k ktmZeroN1)
      , .ax (.n1AddZero (.mul k ktmZeroN1))
      , .hyp 0 ]
    b.add "mul_zero_r" [tyN1] (.eq tyN1 (.mul m ktmZeroN1) ktmZeroN1)
      ((mkN1Ind m phi pBase pSucc).getD .topI)
  -- 7. mul_succ_r : [m, n] |- m * succ(n) = m + m * n
  let b :=
    let m := KTm.var 0
    let n := KTm.var 1
    let nS := KTm.var 2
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
      , mkCongClosed1 tyN1 ktmSucc (.add nS (.add k kn)) (b.lem "add_left_comm" [nS, k, kn])
      , mkEqSym tyN1 (.add (ktmSucc k) (.add nS kn)) (.ax (.n1AddSucc k (.add nS kn)))
      , mkCong tyN1 (.add (ktmShift (ktmSucc k)) (.var 0)) (.add nS kn)
          (mkEqSym tyN1 (.mul (ktmSucc k) nS) (.ax (.n1MulSucc k nS))) ]
    b.add "mul_succ_r" [tyN1, tyN1] (.eq tyN1 (.mul m (ktmSucc n)) (.add m (.mul m n)))
      ((mkN1Ind m phi pBase pSucc).getD .topI)
  -- 8. mul_comm : [m, n] |- m * n = n * m
  let b :=
    let m := KTm.var 0
    let n := KTm.var 1
    let nS := KTm.var 2
    let phi := KFm.eq tyN1 (.mul (.var 0) nS) (.mul nS (.var 0))
    let pBase := mkEqTrans tyN1 (.mul ktmZeroN1 n)
      (.ax (.n1MulZero n))
      (mkEqSym tyN1 (.mul n ktmZeroN1) (b.lem "mul_zero_r" [n]))
    let k := KTm.var 0
    let pSucc := mkEqChain tyN1 (.mul (ktmSucc k) nS)
      [ .ax (.n1MulSucc k nS)
      , mkCong tyN1 (.add (ktmShift nS) (.var 0)) (.mul k nS) (.hyp 0)
      , mkEqSym tyN1 (.mul nS (ktmSucc k)) (b.lem "mul_succ_r" [nS, k]) ]
    b.add "mul_comm" [tyN1, tyN1] (.eq tyN1 (.mul m n) (.mul n m))
      ((mkN1Ind m phi pBase pSucc).getD .topI)
  -- 9. mul_add_distr_r : [x, y, z] |- (x + y) * z = x * z + y * z
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let z := KTm.var 2
    let yS := KTm.var 2
    let zS := KTm.var 3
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
          (b.lem "add_assoc" [zS, .mul k zS, .mul yS zS])
      , mkCong tyN1 (.add (.var 0) (ktmShift (.mul yS zS))) (.add zS (.mul k zS))
          (mkEqSym tyN1 (.mul (ktmSucc k) zS) (.ax (.n1MulSucc k zS))) ]
    b.add "mul_add_distr_r" [tyN1, tyN1, tyN1]
      (.eq tyN1 (.mul (.add x y) z) (.add (.mul x z) (.mul y z)))
      ((mkN1Ind x phi pBase pSucc).getD .topI)
  -- 10. mul_assoc : [x, y, z] |- (x * y) * z = x * (y * z)
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let z := KTm.var 2
    let yS := KTm.var 2
    let zS := KTm.var 3
    let phi := KFm.eq tyN1 (.mul (.mul (.var 0) yS) zS) (.mul (.var 0) (.mul yS zS))
    let pBase := mkEqChain tyN1 (.mul (.mul ktmZeroN1 y) z)
      [ mkCong tyN1 (.mul (.var 0) (ktmShift z)) (.mul ktmZeroN1 y) (.ax (.n1MulZero y))
      , .ax (.n1MulZero z)
      , mkEqSym tyN1 (.mul ktmZeroN1 (.mul y z)) (.ax (.n1MulZero (.mul y z))) ]
    let k := KTm.var 0
    let pSucc := mkEqChain tyN1 (.mul (.mul (ktmSucc k) yS) zS)
      [ mkCong tyN1 (.mul (.var 0) (ktmShift zS)) (.mul (ktmSucc k) yS) (.ax (.n1MulSucc k yS))
      , b.lem "mul_add_distr_r" [yS, .mul k yS, zS]
      , mkCong tyN1 (.add (ktmShift (.mul yS zS)) (.var 0)) (.mul (.mul k yS) zS) (.hyp 0)
      , mkEqSym tyN1 (.mul (ktmSucc k) (.mul yS zS)) (.ax (.n1MulSucc k (.mul yS zS))) ]
    b.add "mul_assoc" [tyN1, tyN1, tyN1]
      (.eq tyN1 (.mul (.mul x y) z) (.mul x (.mul y z)))
      ((mkN1Ind x phi pBase pSucc).getD .topI)
  -- 11. le_succ : [x] |- x <= succ(x)
  let b :=
    let x := KTm.var 0
    let s3r := KProof.ax (.s3R .one x x)
    let xRefl := (mkSubReflOfTy tyN1 x).getD .topI
    let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot xRefl)
    let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
    let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
    b.add "le_succ" [tyN1] (.sub tyN1 tyN1 x (ktmSucc x)) prf
  -- 12. le_zero : [n] |- 0 <= n
  let b :=
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
    let pBase := (mkSubReflOfTy tyN1 ktmZeroN1).getD .topI
    let k := KTm.var 0
    let pSucc := KProof.impE (.ax (.s5Trans ktmZeroN1 k (ktmSucc k)))
      (.andI (.hyp 0) (b.lem "le_succ" [k]))
    b.add "le_zero" [tyN1] (.sub tyN1 tyN1 ktmZeroN1 n)
      ((mkN1Ind n phi pBase pSucc).getD .topI)
  -- 13. le_trans : [x, y, z] |- x <= y -> y <= z -> x <= z
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let z := KTm.var 2
    let prf := KProof.impI (.sub tyN1 tyN1 x y)
      (.impI (.sub tyN1 tyN1 y z)
        (.impE (.ax (.s5Trans x y z)) (.andI (.hyp 1) (.hyp 0))))
    b.add "le_trans" [tyN1, tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 x y) (.imp (.sub tyN1 tyN1 y z) (.sub tyN1 tyN1 x z))) prf
  -- 14. succ_le_mono_swap & succ_le_mono : [m, n] |- m <= n -> succ(m) <= succ(n)
  let b :=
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
      let brSub := KProof.impE (.ax (.s5Trans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))))
        (.andI (.impE (.hyp 3) (.hyp 0)) (b.lem "le_succ" [ktmSucc k]))
      .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq (.orE hOr2 brBot brSub))
    let b1 := b.add "succ_le_mono_swap" [tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0))))
      ((mkN1Ind (.var 0) phi pBase pSucc).getD .topI)
    b1.add "succ_le_mono" [tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))))
      (b1.lem "succ_le_mono_swap" [.var 1, .var 0])
  -- 15. le_add_l : [x, y] |- y <= x + y
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let yS := KTm.var 2
    let phi := KFm.sub tyN1 tyN1 yS (.add (.var 0) yS)
    let pBase := mkLeEqSub y y (.add ktmZeroN1 y)
      ((mkSubReflOfTy tyN1 y).getD .topI)
      (mkEqSym tyN1 (.add ktmZeroN1 y) (.ax (.n1AddZero y)))
    let k := KTm.var 0
    let pStep1 := mkLeTrans b yS (.add k yS) (ktmSucc (.add k yS))
      (.hyp 0) (b.lem "le_succ" [.add k yS])
    let pSucc := mkLeEqSub yS (ktmSucc (.add k yS)) (.add (ktmSucc k) yS)
      pStep1 (mkEqSym tyN1 (.add (ktmSucc k) yS) (.ax (.n1AddSucc k yS)))
    b.add "le_add_l" [tyN1, tyN1] (.sub tyN1 tyN1 y (.add x y))
      ((mkN1Ind x phi pBase pSucc).getD .topI)
  -- 16. le_add_r : [x, y] |- x <= x + y
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let prf := mkLeEqSub x (.add y x) (.add x y)
      (b.lem "le_add_l" [y, x]) (b.lem "add_comm" [y, x])
    b.add "le_add_r" [tyN1, tyN1] (.sub tyN1 tyN1 x (.add x y)) prf
  -- 17. add_le_mono_r : [x, y, z] |- y <= z -> x + y <= x + z
  let b :=
    let x := KTm.var 0
    let y := KTm.var 1
    let z := KTm.var 2
    let yS := KTm.var 2
    let zS := KTm.var 3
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
      let hSucc := KProof.impE (b.lem "succ_le_mono" [.add k yS, .add k zS]) hIH
      mkSubEqLe (.add (ktmSucc k) yS) (ktmSucc (.add k yS)) (.add (ktmSucc k) zS)
        (.ax (.n1AddSucc k yS))
        (mkLeEqSub (ktmSucc (.add k yS)) (ktmSucc (.add k zS)) (.add (ktmSucc k) zS)
          hSucc (mkEqSym tyN1 (.add (ktmSucc k) zS) (.ax (.n1AddSucc k zS))))
    let pSucc := KProof.impI (.sub tyN1 tyN1 yS zS) pSuccBody
    b.add "add_le_mono_r" [tyN1, tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 y z) (.sub tyN1 tyN1 (.add x y) (.add x z)))
      ((mkN1Ind x phi pBase pSucc).getD .topI)
  -- 18. add_le_mono : [x1, x2, y1, y2] |- x1 <= x2 -> y1 <= y2 -> x1 + y1 <= x2 + y2
  let b :=
    let x1 := KTm.var 0
    let x2 := KTm.var 1
    let y1 := KTm.var 2
    let y2 := KTm.var 3
    let body :=
      let h1 := KProof.impE (b.lem "add_le_mono_r" [x1, y1, y2]) (.hyp 0) -- x1 + y1 <= x1 + y2
      let h2raw := KProof.impE (b.lem "add_le_mono_r" [y2, x1, x2]) (.hyp 1) -- y2 + x1 <= y2 + x2
      let h2 := mkSubEqLe (.add x1 y2) (.add y2 x1) (.add x2 y2)
        (b.lem "add_comm" [x1, y2])
        (mkLeEqSub (.add y2 x1) (.add y2 x2) (.add x2 y2) h2raw (b.lem "add_comm" [y2, x2]))
      mkLeTrans b (.add x1 y1) (.add x1 y2) (.add x2 y2) h1 h2
    b.add "add_le_mono" [tyN1, tyN1, tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 x1 x2) (.imp (.sub tyN1 tyN1 y1 y2) (.sub tyN1 tyN1 (.add x1 y1) (.add x2 y2))))
      (.impI (.sub tyN1 tyN1 x1 x2) (.impI (.sub tyN1 tyN1 y1 y2) body))
  -- 19. mul_le_mono_l : [c, x, y] |- x <= y -> c * x <= c * y
  let b :=
    let c := KTm.var 0
    let x := KTm.var 1
    let y := KTm.var 2
    let xS := KTm.var 2
    let yS := KTm.var 3
    let phi := KFm.imp (.sub tyN1 tyN1 xS yS) (.sub tyN1 tyN1 (.mul (.var 0) xS) (.mul (.var 0) yS))
    let pBase := KProof.impI (.sub tyN1 tyN1 x y)
      (mkSubEqLe (.mul ktmZeroN1 x) ktmZeroN1 (.mul ktmZeroN1 y)
        (.ax (.n1MulZero x)) (b.lem "le_zero" [.mul ktmZeroN1 y]))
    let k := KTm.var 0
    let pSuccBody :=
      let hIH := KProof.impE (.hyp 1) (.hyp 0)
      let hAdd := KProof.impE (.impE (b.lem "add_le_mono" [xS, yS, .mul k xS, .mul k yS]) (.hyp 0)) hIH
      mkSubEqLe (.mul (ktmSucc k) xS) (.add xS (.mul k xS)) (.mul (ktmSucc k) yS)
        (.ax (.n1MulSucc k xS))
        (mkLeEqSub (.add xS (.mul k xS)) (.add yS (.mul k yS)) (.mul (ktmSucc k) yS)
          hAdd (mkEqSym tyN1 (.mul (ktmSucc k) yS) (.ax (.n1MulSucc k yS))))
    let pSucc := KProof.impI (.sub tyN1 tyN1 xS yS) pSuccBody
    b.add "mul_le_mono_l" [tyN1, tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 x y) (.sub tyN1 tyN1 (.mul c x) (.mul c y)))
      ((mkN1Ind c phi pBase pSucc).getD .topI)
  -- 20. succ_ne_zero : [n] |- ~(succ(n) = 0)
  let b :=
    let n := KTm.var 0
    let outTy := Ty.sum .one tyN1
    let pOut := mkCong outTy (.out (.var 0)) (ktmSucc n) (.hyp 0)
    let pChain := mkEqChain outTy (.inl .one tyN1 .unit)
      [ mkEqSym outTy (.out ktmZeroN1) (.ax (.d4Beta fN1 (.inl .one tyN1 .unit)))
      , mkEqSym outTy (.out (ktmSucc n)) pOut
      , .ax (.d4Beta fN1 (.inr .one tyN1 n)) ]
    let pBot := KProof.impE (.ax (.d3Disj .unit n)) pChain
    b.add "succ_ne_zero" [tyN1] (kfmNot (.eq tyN1 (ktmSucc n) ktmZeroN1))
      (.impI (.eq tyN1 (ktmSucc n) ktmZeroN1) pBot)
  -- 21. n_le_norm : [n] |- n <= |n|
  let b :=
    let n := KTm.var 0
    let phi := KFm.sub tyN1 tyN1 (.var 0) (.norm (.var 0))
    let pBase := b.lem "le_zero" [.norm ktmZeroN1]
    let k := KTm.var 0
    let pNormSucc := mkEqTrans tyN1 (.norm (ktmSucc k))
      (.ax (.n2In fN1 (.inr .one tyN1 k)))
      (mkCongClosed1 tyN1 ktmSucc (.norm (.inr .one tyN1 k)) (.ax (.n2Inr .one k)))
    let p1 := KProof.impE (b.lem "succ_le_mono" [k, .norm k]) (.hyp 0)
    let p2 := mkLeTrans b (ktmSucc k) (ktmSucc (.norm k)) (ktmSucc (ktmSucc (.norm k)))
      p1 (b.lem "le_succ" [ktmSucc (.norm k)])
    let pSucc := mkLeEqSub (ktmSucc k) (ktmSucc (ktmSucc (.norm k))) (.norm (ktmSucc k))
      p2 (mkEqSym tyN1 (.norm (ktmSucc k)) pNormSucc)
    b.add "n_le_norm" [tyN1] (.sub tyN1 tyN1 n (.norm n))
      ((mkN1Ind n phi pBase pSucc).getD .topI)
  b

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

private def buildNormTheory (b0 : ModBuilder) : ModBuilder :=
  let b := b0
  -- norm_zero_eq_3 : [] |- |0| = 3
  let b := b.add "norm_zero_eq_3" [] (.eq tyN1 (.norm ktmZeroN1) (ktmNat 3))
    (mkNormInInlUnitEq3 fN1 tyN1)
  -- norm_nil_two : [] |- |nil[Two]| = 3
  let b := b.add "norm_nil_two" [] (.eq tyN1 (.norm (ktmNil tyTwo)) (ktmNat 3))
    (mkNormInInlUnitEq3 (fList tyTwo) (.prod tyTwo tyW2))
  -- norm_nil_con : [] |- |nil[Con2_4]| = 3
  let b := b.add "norm_nil_con" [] (.eq tyN1 (.norm (ktmNil tyCon2_4)) (ktmNat 3))
    (mkNormInInlUnitEq3 (fList tyCon2_4) (.prod tyCon2_4 tyCSP2_4))
  -- three_le_norm_n1 : [n] |- 3 <= |n|
  let b :=
    let n := KTm.var 0
    let pMono := KProof.impE (.ax (.s5NormMono ktmZeroN1 n)) (b.lem "le_zero" [n])
    b.add "three_le_norm_n1" [tyN1] (.sub tyN1 tyN1 (ktmNat 3) (.norm n))
      (mkRwLeL (.norm ktmZeroN1) (.norm n) (b.lem "norm_zero_eq_3" []) pMono)
  -- norm_ff_eq_2, norm_tt_eq_2, norm_two_eq_2, norm_two_le_tt
  let b :=
    let pFF := mkEqTrans tyN1 (.norm ktmFF) (.ax (.n2Inl .one .unit))
      (mkCongClosed1 tyN1 ktmSucc (.norm .unit) (.ax .n2Unit))
    let pTT := mkEqTrans tyN1 (.norm ktmTT) (.ax (.n2Inr .one .unit))
      (mkCongClosed1 tyN1 ktmSucc (.norm .unit) (.ax .n2Unit))
    let b := b.add "norm_ff_eq_2" [] (.eq tyN1 (.norm ktmFF) (ktmNat 2)) pFF
    let b := b.add "norm_tt_eq_2" [] (.eq tyN1 (.norm ktmTT) (ktmNat 2)) pTT
    let motive := KFm.eq tyN1 (.norm (.var 0)) (ktmNat 2)
    let b := b.add "norm_two_eq_2" [tyTwo] (.eq tyN1 (.norm (.var 0)) (ktmNat 2))
      (mkTwoCases (.var 0) motive (b.lem "norm_ff_eq_2" []) (b.lem "norm_tt_eq_2" []))
    let pLeTT := mkSubEqLe (.norm (.var 0)) (ktmNat 2) (.norm ktmTT)
      (b.lem "norm_two_eq_2" [.var 0])
      (mkLeEqSub (ktmNat 2) (ktmNat 2) (.norm ktmTT)
        ((mkSubReflOfTy tyN1 (ktmNat 2)).getD .topI)
        (mkEqSym tyN1 (.norm ktmTT) (b.lem "norm_tt_eq_2" [])))
    b.add "norm_two_le_tt" [tyTwo] (.sub tyN1 tyN1 (.norm (.var 0)) (.norm ktmTT)) pLeTT
  -- norm_cons_w2 : [bit : tyTwo, r : tyW2] |- |cons(bit, r)| = 5 + |r|
  let b :=
    let bit := KTm.var 0
    let r := KTm.var 1
    let p1 := mkNormConsEq tyTwo bit r -- succ^3 (|bit| + |r|)
    let pBit := mkCong tyN1 (ktmAddConst 3 (.add (.var 0) (ktmShift (.norm r))))
      (.norm bit) (b.lem "norm_two_eq_2" [bit])
    let p2Plus := mkCongClosed1 tyN1 (ktmAddConst 3) (.add (ktmNat 2) (.norm r))
      (mkNatPlusTmEq 2 (.norm r))
    let p5Plus := mkEqSym tyN1 (.add (ktmNat 5) (.norm r)) (mkNatPlusTmEq 5 (.norm r))
    b.add "norm_cons_w2" [tyTwo, tyW2]
      (.eq tyN1 (.norm (ktmCons tyTwo bit r)) (.add (ktmNat 5) (.norm r)))
      (mkEqChain tyN1 (.norm (ktmCons tyTwo bit r)) [p1, pBit, p2Plus, p5Plus])
  -- norm_rest_le_cons_w2 : [bit : tyTwo, r : tyW2] |- |r| <= |cons(bit, r)|
  let b :=
    let bit := KTm.var 0
    let r := KTm.var 1
    let prf := mkLeEqSub (.norm r) (.add (ktmNat 5) (.norm r)) (.norm (ktmCons tyTwo bit r))
      (b.lem "le_add_l" [ktmNat 5, .norm r])
      (mkEqSym tyN1 (.norm (ktmCons tyTwo bit r)) (b.lem "norm_cons_w2" [bit, r]))
    b.add "norm_rest_le_cons_w2" [tyTwo, tyW2]
      (.sub tyN1 tyN1 (.norm r) (.norm (ktmCons tyTwo bit r))) prf
  -- succ_norm_le_cons_w2 : [x : tyN1, bit : tyTwo, r : tyW2] |- x <= |r| -> |succ_val|?
  -- Wait: for w2_len/count_ff: |succ(acc)| = succ(succ(|acc|)) = 2 + |acc| <= 5 + |r| = |cons(bit, r)|!
  let b :=
    let acc := KTm.var 0
    let bit := KTm.var 1
    let r := KTm.var 2
    let pNormSucc := mkEqChain tyN1 (.norm (ktmSucc acc))
      [ .ax (.n2In fN1 (.inr .one tyN1 acc))
      , mkCongClosed1 tyN1 ktmSucc (.norm (.inr .one tyN1 acc)) (.ax (.n2Inr .one acc))
      , mkEqSym tyN1 (.add (ktmNat 2) (.norm acc)) (mkNatPlusTmEq 2 (.norm acc)) ]
    let p2Le5 := mkLeEqSub (ktmNat 2) (ktmAddConst 3 (ktmNat 2)) (ktmNat 5)
      (mkLeAddConst b (ktmNat 2) 3) (.eqI (ktmNat 5))
    let pMono := KProof.impE (.impE (b.lem "add_le_mono" [ktmNat 2, ktmNat 5, .norm acc, .norm r]) p2Le5) (.hyp 0)
    let pBody := mkSubEqLe (.norm (ktmSucc acc)) (.add (ktmNat 2) (.norm acc)) (.norm (ktmCons tyTwo bit r))
      pNormSucc
      (mkLeEqSub (.add (ktmNat 2) (.norm acc)) (.add (ktmNat 5) (.norm r)) (.norm (ktmCons tyTwo bit r))
        pMono (mkEqSym tyN1 (.norm (ktmCons tyTwo bit r)) (b.lem "norm_cons_w2" [bit, r])))
    b.add "norm_succ_le_cons_w2" [tyN1, tyTwo, tyW2]
      (.imp (.sub tyN1 tyN1 (.norm acc) (.norm r))
            (.sub tyN1 tyN1 (.norm (ktmSucc acc)) (.norm (ktmCons tyTwo bit r))))
      (.impI (.sub tyN1 tyN1 (.norm acc) (.norm r)) pBody)
  -- norm_case_ff_le_cons_w2 : [acc : tyN1, bit : tyTwo, r : tyW2] |- |acc| <= |r| -> |.case bit (succ acc) acc| <= |cons(bit, r)|
  let b :=
    let acc := KTm.var 0
    let bit := KTm.var 1
    let r := KTm.var 2
    let caseTm := KTm.case bit (ktmSucc (ktmShift acc)) (ktmShift acc)
    let goal := KFm.imp (.sub tyN1 tyN1 (.norm acc) (.norm r))
      (.sub tyN1 tyN1 (.norm caseTm) (.norm (ktmCons tyTwo bit r)))
    let motive := abstractVar 1 goal
    let caseFF := KTm.case ktmFF (ktmSucc (ktmShift acc)) (ktmShift acc)
    let pBetaFF := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift acc)) (ktmShift acc))
    let pFF := KProof.impI (.sub tyN1 tyN1 (.norm acc) (.norm r))
      (mkSubEqLe (.norm caseFF) (.norm (ktmSucc acc)) (.norm (ktmCons tyTwo ktmFF r))
        (mkCongClosed1 tyN1 .norm caseFF pBetaFF)
        (.impE (b.lem "norm_succ_le_cons_w2" [acc, ktmFF, r]) (.hyp 0)))
    let caseTT := KTm.case ktmTT (ktmSucc (ktmShift acc)) (ktmShift acc)
    let pBetaTT := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift acc)) (ktmShift acc))
    let pTT := KProof.impI (.sub tyN1 tyN1 (.norm acc) (.norm r))
      (mkSubEqLe (.norm caseTT) (.norm acc) (.norm (ktmCons tyTwo ktmTT r))
        (mkCongClosed1 tyN1 .norm caseTT pBetaTT)
        (mkLeTrans b (.norm acc) (.norm r) (.norm (ktmCons tyTwo ktmTT r))
          (.hyp 0) (b.lem "norm_rest_le_cons_w2" [ktmTT, r])))
    b.add "norm_case_le_cons_w2" [tyN1, tyTwo, tyW2] goal
      (mkTwoCases bit motive pFF pTT)
  -- ge13_norm_con : [c : tyCon2_4] |- 13 <= |c|
  let b :=
    let c := KTm.var 0
    let ij := KTm.fst c
    let dd := KTm.snd c
    let i := KTm.fst ij
    let j := KTm.snd ij
    let d1 := KTm.fst dd
    let d2 := KTm.snd dd
    -- |ij| = succ(|i| + |j|) >= 7
    let pNormIJ := mkEqTrans tyN1 (.norm ij)
      (mkCongClosed1 tyN1 .norm ij (.ax (.d2Eta ij)))
      (.ax (.n2Pair i j))
    let p6LeIJ := mkSubEqLe (ktmNat 6) (.add (ktmNat 3) (ktmNat 3)) (.add (.norm i) (.norm j))
      (mkEqSym tyN1 (.add (ktmNat 3) (ktmNat 3)) (mkNatPlusTmEq 3 (ktmNat 3)))
      (.impE (.impE (b.lem "add_le_mono" [ktmNat 3, .norm i, ktmNat 3, .norm j])
        (b.lem "three_le_norm_n1" [i])) (b.lem "three_le_norm_n1" [j]))
    let p7LeNormIJ := mkLeEqSub (ktmNat 7) (ktmSucc (.add (.norm i) (.norm j))) (.norm ij)
      (.impE (b.lem "succ_le_mono" [ktmNat 6, .add (.norm i) (.norm j)]) p6LeIJ)
      (mkEqSym tyN1 (.norm ij) pNormIJ)
    -- |dd| = succ(|d1| + |d2|) = 5
    let pNormDD := mkEqChain tyN1 (.norm dd)
      [ mkCongClosed1 tyN1 .norm dd (.ax (.d2Eta dd))
      , .ax (.n2Pair d1 d2)
      , mkCongClosed1 tyN1 ktmSucc (.add (.norm d1) (.norm d2))
          (mkCongClosed2 tyN1 .add (.norm d1) (ktmNat 2) (.norm d2) (ktmNat 2)
            (b.lem "norm_two_eq_2" [d1]) (b.lem "norm_two_eq_2" [d2]))
      , mkCongClosed1 tyN1 ktmSucc (.add (ktmNat 2) (ktmNat 2)) (mkNatPlusTmEq 2 (ktmNat 2)) ]
    let p5LeNormDD := mkLeEqSub (ktmNat 5) (ktmNat 5) (.norm dd)
      ((mkSubReflOfTy tyN1 (ktmNat 5)).getD .topI) (mkEqSym tyN1 (.norm dd) pNormDD)
    -- |c| = succ(|ij| + |dd|) >= 13
    let pNormC := mkEqTrans tyN1 (.norm c)
      (mkCongClosed1 tyN1 .norm c (.ax (.d2Eta c)))
      (.ax (.n2Pair ij dd))
    let p12Le := mkSubEqLe (ktmNat 12) (.add (ktmNat 7) (ktmNat 5)) (.add (.norm ij) (.norm dd))
      (mkEqSym tyN1 (.add (ktmNat 7) (ktmNat 5)) (mkNatPlusTmEq 7 (ktmNat 5)))
      (.impE (.impE (b.lem "add_le_mono" [ktmNat 7, .norm ij, ktmNat 5, .norm dd]) p7LeNormIJ) p5LeNormDD)
    let p13Le := mkLeEqSub (ktmNat 13) (ktmSucc (.add (.norm ij) (.norm dd))) (.norm c)
      (.impE (b.lem "succ_le_mono" [ktmNat 12, .add (.norm ij) (.norm dd)]) p12Le)
      (mkEqSym tyN1 (.norm c) pNormC)
    b.add "ge13_norm_con" [tyCon2_4] (.sub tyN1 tyN1 (ktmNat 13) (.norm c)) p13Le
  -- ge16_norm_cons_con : [c : tyCon2_4, rest : tyCSP2_4] |- 16 + |rest| <= |cons(c, rest)|
  let b :=
    let c := KTm.var 0
    let rest := KTm.var 1
    let nc := KTm.norm c
    let nr := KTm.norm rest
    let pCons := mkNormConsEq tyCon2_4 c rest -- succ^3 (|c| + |rest|)
    let pShiftSucc3 := mkEqChain tyN1 (.add (ktmAddConst 3 nc) nr)
      [ .ax (.n1AddSucc (ktmAddConst 2 nc) nr)
      , mkCongClosed1 tyN1 ktmSucc (.add (ktmAddConst 2 nc) nr) (.ax (.n1AddSucc (ktmSucc nc) nr))
      , mkCongClosed1 tyN1 (ktmAddConst 2) (.add (ktmSucc nc) nr) (.ax (.n1AddSucc nc nr))
      , mkEqSym tyN1 (.norm (ktmCons tyCon2_4 c rest)) pCons ]
    let p14 := KProof.impE (b.lem "succ_le_mono" [ktmNat 13, nc]) (b.lem "ge13_norm_con" [c])
    let p15 := KProof.impE (b.lem "succ_le_mono" [ktmNat 14, ktmSucc nc]) p14
    let p16 := KProof.impE (b.lem "succ_le_mono" [ktmNat 15, ktmAddConst 2 nc]) p15
    let nrRefl := (mkSubReflOfTy tyN1 nr).getD .topI
    let pAdd := KProof.impE (.impE (b.lem "add_le_mono" [ktmNat 16, ktmAddConst 3 nc, nr, nr]) p16) nrRefl
    b.add "ge16_norm_cons_con" [tyCon2_4, tyCSP2_4]
      (.sub tyN1 tyN1 (.add (ktmNat 16) nr) (.norm (ktmCons tyCon2_4 c rest)))
      (mkLeEqSub (.add (ktmNat 16) nr) (.add (ktmAddConst 3 nc) nr) (.norm (ktmCons tyCon2_4 c rest)) pAdd pShiftSucc3)
  -- norm_rest_le_cons_con : [c : tyCon2_4, rest : tyCSP2_4] |- |rest| <= |cons(c, rest)|
  let b :=
    let c := KTm.var 0
    let rest := KTm.var 1
    let nr := KTm.norm rest
    let prf := mkLeTrans b nr (.add (ktmNat 16) nr) (.norm (ktmCons tyCon2_4 c rest))
      (b.lem "le_add_l" [ktmNat 16, nr]) (b.lem "ge16_norm_cons_con" [c, rest])
    b.add "norm_rest_le_cons_con" [tyCon2_4, tyCSP2_4]
      (.sub tyN1 tyN1 nr (.norm (ktmCons tyCon2_4 c rest))) prf
  -- norm_cons1_le_cons_con : [bit : tyTwo, recW : tyW2, c : tyCon2_4, rest : tyCSP2_4] |-
  --   |recW| <= |rest| -> |cons(bit, recW)| <= |cons(c, rest)|
  let b :=
    let bit := KTm.var 0
    let recW := KTm.var 1
    let c := KTm.var 2
    let rest := KTm.var 3
    let p5Le16 := mkLeAddConst b (ktmNat 5) 11
    let p5Add := KProof.impE (.impE (b.lem "add_le_mono" [ktmNat 5, ktmNat 16, .norm recW, .norm rest]) p5Le16) (.hyp 0)
    let p1 := mkSubEqLe (.norm (ktmCons tyTwo bit recW)) (.add (ktmNat 5) (.norm recW)) (.add (ktmNat 16) (.norm rest))
      (b.lem "norm_cons_w2" [bit, recW]) p5Add
    let p2 := mkLeTrans b (.norm (ktmCons tyTwo bit recW)) (.add (ktmNat 16) (.norm rest)) (.norm (ktmCons tyCon2_4 c rest))
      p1 (b.lem "ge16_norm_cons_con" [c, rest])
    b.add "norm_cons1_le_cons_con" [tyTwo, tyW2, tyCon2_4, tyCSP2_4]
      (.imp (.sub tyN1 tyN1 (.norm recW) (.norm rest))
            (.sub tyN1 tyN1 (.norm (ktmCons tyTwo bit recW)) (.norm (ktmCons tyCon2_4 c rest))))
      (.impI (.sub tyN1 tyN1 (.norm recW) (.norm rest)) p2)
  -- norm_cons6_w2 : [b1..b6 : tyTwo, w : tyW2] |- |cons6(b1..b6, w)| = 30 + |w|
  let b :=
    let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
    let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5; let w := KTm.var 6
    let w6 := ktmCons tyTwo b6 w
    let w5 := ktmCons tyTwo b5 w6
    let w4 := ktmCons tyTwo b4 w5
    let w3 := ktmCons tyTwo b3 w4
    let w2 := ktmCons tyTwo b2 w3
    let w1 := ktmCons tyTwo b1 w2
    let stepCollapse (k : Nat) (bi wiNext : KTm) (pRec : KProof) : KProof :=
      -- |cons bi wiNext| = 5 + |wiNext| = 5 + (k + |w|) = (5 + k) + |w| = ktmNat (5+k) + |w|
      mkEqChain tyN1 (.norm (ktmCons tyTwo bi wiNext))
        [ b.lem "norm_cons_w2" [bi, wiNext]
        , mkCong tyN1 (.add (ktmNat 5) (.var 0)) (.norm wiNext) pRec
        , mkEqSym tyN1 (.add (.add (ktmNat 5) (ktmNat k)) (.norm w))
            (b.lem "add_assoc" [ktmNat 5, ktmNat k, .norm w])
        , mkCong tyN1 (.add (.var 0) (ktmShift (.norm w))) (.add (ktmNat 5) (ktmNat k))
            (mkNatPlusTmEq 5 (ktmNat k)) ]
    let p6 := b.lem "norm_cons_w2" [b6, w]
    let p5 := stepCollapse 5 b5 w6 p6
    let p4 := stepCollapse 10 b4 w5 p5
    let p3 := stepCollapse 15 b3 w4 p4
    let p2 := stepCollapse 20 b2 w3 p3
    let p1 := stepCollapse 25 b1 w2 p2
    b.add "norm_cons6_w2" [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2]
      (.eq tyN1 (.norm w1) (.add (ktmNat 30) (.norm w))) p1
  -- norm_cons6_le_2cons_con : [b1..b6 : tyTwo, recW : tyW2, c : tyCon2_4, rest : tyCSP2_4] |-
  --   |recW| <= |rest| + |rest| -> |cons6(b1..b6, recW)| <= |cons(c, rest)| + |cons(c, rest)|
  let b :=
    let b1 := KTm.var 0; let b2 := KTm.var 1; let b3 := KTm.var 2
    let b4 := KTm.var 3; let b5 := KTm.var 4; let b6 := KTm.var 5
    let recW := KTm.var 6; let c := KTm.var 7; let rest := KTm.var 8
    let nr := KTm.norm rest
    let nCons := KTm.norm (ktmCons tyCon2_4 c rest)
    let w1 := ktmCons tyTwo b1 (ktmCons tyTwo b2 (ktmCons tyTwo b3 (ktmCons tyTwo b4 (ktmCons tyTwo b5 (ktmCons tyTwo b6 recW)))))
    -- (16 + nr) + (16 + nr) = 16 + (nr + (16 + nr)) = 16 + (16 + (nr + nr)) = (16 + 16) + (nr + nr) = 32 + (nr + nr)
    let t16r := KTm.add (ktmNat 16) nr
    let pRearr := mkEqChain tyN1 (.add t16r t16r)
      [ b.lem "add_assoc" [ktmNat 16, nr, t16r]
      , mkCong tyN1 (.add (ktmNat 16) (.var 0)) (.add nr t16r)
          (b.lem "add_left_comm" [nr, ktmNat 16, nr])
      , mkEqSym tyN1 (.add (.add (ktmNat 16) (ktmNat 16)) (.add nr nr))
          (b.lem "add_assoc" [ktmNat 16, ktmNat 16, .add nr nr])
      , mkCong tyN1 (.add (.var 0) (ktmShift (.add nr nr))) (.add (ktmNat 16) (ktmNat 16))
          (mkNatPlusTmEq 16 (ktmNat 16)) ]
    let p16 := b.lem "ge16_norm_cons_con" [c, rest]
    let p32Le2Cons := mkRwLeL (.add t16r t16r) (.add nCons nCons) pRearr
      (.impE (.impE (b.lem "add_le_mono" [t16r, nCons, t16r, nCons]) p16) p16)
    let p30Le32 := mkLeAddConst b (ktmNat 30) 2
    let p30Add := KProof.impE (.impE (b.lem "add_le_mono" [ktmNat 30, ktmNat 32, .norm recW, .add nr nr]) p30Le32) (.hyp 0)
    let pW1Le32 := mkSubEqLe (.norm w1) (.add (ktmNat 30) (.norm recW)) (.add (ktmNat 32) (.add nr nr))
      (b.lem "norm_cons6_w2" [b1, b2, b3, b4, b5, b6, recW]) p30Add
    let pDone := mkLeTrans b (.norm w1) (.add (ktmNat 32) (.add nr nr)) (.add nCons nCons) pW1Le32 p32Le2Cons
    b.add "norm_cons6_le_2cons_con" [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyW2, tyCon2_4, tyCSP2_4]
      (.imp (.sub tyN1 tyN1 (.norm recW) (.add nr nr))
            (.sub tyN1 tyN1 (.norm w1) (.add nCons nCons)))
      (.impI (.sub tyN1 tyN1 (.norm recW) (.add nr nr)) pDone)
  b

-- ============================================================================
-- Part 7: Section 3 — Unfolding Equations for All 6 Recursive Functions
-- ============================================================================

-- Generic installer for 0-param (`w2_len`, `count_ff`) and 1-param (`eval_2csp4`, `eval_2csp4_dec`, `alpha_red`)
-- bounded list iterators.
private def installBoundedIter0 (b0 : ModBuilder) (prefixNm : String)
    (elt sig : Ty) (nilVal consBr : KTm) (fOp : KTm → KTm → KTm)
    (nilValNorm3Lem : String) (restLeConsLem : String)
    (mkStepLe : ModBuilder → KTm → KTm → KTm → KProof → KProof) : ModBuilder :=
  let b := b0
  let fBody := fList elt
  let listTy := tyList elt
  let step := KTm.case (.var 0) nilVal consBr
  let iterAt (cap xs : KTm) : KTm := .iter fBody sig xs step cap
  -- 1. <prefix>_at_nil : [cap : tyN1] |- iterAt cap nil = nilVal
  let b :=
    let cap := KTm.var 0
    let pNilLe := mkSubEqLe (.norm nilVal) (ktmNat 3) (.norm cap)
      (b.lem nilValNorm3Lem []) (b.lem "three_le_norm_n1" [cap])
    b.add (prefixNm ++ "_at_nil") [tyN1]
      (.eq sig (iterAt cap (ktmNil elt)) nilVal)
      (mkFireListIterNil elt sig nilVal consBr cap pNilLe)
  -- 2. <prefix>_at_bnd : [v : listTy, cap : tyN1] |- |v| <= cap -> |iterAt cap v| <= |v|
  let b :=
    let v := KTm.var 0
    let cap := KTm.var 1
    let goal := KFm.imp (.sub tyN1 tyN1 (.norm v) cap) (.sub tyN1 tyN1 (.norm (iterAt cap v)) (.norm v))
    let phi := abstractVar 0 goal
    -- pNil in [listTy, tyN1]
    let pNilEq := b.lem (prefixNm ++ "_at_nil") [cap]
    let pNilNorm := mkEqChain tyN1 (.norm (iterAt cap (ktmNil elt)))
      [ mkCongClosed1 tyN1 .norm (iterAt cap (ktmNil elt)) pNilEq
      , b.lem nilValNorm3Lem []
      , mkEqSym tyN1 (.norm (ktmNil elt)) (b.lem "norm_nil_two" []) ]
    let pNil := KProof.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap)
      (mkSubEqLe (.norm (iterAt cap (ktmNil elt))) (.norm (ktmNil elt)) (.norm (ktmNil elt))
        pNilNorm ((mkSubReflOfTy tyN1 (.norm (ktmNil elt))).getD .topI))
    -- pCons in [rest : listTy, h : elt, v : listTy, cap : tyN1], Hyp 0 : IH
    let rest := KTm.var 0; let h := KTm.var 1; let capC := KTm.var 3
    let consHR := ktmCons elt h rest
    let recTm := iterAt capC rest
    let pRestLeCap := mkLeTrans b (.norm rest) (.norm consHR) capC
      (b.lem restLeConsLem [h, rest]) (.hyp 0)
    let pIH := KProof.impE (.hyp 1) pRestLeCap
    let pStepLe := mkStepLe b recTm h rest pIH -- |fOp h recTm| <= |consHR|
    let pFLeCap := mkLeTrans b (.norm (fOp h recTm)) (.norm consHR) (.norm capC)
      pStepLe (mkLeTrans b (.norm consHR) capC (.norm capC) (.hyp 0) (b.lem "n_le_norm" [capC]))
    let pUnfold := mkFireListIterCons elt sig nilVal consBr fOp fOp h rest capC pFLeCap
    let pCons := KProof.impI (.sub tyN1 tyN1 (.norm consHR) capC)
      (mkSubEqLe (.norm (iterAt capC consHR)) (.norm (fOp h recTm)) (.norm consHR)
        (mkCongClosed1 tyN1 .norm (iterAt capC consHR) pUnfold) pStepLe)
    b.add (prefixNm ++ "_at_bnd") [listTy, tyN1] goal
      ((mkListInd elt v phi pNil pCons).getD .topI)
  -- 3. <prefix>_at_cons : [cap : tyN1, h : elt, rest : listTy] |- |cons(h, rest)| <= cap -> iterAt cap (cons(h, rest)) = fOp h (iterAt cap rest)
  let b :=
    let cap := KTm.var 0; let h := KTm.var 1; let rest := KTm.var 2
    let consHR := ktmCons elt h rest
    let recTm := iterAt cap rest
    let pRestLeCap := mkLeTrans b (.norm rest) (.norm consHR) cap
      (b.lem restLeConsLem [h, rest]) (.hyp 0)
    let pBnd := KProof.impE (b.lem (prefixNm ++ "_at_bnd") [rest, cap]) pRestLeCap
    let pStepLe := mkStepLe b recTm h rest pBnd
    let pFLeCap := mkLeTrans b (.norm (fOp h recTm)) (.norm consHR) (.norm cap)
      pStepLe (mkLeTrans b (.norm consHR) cap (.norm cap) (.hyp 0) (b.lem "n_le_norm" [cap]))
    let pUnfold := mkFireListIterCons elt sig nilVal consBr fOp fOp h rest cap pFLeCap
    b.add (prefixNm ++ "_at_cons") [tyN1, elt, listTy]
      (.imp (.sub tyN1 tyN1 (.norm consHR) cap) (.eq sig (iterAt cap consHR) (fOp h recTm)))
      (.impI (.sub tyN1 tyN1 (.norm consHR) cap) pUnfold)
  -- 4. <prefix>_at_inv : [v : listTy, cap1 : tyN1, cap2 : tyN1] |- |v| <= cap1 -> |v| <= cap2 -> iterAt cap1 v = iterAt cap2 v
  let b :=
    let v := KTm.var 0; let cap1 := KTm.var 1; let cap2 := KTm.var 2
    let goal := KFm.imp (.sub tyN1 tyN1 (.norm v) cap1)
      (.imp (.sub tyN1 tyN1 (.norm v) cap2) (.eq sig (iterAt cap1 v) (iterAt cap2 v)))
    let phi := abstractVar 0 goal
    let pNil := KProof.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap1)
      (.impI (.sub tyN1 tyN1 (.norm (ktmNil elt)) cap2)
        (mkEqTrans sig (iterAt cap1 (ktmNil elt))
          (b.lem (prefixNm ++ "_at_nil") [cap1])
          (mkEqSym sig (iterAt cap2 (ktmNil elt)) (b.lem (prefixNm ++ "_at_nil") [cap2]))))
    let rest := KTm.var 0; let h := KTm.var 1; let c1 := KTm.var 3; let c2 := KTm.var 4
    let consHR := ktmCons elt h rest
    let pR1 := mkLeTrans b (.norm rest) (.norm consHR) c1 (b.lem restLeConsLem [h, rest]) (.hyp 1)
    let pR2 := mkLeTrans b (.norm rest) (.norm consHR) c2 (b.lem restLeConsLem [h, rest]) (.hyp 0)
    let pIH := KProof.impE (.impE (.hyp 2) pR1) pR2
    let pU1 := KProof.impE (b.lem (prefixNm ++ "_at_cons") [c1, h, rest]) (.hyp 1)
    let pU2 := KProof.impE (b.lem (prefixNm ++ "_at_cons") [c2, h, rest]) (.hyp 0)
    let pCongF := mkCong sig (fOp (ktmShift h) (.var 0)) (iterAt c1 rest) pIH
    let pCons := KProof.impI (.sub tyN1 tyN1 (.norm consHR) c1)
      (.impI (.sub tyN1 tyN1 (.norm consHR) c2)
        (mkEqChain sig (iterAt c1 consHR) [pU1, pCongF, mkEqSym sig (iterAt c2 consHR) pU2]))
    b.add (prefixNm ++ "_at_inv") [listTy, tyN1, tyN1] goal
      ((mkListInd elt v phi pNil pCons).getD .topI)
  -- 5. <prefix>_nil : [] |- iterAt |nil| nil = nilVal
  let b := b.add (prefixNm ++ "_nil") []
    (.eq sig (iterAt (.norm (ktmNil elt)) (ktmNil elt)) nilVal)
    (b.lem (prefixNm ++ "_at_nil") [.norm (ktmNil elt)])
  -- 6. <prefix>_cons : [h : elt, rest : listTy] |- iterAt |cons| cons = fOp h (iterAt |rest| rest)
  let b :=
    let h := KTm.var 0; let rest := KTm.var 1
    let consHR := ktmCons elt h rest
    let pU := KProof.impE (b.lem (prefixNm ++ "_at_cons") [.norm consHR, h, rest])
      ((mkSubReflOfTy tyN1 (.norm consHR)).getD .topI)
    let pInv := KProof.impE (.impE (b.lem (prefixNm ++ "_at_inv") [rest, .norm consHR, .norm rest])
      (b.lem restLeConsLem [h, rest]))
      ((mkSubReflOfTy tyN1 (.norm rest)).getD .topI)
    let pCongF := mkCong sig (fOp (ktmShift h) (.var 0)) (iterAt (.norm consHR) rest) pInv
    b.add (prefixNm ++ "_cons") [elt, listTy]
      (.eq sig (iterAt (.norm consHR) consHR) (fOp h (iterAt (.norm rest) rest)))
      (mkEqTrans sig (iterAt (.norm consHR) consHR) pU pCongF)
  b

-- Generic installer for 1-parameter (`paramTy`, e.g. `tyAssign4` or `tyProofWH`) bounded list iterators on `tyCSP2_4 -> tyW2`
private def installBoundedIter1 (b0 : ModBuilder) (prefixNm : String)
    (paramTy : Ty) (consBrOfParam2 : KTm → KTm) (fOp : KTm → KTm → KTm → KTm)
    (scaleNorm : KTm → KTm)
    (mkNilScaleRefl : ModBuilder → KProof)
    (mkRestScaleLe : ModBuilder → KTm → KTm → KProof)
    (mkStepLe : ModBuilder → KTm → KTm → KTm → KTm → KProof → KProof) : ModBuilder :=
  let b := b0
  let elt := tyCon2_4
  let sig := tyW2
  let fBody := fList elt
  let listTy := tyCSP2_4
  let nilVal := ktmNil tyTwo
  let iterAt (cap param phi : KTm) : KTm :=
    .iter fBody sig phi (.case (.var 0) nilVal (consBrOfParam2 (ktmShift (ktmShift param)))) cap
  -- 1. <prefix>_at_nil : [cap : tyN1, param : paramTy] |- iterAt cap param nil = nil[Two]
  let b :=
    let cap := KTm.var 0; let param := KTm.var 1
    let pNilLe := mkSubEqLe (.norm nilVal) (ktmNat 3) (.norm cap)
      (b.lem "norm_nil_two" []) (b.lem "three_le_norm_n1" [cap])
    b.add (prefixNm ++ "_at_nil") [tyN1, paramTy]
      (.eq sig (iterAt cap param (ktmNil elt)) nilVal)
      (mkFireListIterNil elt sig nilVal (consBrOfParam2 (ktmShift (ktmShift param))) cap pNilLe)
  -- 2. <prefix>_at_bnd : [v : listTy, cap : tyN1, param : paramTy] |- scaleNorm v <= cap -> |iterAt cap param v| <= scaleNorm v
  let b :=
    let v := KTm.var 0; let cap := KTm.var 1; let param := KTm.var 2
    let goal := KFm.imp (.sub tyN1 tyN1 (scaleNorm v) cap)
      (.sub tyN1 tyN1 (.norm (iterAt cap param v)) (scaleNorm v))
    let phi := abstractVar 0 goal
    let pNilEq := b.lem (prefixNm ++ "_at_nil") [cap, param]
    let pNilNorm := mkEqChain tyN1 (.norm (iterAt cap param (ktmNil elt)))
      [ mkCongClosed1 tyN1 .norm (iterAt cap param (ktmNil elt)) pNilEq
      , b.lem "norm_nil_two" []
      , mkEqSym tyN1 (.norm (ktmNil elt)) (b.lem "norm_nil_con" []) ]
    let pNil := KProof.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap)
      (mkSubEqLe (.norm (iterAt cap param (ktmNil elt))) (.norm (ktmNil elt)) (scaleNorm (ktmNil elt))
        pNilNorm (mkNilScaleRefl b))
    -- pCons in [rest : listTy, c : elt, v : listTy, cap : tyN1, param : paramTy]
    let rest := KTm.var 0; let c := KTm.var 1; let capC := KTm.var 3; let paramC := KTm.var 4
    let consCR := ktmCons elt c rest
    let recTm := iterAt capC paramC rest
    let pRestLeCap := mkLeTrans b (scaleNorm rest) (scaleNorm consCR) capC
      (mkRestScaleLe b c rest) (.hyp 0)
    let pIH := KProof.impE (.hyp 1) pRestLeCap
    let pStepLe := mkStepLe b paramC recTm c rest pIH -- |fOp paramC c recTm| <= scaleNorm consCR
    let pFLeCap := mkLeTrans b (.norm (fOp paramC c recTm)) (scaleNorm consCR) (.norm capC)
      pStepLe (mkLeTrans b (scaleNorm consCR) capC (.norm capC) (.hyp 0) (b.lem "n_le_norm" [capC]))
    let pUnfold := mkFireListIterCons elt sig nilVal (consBrOfParam2 (ktmShift (ktmShift paramC)))
      (fOp paramC) (fOp (ktmShift paramC)) c rest capC pFLeCap
    let pCons := KProof.impI (.sub tyN1 tyN1 (scaleNorm consCR) capC)
      (mkSubEqLe (.norm (iterAt capC paramC consCR)) (.norm (fOp paramC c recTm)) (scaleNorm consCR)
        (mkCongClosed1 tyN1 .norm (iterAt capC paramC consCR) pUnfold) pStepLe)
    b.add (prefixNm ++ "_at_bnd") [listTy, tyN1, paramTy] goal
      ((mkListInd elt v phi pNil pCons).getD .topI)
  -- 3. <prefix>_at_cons : [cap : tyN1, param : paramTy, c : elt, rest : listTy] |- scaleNorm cons <= cap -> iterAt cap param cons = fOp param c (iterAt cap param rest)
  let b :=
    let cap := KTm.var 0; let param := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
    let consCR := ktmCons elt c rest
    let recTm := iterAt cap param rest
    let pRestLeCap := mkLeTrans b (scaleNorm rest) (scaleNorm consCR) cap
      (mkRestScaleLe b c rest) (.hyp 0)
    let pBnd := KProof.impE (b.lem (prefixNm ++ "_at_bnd") [rest, cap, param]) pRestLeCap
    let pStepLe := mkStepLe b param recTm c rest pBnd
    let pFLeCap := mkLeTrans b (.norm (fOp param c recTm)) (scaleNorm consCR) (.norm cap)
      pStepLe (mkLeTrans b (scaleNorm consCR) cap (.norm cap) (.hyp 0) (b.lem "n_le_norm" [cap]))
    let pUnfold := mkFireListIterCons elt sig nilVal (consBrOfParam2 (ktmShift (ktmShift param)))
      (fOp param) (fOp (ktmShift param)) c rest cap pFLeCap
    b.add (prefixNm ++ "_at_cons") [tyN1, paramTy, elt, listTy]
      (.imp (.sub tyN1 tyN1 (scaleNorm consCR) cap)
            (.eq sig (iterAt cap param consCR) (fOp param c recTm)))
      (.impI (.sub tyN1 tyN1 (scaleNorm consCR) cap) pUnfold)
  -- 4. <prefix>_at_inv : [v : listTy, cap1 : tyN1, cap2 : tyN1, param : paramTy] |- scaleNorm v <= cap1 -> scaleNorm v <= cap2 -> iterAt cap1 param v = iterAt cap2 param v
  let b :=
    let v := KTm.var 0; let cap1 := KTm.var 1; let cap2 := KTm.var 2; let param := KTm.var 3
    let goal := KFm.imp (.sub tyN1 tyN1 (scaleNorm v) cap1)
      (.imp (.sub tyN1 tyN1 (scaleNorm v) cap2)
            (.eq sig (iterAt cap1 param v) (iterAt cap2 param v)))
    let phi := abstractVar 0 goal
    let pNil := KProof.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap1)
      (.impI (.sub tyN1 tyN1 (scaleNorm (ktmNil elt)) cap2)
        (mkEqTrans sig (iterAt cap1 param (ktmNil elt))
          (b.lem (prefixNm ++ "_at_nil") [cap1, param])
          (mkEqSym sig (iterAt cap2 param (ktmNil elt)) (b.lem (prefixNm ++ "_at_nil") [cap2, param]))))
    let rest := KTm.var 0; let c := KTm.var 1; let c1 := KTm.var 3; let c2 := KTm.var 4; let pC := KTm.var 5
    let consCR := ktmCons elt c rest
    let pR1 := mkLeTrans b (scaleNorm rest) (scaleNorm consCR) c1 (mkRestScaleLe b c rest) (.hyp 1)
    let pR2 := mkLeTrans b (scaleNorm rest) (scaleNorm consCR) c2 (mkRestScaleLe b c rest) (.hyp 0)
    let pIH := KProof.impE (.impE (.hyp 2) pR1) pR2
    let pU1 := KProof.impE (b.lem (prefixNm ++ "_at_cons") [c1, pC, c, rest]) (.hyp 1)
    let pU2 := KProof.impE (b.lem (prefixNm ++ "_at_cons") [c2, pC, c, rest]) (.hyp 0)
    let pCongF := mkCong sig (fOp (ktmShift pC) (ktmShift c) (.var 0)) (iterAt c1 pC rest) pIH
    let pCons := KProof.impI (.sub tyN1 tyN1 (scaleNorm consCR) c1)
      (.impI (.sub tyN1 tyN1 (scaleNorm consCR) c2)
        (mkEqChain sig (iterAt c1 pC consCR) [pU1, pCongF, mkEqSym sig (iterAt c2 pC consCR) pU2]))
    b.add (prefixNm ++ "_at_inv") [listTy, tyN1, tyN1, paramTy] goal
      ((mkListInd elt v phi pNil pCons).getD .topI)
  -- 5. <prefix>_nil : [param : paramTy] |- iterAt (scaleNorm nil) param nil = nil[Two]
  let b := b.add (prefixNm ++ "_nil") [paramTy]
    (.eq sig (iterAt (scaleNorm (ktmNil elt)) (.var 0) (ktmNil elt)) nilVal)
    (b.lem (prefixNm ++ "_at_nil") [scaleNorm (ktmNil elt), .var 0])
  -- 6. <prefix>_cons : [param : paramTy, c : elt, rest : listTy] |- iterAt (scaleNorm cons) param cons = fOp param c (iterAt (scaleNorm rest) param rest)
  let b :=
    let param := KTm.var 0; let c := KTm.var 1; let rest := KTm.var 2
    let consCR := ktmCons elt c rest
    let pU := KProof.impE (b.lem (prefixNm ++ "_at_cons") [scaleNorm consCR, param, c, rest])
      ((mkSubReflOfTy tyN1 (scaleNorm consCR)).getD .topI)
    let pInv := KProof.impE (.impE (b.lem (prefixNm ++ "_at_inv") [rest, scaleNorm consCR, scaleNorm rest, param])
      (mkRestScaleLe b c rest))
      ((mkSubReflOfTy tyN1 (scaleNorm rest)).getD .topI)
    let pCongF := mkCong sig (fOp (ktmShift param) (ktmShift c) (.var 0)) (iterAt (scaleNorm consCR) param rest) pInv
    b.add (prefixNm ++ "_cons") [paramTy, elt, listTy]
      (.eq sig (iterAt (scaleNorm consCR) param consCR) (fOp param c (iterAt (scaleNorm rest) param rest)))
      (mkEqTrans sig (iterAt (scaleNorm consCR) param consCR) pU pCongF)
  b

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

private def buildRecDefs (b0 : ModBuilder) : ModBuilder :=
  let b := b0
  -- 1. w2_len
  let b := installBoundedIter0 b "w2_len" tyTwo tyN1 ktmZeroN1 (ktmSucc (.snd (.var 0)))
    (fun _ recN => ktmSucc recN)
    "norm_zero_eq_3" "norm_rest_le_cons_w2"
    (fun bm recN h rest pIH => .impE (bm.lem "norm_succ_le_cons_w2" [recN, h, rest]) pIH)
  -- 2. count_ff
  let b := installBoundedIter0 b "count_ff" tyTwo tyN1 ktmZeroN1
    (.case (.fst (.var 0)) (ktmSucc (.snd (.var 1))) (.snd (.var 1)))
    (fun h recN => .case h (ktmSucc (ktmShift recN)) (ktmShift recN))
    "norm_zero_eq_3" "norm_rest_le_cons_w2"
    (fun bm recN h rest pIH => .impE (bm.lem "norm_case_le_cons_w2" [recN, h, rest]) pIH)
  -- 3. eval_2csp4
  let b := installBoundedIter1 b "eval_2csp4" tyAssign4
    (fun u2 => _fEval2CSP4 u2 (.fst (.var 0)) (.snd (.var 0)))
    _fEval2CSP4
    .norm
    (fun _ => (mkSubReflOfTy tyN1 (.norm (ktmNil tyCon2_4))).getD .topI)
    (fun bm c rest => bm.lem "norm_rest_le_cons_con" [c, rest])
    (fun bm u recW c rest pIH =>
      let bit := _evalCon2_4Vals (_sym4Nth u (.fst (.fst c))) (_sym4Nth u (.snd (.fst c))) (.snd c)
      .impE (bm.lem "norm_cons1_le_cons_con" [bit, recW, c, rest]) pIH)
  -- 4. eval_2csp4_dec
  let b := installBoundedIter1 b "eval_2csp4_dec" tyProofWH
    (fun p2 => _fEval2CSP4Dec p2 (.fst (.var 0)) (.snd (.var 0)))
    _fEval2CSP4Dec
    .norm
    (fun _ => (mkSubReflOfTy tyN1 (.norm (ktmNil tyCon2_4))).getD .topI)
    (fun bm c rest => bm.lem "norm_rest_le_cons_con" [c, rest])
    (fun bm p recW c rest pIH =>
      let bit := _evalCon2_4Vals (_whDecode (_wh4Nth p (.fst (.fst c))))
                                 (_whDecode (_wh4Nth p (.snd (.fst c)))) (.snd c)
      .impE (bm.lem "norm_cons1_le_cons_con" [bit, recW, c, rest]) pIH)
  -- 5. alpha_red
  let b := installBoundedIter1 b "alpha_red" tyProofWH
    (fun p2 => _fAlphaRed p2 (.fst (.var 0)) (.snd (.var 0)))
    _fAlphaRed
    (fun v => .add (.norm v) (.norm v))
    (fun bm => bm.lem "le_add_r" [.norm (ktmNil tyCon2_4), .norm (ktmNil tyCon2_4)])
    (fun bm c rest =>
      let p1 := bm.lem "norm_rest_le_cons_con" [c, rest]
      .impE (.impE (bm.lem "add_le_mono" [.norm rest, .norm (ktmCons tyCon2_4 c rest), .norm rest, .norm (ktmCons tyCon2_4 c rest)]) p1) p1)
    (fun bm p recW c rest pIH =>
      .impE (bm.lem "norm_cons6_le_2cons_con"
        [_chkBLR0I p c, _chkBLR1I p c, _chkBLR0J p c, _chkBLR1J p c, _chkXorE1 p c, _chkXorE12 p c, recW, c, rest]) pIH)
  -- 6. wh_consistent_nil & wh_consistent_cons
  let b :=
    let u := KTm.var 0; let p := KTm.var 1
    let consBr := _fWHConsistent (ktmShift (ktmShift u)) (ktmShift (ktmShift p)) (.fst (.var 0)) (.snd (.var 0))
    b.add "wh_consistent_nil" [tyAssign4, tyProofWH]
      (.eq tyTwo (wh_consistent u p (ktmNil tyCon2_4)) ktmTT)
      (mkFireListIterNil tyCon2_4 tyTwo ktmTT consBr ktmTT ((mkSubReflOfTy tyN1 (.norm ktmTT)).getD .topI))
  let b :=
    let u := KTm.var 0; let p := KTm.var 1; let c := KTm.var 2; let rest := KTm.var 3
    let consBr := _fWHConsistent (ktmShift (ktmShift u)) (ktmShift (ktmShift p)) (.fst (.var 0)) (.snd (.var 0))
    let resTm := _fWHConsistent u p c (wh_consistent u p rest)
    b.add "wh_consistent_cons" [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4]
      (.eq tyTwo (wh_consistent u p (ktmCons tyCon2_4 c rest)) resTm)
      (mkFireListIterCons tyCon2_4 tyTwo ktmTT consBr
        (_fWHConsistent u p) (_fWHConsistent (ktmShift u) (ktmShift p)) c rest ktmTT
        (b.lem "norm_two_le_tt" [resTm]))
  b

-- ============================================================================
-- Part 8: Section 4 — Walsh-Hadamard / BLR Gadget & Alphabet Reduction Theorems
-- ============================================================================

private def _ffBit (x : KTm) : KTm := .case x (ktmNat 1) ktmZeroN1

private def _gBLR0 (w : KTm) : KTm := _beq (.fst (.fst w)) ktmFF
private def _gBLR1 (w : KTm) : KTm := _beq (_bxor (.fst (.snd w)) (.snd (.fst w))) (.snd (.snd w))
private def _gXorE1 (wi wj d : KTm) : KTm := _beq (_bxor (.fst (.snd wi)) (.fst (.snd wj))) (.fst d)
private def _gXorE12 (wi wj d : KTm) : KTm :=
  _beq (_bxor (.snd (.snd wi)) (.snd (.snd wj))) (_bxor (.fst d) (.snd d))

private def _ffBitSumRHS (f1 : KTm) : List KTm → KTm
  | []      => f1
  | x :: xs => .add (_ffBit x) (_ffBitSumRHS f1 xs)

private def _ffBitImpChain (bdec : KTm) : List KTm → KFm
  | []      => .eq tyTwo bdec ktmTT
  | x :: xs => .imp (.eq tyTwo x ktmTT) (_ffBitImpChain bdec xs)

private def _mkFFBitLeTail (bm : ModBuilder) (f0 f1 : KTm) : List KTm → KProof
  | []      => .hyp 0
  | y :: ys =>
      let subT := _ffBitSumRHS f1 ys
      mkLeTrans bm f0 subT (.add (_ffBit y) subT)
        (_mkFFBitLeTail bm f0 f1 ys) (bm.lem "le_add_l" [_ffBit y, subT])

private def _mkFFBitStepLeGo (bm : ModBuilder) (bdec f0 f1 : KTm) : List Nat → KProof → KProof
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
          (.impE (bm.lem "ffbit_ff_cover" [bdec, f0, tailSum]) (_mkFFBitLeTail bm f0 f1 xs)))
      let pSub := _mkFFBitStepLeGo bm bdec f0 f1 ks (.impE (.hyp 1) (.eqI ktmTT))
      let pTT := KProof.impI (_ffBitImpChain bdec (ktmTT :: xs))
        (.impI (.sub tyN1 tyN1 f0 f1)
          (.impE (bm.lem "ffbit_tt_drop" [.add (_ffBit bdec) f0, tailSum]) pSub))
      let pSplit := mkTwoCases (.var k) motK pFF pTT
      .impE (.impE pSplit pImp) (.hyp 0)

private def buildGadgetAndMain (b0 : ModBuilder) : ModBuilder :=
  let b := b0
  -- 1. Basic boolean lemmas via proveBoolVars (<= 16 leaves each)
  let b :=
    let g := KFm.eq tyTwo (_beq (.var 0) (.var 0)) ktmTT
    b.add "beq_refl" [tyTwo] g ((proveBoolVars [tyTwo] [0] g).getD .topI)
  let b :=
    let g := KFm.imp (.eq tyTwo (_beq (.var 0) (.var 1)) ktmTT) (.eq tyTwo (.var 0) (.var 1))
    b.add "beq_sound" [tyTwo, tyTwo] g ((proveBoolVars [tyTwo, tyTwo] [0, 1] g).getD .topI)
  let b :=
    let g := KFm.imp (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT)
      (.and (.eq tyTwo (.var 0) ktmTT) (.eq tyTwo (.var 1) ktmTT))
    b.add "band_tt" [tyTwo, tyTwo] g ((proveBoolVars [tyTwo, tyTwo] [0, 1] g).getD .topI)
  let b :=
    let g := KFm.imp (.eq tyTwo (.var 0) ktmTT)
      (.imp (.eq tyTwo (.var 1) ktmTT) (.eq tyTwo (_band (.var 0) (.var 1)) ktmTT))
    b.add "band_intro" [tyTwo, tyTwo] g ((proveBoolVars [tyTwo, tyTwo] [0, 1] g).getD .topI)
  let b :=
    let x0 := KTm.var 0; let x1 := KTm.var 1; let y0 := KTm.var 2; let y1 := KTm.var 3
    let g := KFm.eq tyTwo (_bxor (_bxor x0 x1) (_bxor y0 y1)) (_bxor (_bxor x0 y0) (_bxor x1 y1))
    let ctx4 := [tyTwo, tyTwo, tyTwo, tyTwo]
    b.add "xor4_swap" ctx4 g ((proveBoolVars ctx4 [0, 1, 2, 3] g).getD .topI)
  let b :=
    let u := KTm.var 0; let v := KTm.var 1; let w := KTm.var 2
    let g := KFm.imp (.eq tyTwo (_beq (_bxor u v) (_bxor u w)) ktmTT) (.eq tyTwo (_beq v w) ktmTT)
    let ctx3 := [tyTwo, tyTwo, tyTwo]
    b.add "xor_cancel_l" ctx3 g ((proveBoolVars ctx3 [0, 1, 2] g).getD .topI)
  -- 2. wh4_eta : [w : tyWH4] |- w = ((w.1.1, w.1.2), (w.2.1, w.2.2))
  let b :=
    let w := KTm.var 0
    let p0 := KProof.ax (.d2Eta w)
    let p1 := KProof.ax (.d2Eta (.fst w))
    let p2 := KProof.ax (.d2Eta (.snd w))
    let pPair := mkCongClosed2 tyWH4 .pair (.fst w) (.pair (.fst (.fst w)) (.snd (.fst w)))
      (.snd w) (.pair (.fst (.snd w)) (.snd (.snd w))) p1 p2
    b.add "wh4_eta" [tyWH4]
      (.eq tyWH4 w (.pair (.pair (.fst (.fst w)) (.snd (.fst w))) (.pair (.fst (.snd w)) (.snd (.snd w)))))
      (mkEqTrans tyWH4 w p0 pPair)
  -- 3. wh_blr_bits & wh_blr_iff_codeword
  let b :=
    let t := KTm.pair (.pair (.var 0) (.var 1)) (.pair (.var 2) (.var 3))
    let g := KFm.and
      (.imp (.eq tyTwo (_whIsLinear t) ktmTT) (.eq tyWH4 t (_whEncode (_whDecode t))))
      (.imp (.eq tyWH4 t (_whEncode (_whDecode t))) (.eq tyTwo (_whIsLinear t) ktmTT))
    let ctx4 := [tyTwo, tyTwo, tyTwo, tyTwo]
    let b := b.add "wh_blr_bits" ctx4 g ((proveBoolVars ctx4 [0, 1, 2, 3] g).getD .topI)
    let w := KTm.var 0
    let goalW := KFm.and
      (.imp (.eq tyTwo (_whIsLinear w) ktmTT) (.eq tyWH4 w (_whEncode (_whDecode w))))
      (.imp (.eq tyWH4 w (_whEncode (_whDecode w))) (.eq tyTwo (_whIsLinear w) ktmTT))
    let pBits := b.lem "wh_blr_bits" [.fst (.fst w), .snd (.fst w), .fst (.snd w), .snd (.snd w)]
    let pEtaSym := mkEqSym tyWH4 w (b.lem "wh4_eta" [w])
    b.add "wh_blr_iff_codeword" [tyWH4] goalW (.eqE goalW pEtaSym pBits)
  -- 4. alpha_red_count
  let b :=
    let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
    let goal := KFm.eq tyN1 (w2_len (alpha_red p phi)) (.mul (ktmNat 6) (w2_len (eval_2csp4 u phi)))
    let motive := abstractVar 2 goal
    let nilC := ktmNil tyCon2_4
    let pBaseL := mkEqChain tyN1 (w2_len (alpha_red p nilC))
      [ mkCongClosed1 tyN1 w2_len (alpha_red p nilC) (b.lem "alpha_red_nil" [p])
      , b.lem "w2_len_nil" [] ]
    let pBaseR := mkEqChain tyN1 (.mul (ktmNat 6) (w2_len (eval_2csp4 u nilC)))
      [ mkCong tyN1 (.mul (ktmNat 6) (.var 0)) (w2_len (eval_2csp4 u nilC))
          (mkEqTrans tyN1 (w2_len (eval_2csp4 u nilC))
            (mkCongClosed1 tyN1 w2_len (eval_2csp4 u nilC) (b.lem "eval_2csp4_nil" [u]))
            (b.lem "w2_len_nil" []))
      , b.lem "mul_zero_r" [ktmNat 6] ]
    let pBase := mkEqTrans tyN1 (w2_len (alpha_red p nilC)) pBaseL
      (mkEqSym tyN1 (.mul (ktmNat 6) (w2_len (eval_2csp4 u nilC))) pBaseR)
    let rest := KTm.var 0; let c := KTm.var 1; let uC := KTm.var 2; let pC := KTm.var 3
    let consCR := ktmCons tyCon2_4 c rest
    let b1 := _chkBLR0I pC c; let b2 := _chkBLR1I pC c; let b3 := _chkBLR0J pC c
    let b4 := _chkBLR1J pC c; let b5 := _chkXorE1 pC c; let b6 := _chkXorE12 pC c
    let arR := alpha_red pC rest
    let w6 := ktmCons tyTwo b6 arR
    let w5 := ktmCons tyTwo b5 w6
    let w4 := ktmCons tyTwo b4 w5
    let w3 := ktmCons tyTwo b3 w4
    let w2 := ktmCons tyTwo b2 w3
    let pLen6 := mkEqChain tyN1 (w2_len (alpha_red pC consCR))
      [ mkCongClosed1 tyN1 w2_len (alpha_red pC consCR) (b.lem "alpha_red_cons" [pC, c, rest])
      , b.lem "w2_len_cons" [b1, w2]
      , mkCongClosed1 tyN1 ktmSucc (w2_len w2) (b.lem "w2_len_cons" [b2, w3])
      , mkCongClosed1 tyN1 (ktmAddConst 2) (w2_len w3) (b.lem "w2_len_cons" [b3, w4])
      , mkCongClosed1 tyN1 (ktmAddConst 3) (w2_len w4) (b.lem "w2_len_cons" [b4, w5])
      , mkCongClosed1 tyN1 (ktmAddConst 4) (w2_len w5) (b.lem "w2_len_cons" [b5, w6])
      , mkCongClosed1 tyN1 (ktmAddConst 5) (w2_len w6) (b.lem "w2_len_cons" [b6, arR])
      , mkCongClosed1 tyN1 (ktmAddConst 6) (w2_len arR) (.hyp 0)
      , mkEqSym tyN1 (.add (ktmNat 6) (.mul (ktmNat 6) (w2_len (eval_2csp4 uC rest))))
          (mkNatPlusTmEq 6 (.mul (ktmNat 6) (w2_len (eval_2csp4 uC rest))))
      , mkEqSym tyN1 (.mul (ktmNat 6) (ktmSucc (w2_len (eval_2csp4 uC rest))))
          (b.lem "mul_succ_r" [ktmNat 6, w2_len (eval_2csp4 uC rest)]) ]
    let bitU := _evalCon2_4Vals (_sym4Nth uC (.fst (.fst c))) (_sym4Nth uC (.snd (.fst c))) (.snd c)
    let pEvalConsLen := mkEqTrans tyN1 (w2_len (eval_2csp4 uC consCR))
      (mkCongClosed1 tyN1 w2_len (eval_2csp4 uC consCR) (b.lem "eval_2csp4_cons" [uC, c, rest]))
      (b.lem "w2_len_cons" [bitU, eval_2csp4 uC rest])
    let pCons := mkEqTrans tyN1 (w2_len (alpha_red pC consCR)) pLen6
      (mkCong tyN1 (.mul (ktmNat 6) (.var 0)) (ktmSucc (w2_len (eval_2csp4 uC rest)))
        (mkEqSym tyN1 (w2_len (eval_2csp4 uC consCR)) pEvalConsLen))
    b.add "alpha_red_count" [tyAssign4, tyProofWH, tyCSP2_4] goal
      ((mkListInd tyCon2_4 phi motive pBase pCons).getD .topI)
  -- 5. Completeness helpers & alpha_red_complete
  let b :=
    let w1 := KTm.var 0; let w2 := KTm.var 1
    let e00 := _beq (.fst (.fst w1)) (.fst (.fst w2))
    let e01 := _beq (.snd (.fst w1)) (.snd (.fst w2))
    let e10 := _beq (.fst (.snd w1)) (.fst (.snd w2))
    let e11 := _beq (.snd (.snd w1)) (.snd (.snd w2))
    let pTop := KProof.impE (b.lem "band_tt" [_band e00 e01, _band e10 e11]) (.hyp 0)
    let pL := KProof.impE (b.lem "band_tt" [e00, e01]) (.andE1 pTop)
    let pR := KProof.impE (b.lem "band_tt" [e10, e11]) (.andE2 pTop)
    let pe00 := KProof.impE (b.lem "beq_sound" [.fst (.fst w1), .fst (.fst w2)]) (.andE1 pL)
    let pe01 := KProof.impE (b.lem "beq_sound" [.snd (.fst w1), .snd (.fst w2)]) (.andE2 pL)
    let pe10 := KProof.impE (b.lem "beq_sound" [.fst (.snd w1), .fst (.snd w2)]) (.andE1 pR)
    let pe11 := KProof.impE (b.lem "beq_sound" [.snd (.snd w1), .snd (.snd w2)]) (.andE2 pR)
    let pFst := mkCongClosed2 tySym4 .pair (.fst (.fst w1)) (.fst (.fst w2)) (.snd (.fst w1)) (.snd (.fst w2)) pe00 pe01
    let pSnd := mkCongClosed2 tySym4 .pair (.fst (.snd w1)) (.fst (.snd w2)) (.snd (.snd w1)) (.snd (.snd w2)) pe10 pe11
    let pTup := mkCongClosed2 tyWH4 .pair
      (.pair (.fst (.fst w1)) (.snd (.fst w1))) (.pair (.fst (.fst w2)) (.snd (.fst w2)))
      (.pair (.fst (.snd w1)) (.snd (.snd w1))) (.pair (.fst (.snd w2)) (.snd (.snd w2))) pFst pSnd
    let pEq := mkEqChain tyWH4 w1 [b.lem "wh4_eta" [w1], pTup, mkEqSym tyWH4 w2 (b.lem "wh4_eta" [w2])]
    b.add "wh4_eq_sound" [tyWH4, tyWH4] (.imp (.eq tyTwo (_wh4Eq w1 w2) ktmTT) (.eq tyWH4 w1 w2))
      (.impI (.eq tyTwo (_wh4Eq w1 w2) ktmTT) pEq)
  let b :=
    let bit := KTm.var 0; let n := KTm.var 1
    let caseTm (x : KTm) := KTm.case x (ktmSucc (ktmShift n)) (ktmShift n)
    let goal := KFm.imp (.eq tyN1 (caseTm bit) ktmZeroN1)
      (.and (.eq tyTwo bit ktmTT) (.eq tyN1 n ktmZeroN1))
    let motive := abstractVar 0 goal
    let pBetaFF := KProof.ax (.d3BetaL .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
    let pSucc0 := mkEqTrans tyN1 (ktmSucc n) (mkEqSym tyN1 (caseTm ktmFF) pBetaFF) (.hyp 0)
    let pBot := KProof.impE (b.lem "succ_ne_zero" [n]) pSucc0
    let pFF := KProof.impI (.eq tyN1 (caseTm ktmFF) ktmZeroN1)
      (.botE (.and (.eq tyTwo ktmFF ktmTT) (.eq tyN1 n ktmZeroN1)) pBot)
    let pBetaTT := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift n)) (ktmShift n))
    let pN0 := mkEqTrans tyN1 n (mkEqSym tyN1 (caseTm ktmTT) pBetaTT) (.hyp 0)
    let pTT := KProof.impI (.eq tyN1 (caseTm ktmTT) ktmZeroN1) (.andI (.eqI ktmTT) pN0)
    b.add "case_succ_eq_zero" [tyTwo, tyN1] goal (mkTwoCases bit motive pFF pTT)
  let b :=
    let bit := KTm.var 0; let w := KTm.var 1
    let cw := count_ff w
    let p1 := b.lem "count_ff_cons" [bit, w]
    let p2 := mkCong tyN1 (.case (.var 0) (ktmSucc (ktmShift (ktmShift cw))) (ktmShift (ktmShift cw))) bit (.hyp 0)
    let p3 := KProof.ax (.d3BetaR .one .unit (ktmSucc (ktmShift cw)) (ktmShift cw))
    b.add "count_ff_cons_tt" [tyTwo, tyW2]
      (.imp (.eq tyTwo bit ktmTT) (.eq tyN1 (count_ff (ktmCons tyTwo bit w)) cw))
      (.impI (.eq tyTwo bit ktmTT) (mkEqChain tyN1 (count_ff (ktmCons tyTwo bit w)) [p1, p2, p3]))
  let b :=
    -- enc_blr0 : [a : tySym4] |- _gBLR0 (_whEncode a) = ktmTT
    let a := KTm.var 0
    let pL := KTm.pair ktmFF (.snd a)
    let pR := KTm.pair (.fst a) (_bxor (.fst a) (.snd a))
    let p00 := mkEqTrans tyTwo (.fst (.fst (_whEncode a)))
      (mkCongClosed1 tyTwo .fst (.fst (_whEncode a)) (.ax (.d2Fst pL pR)))
      (.ax (.d2Fst ktmFF (.snd a)))
    let pBeq := mkCong tyTwo (_beq (.var 0) ktmFF) (.fst (.fst (_whEncode a))) p00
    b.add "enc_blr0" [tySym4] (.eq tyTwo (_gBLR0 (_whEncode a)) ktmTT)
      (mkEqTrans tyTwo (_gBLR0 (_whEncode a)) pBeq (b.lem "beq_refl" [ktmFF]))
  let b :=
    -- enc_blr1 : [a : tySym4] |- _gBLR1 (_whEncode a) = ktmTT
    let a := KTm.var 0
    let xa := _bxor (.fst a) (.snd a)
    let pL := KTm.pair ktmFF (.snd a)
    let pR := KTm.pair (.fst a) xa
    let we := _whEncode a
    let p10 := mkEqTrans tyTwo (.fst (.snd we))
      (mkCongClosed1 tyTwo .fst (.snd we) (.ax (.d2Snd pL pR))) (.ax (.d2Fst (.fst a) xa))
    let p01 := mkEqTrans tyTwo (.snd (.fst we))
      (mkCongClosed1 tyTwo .snd (.fst we) (.ax (.d2Fst pL pR))) (.ax (.d2Snd ktmFF (.snd a)))
    let p11 := mkEqTrans tyTwo (.snd (.snd we))
      (mkCongClosed1 tyTwo .snd (.snd we) (.ax (.d2Snd pL pR))) (.ax (.d2Snd (.fst a) xa))
    let pXor := mkCongClosed2 tyTwo _bxor (.fst (.snd we)) (.fst a) (.snd (.fst we)) (.snd a) p10 p01
    let pBeq := mkCongClosed2 tyTwo _beq (_bxor (.fst (.snd we)) (.snd (.fst we))) xa (.snd (.snd we)) xa pXor p11
    b.add "enc_blr1" [tySym4] (.eq tyTwo (_gBLR1 we) ktmTT)
      (mkEqTrans tyTwo (_gBLR1 we) pBeq (b.lem "beq_refl" [xa]))
  let b :=
    -- enc_xore : [ai, aj, d : tySym4] |- _evalCon2_4Vals ai aj d = tt -> (_gXorE1 = tt ∧ _gXorE12 = tt)
    let ai := KTm.var 0; let aj := KTm.var 1; let d := KTm.var 2
    let wi := _whEncode ai; let wj := _whEncode aj
    let xai := _bxor (.fst ai) (.snd ai); let xaj := _bxor (.fst aj) (.snd aj)
    let pLi := KTm.pair ktmFF (.snd ai); let pRi := KTm.pair (.fst ai) xai
    let pLj := KTm.pair ktmFF (.snd aj); let pRj := KTm.pair (.fst aj) xaj
    let e1 := _beq (_bxor (.fst ai) (.fst aj)) (.fst d)
    let e2 := _beq (_bxor (.snd ai) (.snd aj)) (.snd d)
    let pBand := KProof.impE (b.lem "band_tt" [e1, e2]) (.hyp 0)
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
    let pD1 := KProof.impE (b.lem "beq_sound" [_bxor (.fst ai) (.fst aj), .fst d]) hE1
    let pD2 := KProof.impE (b.lem "beq_sound" [_bxor (.snd ai) (.snd aj), .snd d]) hE2
    let pLhsEqRhs := mkEqChain tyTwo (_bxor (.snd (.snd wi)) (.snd (.snd wj)))
      [ mkCongClosed2 tyTwo _bxor (.snd (.snd wi)) xai (.snd (.snd wj)) xaj pI11 pJ11
      , b.lem "xor4_swap" [.fst ai, .snd ai, .fst aj, .snd aj]
      , mkCongClosed2 tyTwo _bxor (_bxor (.fst ai) (.fst aj)) (.fst d) (_bxor (.snd ai) (.snd aj)) (.snd d) pD1 pD2 ]
    let xd := _bxor (.fst d) (.snd d)
    let pBeq2 := mkCong tyTwo (_beq (.var 0) (ktmShift xd)) (_bxor (.snd (.snd wi)) (.snd (.snd wj))) pLhsEqRhs
    let pRes2 := mkEqTrans tyTwo (_gXorE12 wi wj d) pBeq2 (b.lem "beq_refl" [xd])
    b.add "enc_xore" [tySym4, tySym4, tySym4]
      (.imp (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
            (.and (.eq tyTwo (_gXorE1 wi wj d) ktmTT) (.eq tyTwo (_gXorE12 wi wj d) ktmTT)))
      (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT) (.andI pRes1 pRes2))
  let b :=
    -- gadget_complete_step : [ai, aj : tySym4, wi, wj : tyWH4, d : tySym4, w : tyW2]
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
    let pXors := KProof.impE (b.lem "enc_xore" [ai, aj, d]) (.hyp 3)
    let pConjEnc := KProof.andI (b.lem "enc_blr0" [ai])
      (.andI (b.lem "enc_blr1" [ai])
        (.andI (b.lem "enc_blr0" [aj])
          (.andI (b.lem "enc_blr1" [aj]) pXors)))
    let pWiEq := KProof.impE (b.lem "wh4_eq_sound" [wi, _whEncode ai]) (.hyp 2)
    let pWjEq := KProof.impE (b.lem "wh4_eq_sound" [wj, _whEncode aj]) (.hyp 1)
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
      [ .impE (b.lem "count_ff_cons_tt" [_gBLR0 wi, w2]) c1
      , .impE (b.lem "count_ff_cons_tt" [_gBLR1 wi, w3]) c2
      , .impE (b.lem "count_ff_cons_tt" [_gBLR0 wj, w4]) c3
      , .impE (b.lem "count_ff_cons_tt" [_gBLR1 wj, w5]) c4
      , .impE (b.lem "count_ff_cons_tt" [_gXorE1 wi wj d, w6]) c5
      , .impE (b.lem "count_ff_cons_tt" [_gXorE12 wi wj d, w]) c6
      , .hyp 0 ]
    b.add "gadget_complete_step" [tySym4, tySym4, tyWH4, tyWH4, tySym4, tyW2] goal
      (.impI (.eq tyTwo (_evalCon2_4Vals ai aj d) ktmTT)
        (.impI (.eq tyTwo (_wh4Eq wi (_whEncode ai)) ktmTT)
          (.impI (.eq tyTwo (_wh4Eq wj (_whEncode aj)) ktmTT)
            (.impI (.eq tyN1 (count_ff w) ktmZeroN1) pDone))))
  let b :=
    -- alpha_red_complete
    let u := KTm.var 0; let p := KTm.var 1; let phi := KTm.var 2
    let goal := KFm.imp (.eq tyN1 (count_ff (eval_2csp4 u phi)) ktmZeroN1)
      (.imp (.eq tyTwo (wh_consistent u p phi) ktmTT)
            (.eq tyN1 (count_ff (alpha_red p phi)) ktmZeroN1))
    let motive := abstractVar 2 goal
    let nilC := ktmNil tyCon2_4
    let pBase := KProof.impI (.eq tyN1 (count_ff (eval_2csp4 u nilC)) ktmZeroN1)
      (.impI (.eq tyTwo (wh_consistent u p nilC) ktmTT)
        (mkEqTrans tyN1 (count_ff (alpha_red p nilC))
          (mkCongClosed1 tyN1 count_ff (alpha_red p nilC) (b.lem "alpha_red_nil" [p]))
          (b.lem "count_ff_nil" [])))
    let rest := KTm.var 0; let c := KTm.var 1; let uC := KTm.var 2; let pC := KTm.var 3
    let consCR := ktmCons tyCon2_4 c rest
    let ai := _sym4Nth uC (.fst (.fst c))
    let aj := _sym4Nth uC (.snd (.fst c))
    let wi := _wh4Nth pC (.fst (.fst c))
    let wj := _wh4Nth pC (.snd (.fst c))
    let d := KTm.snd c
    let bitU := _evalCon2_4Vals ai aj d
    let evRest := eval_2csp4 uC rest
    let pEvEq := mkEqChain tyN1 (.case bitU (ktmSucc (ktmShift (count_ff evRest))) (ktmShift (count_ff evRest)))
      [ mkEqSym tyN1 (count_ff (ktmCons tyTwo bitU evRest)) (b.lem "count_ff_cons" [bitU, evRest])
      , mkEqSym tyN1 (count_ff (eval_2csp4 uC consCR))
          (mkCongClosed1 tyN1 count_ff (eval_2csp4 uC consCR) (b.lem "eval_2csp4_cons" [uC, c, rest]))
      , .hyp 1 ]
    let pSplitEv := KProof.impE (b.lem "case_succ_eq_zero" [bitU, count_ff evRest]) pEvEq
    let eqI := _wh4Eq wi (_whEncode ai)
    let eqJ := _wh4Eq wj (_whEncode aj)
    let whR := wh_consistent uC pC rest
    let pWhEq := mkEqTrans tyTwo (_band (_band eqI eqJ) whR)
      (mkEqSym tyTwo (wh_consistent uC pC consCR) (b.lem "wh_consistent_cons" [uC, pC, c, rest])) (.hyp 0)
    let pWhTop := KProof.impE (b.lem "band_tt" [_band eqI eqJ, whR]) pWhEq
    let pWhPair := KProof.impE (b.lem "band_tt" [eqI, eqJ]) (.andE1 pWhTop)
    let pIHRes := KProof.impE (.impE (.hyp 2) (.andE2 pSplitEv)) (.andE2 pWhTop)
    let pStep6 := KProof.impE (.impE (.impE (.impE
      (b.lem "gadget_complete_step" [ai, aj, wi, wj, d, alpha_red pC rest])
      (.andE1 pSplitEv)) (.andE1 pWhPair)) (.andE2 pWhPair)) pIHRes
    let pConsBody := mkEqTrans tyN1 (count_ff (alpha_red pC consCR))
      (mkCongClosed1 tyN1 count_ff (alpha_red pC consCR) (b.lem "alpha_red_cons" [pC, c, rest])) pStep6
    let pCons := KProof.impI (.eq tyN1 (count_ff (eval_2csp4 uC consCR)) ktmZeroN1)
      (.impI (.eq tyTwo (wh_consistent uC pC consCR) ktmTT) pConsBody)
    b.add "alpha_red_complete" [tyAssign4, tyProofWH, tyCSP2_4] goal
      ((mkListInd tyCon2_4 phi motive pBase pCons).getD .topI)
  -- 6. Soundness helpers & alpha_red_unsat_le
  let b :=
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
    let b := b.add "case_succ_eq_ffbit_add" [tyTwo, tyN1] goalAux (mkTwoCases bit motive pFF pTT)
    let w := KTm.var 1
    b.add "count_ff_cons_ffbit" [tyTwo, tyW2]
      (.eq tyN1 (count_ff (ktmCons tyTwo bit w)) (.add (_ffBit bit) (count_ff w)))
      (mkEqTrans tyN1 (count_ff (ktmCons tyTwo bit w))
        (b.lem "count_ff_cons" [bit, w]) (b.lem "case_succ_eq_ffbit_add" [bit, count_ff w]))
  let b :=
    let bit := KTm.var 0
    let goal1 := KFm.sub tyN1 tyN1 (_ffBit bit) (ktmNat 1)
    let mot1 := abstractVar 0 goal1
    let pFF1 := mkSubEqLe (_ffBit ktmFF) (ktmNat 1) (ktmNat 1)
      (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1)) ((mkSubReflOfTy tyN1 (ktmNat 1)).getD .topI)
    let pTT1 := mkSubEqLe (_ffBit ktmTT) ktmZeroN1 (ktmNat 1)
      (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1)) (b.lem "le_zero" [ktmNat 1])
    let b := b.add "ffbit_le_one" [tyTwo] goal1 (mkTwoCases bit mot1 pFF1 pTT1)
    let f0 := KTm.var 1; let rest := KTm.var 2
    let pBitLeFF := mkLeEqSub (_ffBit bit) (ktmNat 1) (_ffBit ktmFF)
      (b.lem "ffbit_le_one" [bit]) (mkEqSym tyN1 (_ffBit ktmFF) (.ax (.d3BetaL .one .unit (ktmNat 1) ktmZeroN1)))
    let b := b.add "ffbit_ff_cover" [tyTwo, tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 f0 rest) (.sub tyN1 tyN1 (.add (_ffBit bit) f0) (.add (_ffBit ktmFF) rest)))
      (.impI (.sub tyN1 tyN1 f0 rest)
        (.impE (.impE (b.lem "add_le_mono" [_ffBit bit, _ffBit ktmFF, f0, rest]) pBitLeFF) (.hyp 0)))
    let x := KTm.var 0; let rN := KTm.var 1
    let pEqTT := mkEqTrans tyN1 (.add (_ffBit ktmTT) rN)
      (mkCong tyN1 (.add (.var 0) (ktmShift rN)) (_ffBit ktmTT) (.ax (.d3BetaR .one .unit (ktmNat 1) ktmZeroN1)))
      (.ax (.n1AddZero rN))
    b.add "ffbit_tt_drop" [tyN1, tyN1]
      (.imp (.sub tyN1 tyN1 x rN) (.sub tyN1 tyN1 x (.add (_ffBit ktmTT) rN)))
      (.impI (.sub tyN1 tyN1 x rN) (mkLeEqSub x rN (.add (_ffBit ktmTT) rN) (.hyp 0) (mkEqSym tyN1 (.add (_ffBit ktmTT) rN) pEqTT)))
  let b :=
    let bdec := KTm.var 0
    let f0 := KTm.var 7; let f1 := KTm.var 8
    let ks6 : List Nat := [1, 2, 3, 4, 5, 6]
    let bs6 : List KTm := ks6.map KTm.var
    let goal6 := KFm.imp (_ffBitImpChain bdec bs6)
      (.imp (.sub tyN1 tyN1 f0 f1) (.sub tyN1 tyN1 (.add (_ffBit bdec) f0) (_ffBitSumRHS f1 bs6)))
    let prf6 := KProof.impI (_ffBitImpChain bdec bs6)
      (.impI (.sub tyN1 tyN1 f0 f1) (_mkFFBitStepLeGo b bdec f0 f1 ks6 (.hyp 1)))
    b.add "ffbit6_step_le" [tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyTwo, tyN1, tyN1] goal6 prf6
  let b :=
    -- gadget_all_tt_imp_dec : [wi : tyWH4, wj : tyWH4, d : tySym4]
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
    let pWi11 := KProof.impE (b.lem "beq_sound" [_bxor wi10 wi01, wi11]) (.hyp 4)
    let pWj11 := KProof.impE (b.lem "beq_sound" [_bxor wj10 wj01, wj11]) (.hyp 2)
    let pD1 := KProof.impE (b.lem "beq_sound" [_bxor wi10 wj10, d1]) (.hyp 1)
    let h6_1 := KProof.eqE (.eq tyTwo (_beq (_bxor (.var 0) (ktmShift wj11)) (ktmShift (_bxor d1 d2))) ktmTT)
      (mkEqSym tyTwo (_bxor wi10 wi01) pWi11) (.hyp 0)
    let h6_2 := KProof.eqE (.eq tyTwo (_beq (_bxor (ktmShift (_bxor wi10 wi01)) (.var 0)) (ktmShift (_bxor d1 d2))) ktmTT)
      (mkEqSym tyTwo (_bxor wj10 wj01) pWj11) h6_1
    let h6_3 := KProof.eqE (.eq tyTwo (_beq (ktmShift (_bxor (_bxor wi10 wi01) (_bxor wj10 wj01))) (_bxor (.var 0) (ktmShift d2))) ktmTT)
      (mkEqSym tyTwo (_bxor wi10 wj10) pD1) h6_2
    let pSwap := b.lem "xor4_swap" [wi10, wi01, wj10, wj01]
    let h6_4 := KProof.eqE (.eq tyTwo (_beq (.var 0) (ktmShift (_bxor (_bxor wi10 wj10) d2))) ktmTT) pSwap h6_3
    let pE2 := KProof.impE (b.lem "xor_cancel_l" [_bxor wi10 wj10, _bxor wi01 wj01, d2]) h6_4
    let pDecI1 := mkEqSym tyTwo (.fst (_whDecode wi)) (.ax (.d2Fst wi10 wi01))
    let pDecJ1 := mkEqSym tyTwo (.fst (_whDecode wj)) (.ax (.d2Fst wj10 wj01))
    let pH1a := KProof.eqE (.eq tyTwo (_beq (_bxor (.var 0) (ktmShift wj10)) (ktmShift d1)) ktmTT) pDecI1 (.hyp 1)
    let pH1b := KProof.eqE (.eq tyTwo (_beq (_bxor (ktmShift (.fst (_whDecode wi))) (.var 0)) (ktmShift d1)) ktmTT) pDecJ1 pH1a
    let pDecI2 := mkEqSym tyTwo (.snd (_whDecode wi)) (.ax (.d2Snd wi10 wi01))
    let pDecJ2 := mkEqSym tyTwo (.snd (_whDecode wj)) (.ax (.d2Snd wj10 wj01))
    let pE2a := KProof.eqE (.eq tyTwo (_beq (_bxor (.var 0) (ktmShift wj01)) (ktmShift d2)) ktmTT) pDecI2 pE2
    let pE2b := KProof.eqE (.eq tyTwo (_beq (_bxor (ktmShift (.snd (_whDecode wi))) (.var 0)) (ktmShift d2)) ktmTT) pDecJ2 pE2a
    let pBdec := KProof.impE (.impE (b.lem "band_intro"
      [_beq (_bxor (.fst (_whDecode wi)) (.fst (_whDecode wj))) d1,
       _beq (_bxor (.snd (_whDecode wi)) (.snd (_whDecode wj))) d2]) pH1b) pE2b
    b.add "gadget_all_tt_imp_dec" [tyWH4, tyWH4, tySym4] goal
      (.impI (.eq tyTwo b1 ktmTT)
        (.impI (.eq tyTwo b2 ktmTT)
          (.impI (.eq tyTwo b3 ktmTT)
            (.impI (.eq tyTwo b4 ktmTT)
              (.impI (.eq tyTwo b5 ktmTT)
                (.impI (.eq tyTwo b6 ktmTT) pBdec))))))
  let b :=
    -- alpha_red_unsat_le
    let p := KTm.var 0; let phi := KTm.var 1
    let goal := KFm.sub tyN1 tyN1 (count_ff (eval_2csp4_dec p phi)) (count_ff (alpha_red p phi))
    let motive := abstractVar 1 goal
    let nilC := ktmNil tyCon2_4
    let pBaseL := mkCongClosed1 tyN1 count_ff (eval_2csp4_dec p nilC) (b.lem "eval_2csp4_dec_nil" [p])
    let pBaseR := mkCongClosed1 tyN1 count_ff (alpha_red p nilC) (b.lem "alpha_red_nil" [p])
    let pBase := mkSubEqLe (count_ff (eval_2csp4_dec p nilC)) (count_ff (ktmNil tyTwo)) (count_ff (alpha_red p nilC))
      pBaseL
      (mkLeEqSub (count_ff (ktmNil tyTwo)) (count_ff (ktmNil tyTwo)) (count_ff (alpha_red p nilC))
        ((mkSubReflOfTy tyN1 (count_ff (ktmNil tyTwo))).getD .topI)
        (mkEqSym tyN1 (count_ff (alpha_red p nilC)) pBaseR))
    let rest := KTm.var 0; let c := KTm.var 1; let pC := KTm.var 2
    let consCR := ktmCons tyCon2_4 c rest
    let wi := _wh4Nth pC (.fst (.fst c))
    let wj := _wh4Nth pC (.snd (.fst c))
    let d := KTm.snd c
    let bdec := _evalCon2_4Vals (_whDecode wi) (_whDecode wj) d
    let b1 := _chkBLR0I pC c; let b2 := _chkBLR1I pC c; let b3 := _chkBLR0J pC c
    let b4 := _chkBLR1J pC c; let b5 := _chkXorE1 pC c; let b6 := _chkXorE12 pC c
    let evR := eval_2csp4_dec pC rest
    let arR := alpha_red pC rest
    let pEvCons := mkEqTrans tyN1 (count_ff (eval_2csp4_dec pC consCR))
      (mkCongClosed1 tyN1 count_ff (eval_2csp4_dec pC consCR) (b.lem "eval_2csp4_dec_cons" [pC, c, rest]))
      (b.lem "count_ff_cons_ffbit" [bdec, evR])
    let w6 := ktmCons tyTwo b6 arR
    let w5 := ktmCons tyTwo b5 w6
    let w4 := ktmCons tyTwo b4 w5
    let w3 := ktmCons tyTwo b3 w4
    let w2 := ktmCons tyTwo b2 w3
    let s6 := KTm.add (_ffBit b6) (count_ff arR)
    let s5 := KTm.add (_ffBit b5) s6
    let s4 := KTm.add (_ffBit b4) s5
    let s3 := KTm.add (_ffBit b3) s4
    let s2 := KTm.add (_ffBit b2) s3
    let s1 := KTm.add (_ffBit b1) s2
    let pArCons := mkEqChain tyN1 (count_ff (alpha_red pC consCR))
      [ mkCongClosed1 tyN1 count_ff (alpha_red pC consCR) (b.lem "alpha_red_cons" [pC, c, rest])
      , b.lem "count_ff_cons_ffbit" [b1, w2]
      , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.var 0)) (count_ff w2) (b.lem "count_ff_cons_ffbit" [b2, w3])
      , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.var 0))) (count_ff w3)
          (b.lem "count_ff_cons_ffbit" [b3, w4])
      , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.add (ktmShift (_ffBit b3)) (.var 0))))
          (count_ff w4) (b.lem "count_ff_cons_ffbit" [b4, w5])
      , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.add (ktmShift (_ffBit b3)) (.add (ktmShift (_ffBit b4)) (.var 0)))))
          (count_ff w5) (b.lem "count_ff_cons_ffbit" [b5, w6])
      , mkCong tyN1 (.add (ktmShift (_ffBit b1)) (.add (ktmShift (_ffBit b2)) (.add (ktmShift (_ffBit b3)) (.add (ktmShift (_ffBit b4)) (.add (ktmShift (_ffBit b5)) (.var 0))))))
          (count_ff w6) (b.lem "count_ff_cons_ffbit" [b6, arR]) ]
    let pStep := KProof.impE (.impE
      (b.lem "ffbit6_step_le" [bdec, b1, b2, b3, b4, b5, b6, count_ff evR, count_ff arR])
      (b.lem "gadget_all_tt_imp_dec" [wi, wj, d])) (.hyp 0)
    let pCons := mkSubEqLe (count_ff (eval_2csp4_dec pC consCR)) (.add (_ffBit bdec) (count_ff evR)) (count_ff (alpha_red pC consCR))
      pEvCons
      (mkLeEqSub (.add (_ffBit bdec) (count_ff evR)) s1 (count_ff (alpha_red pC consCR))
        pStep (mkEqSym tyN1 (count_ff (alpha_red pC consCR)) pArCons))
    b.add "alpha_red_unsat_le" [tyProofWH, tyCSP2_4] goal
      ((mkListInd tyCon2_4 phi motive pBase pCons).getD .topI)
  -- 7. alpha_red_gap_preserve
  let b :=
    let a := KTm.var 0; let m := KTm.var 1; let u := KTm.var 2; let p := KTm.var 3; let phi := KTm.var 4
    let l0 := w2_len (eval_2csp4 u phi)
    let l1 := w2_len (alpha_red p phi)
    let f0 := count_ff (eval_2csp4_dec p phi)
    let f1 := count_ff (alpha_red p phi)
    let six := ktmNat 6
    let pAL1Eq := mkEqChain tyN1 (.mul a l1)
      [ mkCong tyN1 (.mul (ktmShift a) (.var 0)) l1 (b.lem "alpha_red_count" [u, p, phi])
      , mkEqSym tyN1 (.mul (.mul a six) l0) (b.lem "mul_assoc" [a, six, l0])
      , mkCong tyN1 (.mul (.var 0) (ktmShift l0)) (.mul a six) (b.lem "mul_comm" [a, six])
      , b.lem "mul_assoc" [six, a, l0] ]
    let pLe1 := KProof.impE (b.lem "mul_le_mono_l" [six, .mul a l0, .mul m f0]) (.hyp 0)
    let pLe2 := mkLeEqSub (.mul six (.mul a l0)) (.mul six (.mul m f0)) (.mul (.mul six m) f0)
      pLe1 (mkEqSym tyN1 (.mul (.mul six m) f0) (b.lem "mul_assoc" [six, m, f0]))
    let pLe3 := KProof.impE (b.lem "mul_le_mono_l" [.mul six m, f0, f1]) (b.lem "alpha_red_unsat_le" [p, phi])
    let pChain := mkSubEqLe (.mul a l1) (.mul six (.mul a l0)) (.mul (.mul six m) f1)
      pAL1Eq (mkLeTrans b (.mul six (.mul a l0)) (.mul (.mul six m) f0) (.mul (.mul six m) f1) pLe2 pLe3)
    let goal := KFm.imp (.sub tyN1 tyN1 (.mul a l0) (.mul m f0))
      (.sub tyN1 tyN1 (.mul a l1) (.mul (.mul six m) f1))
    b.add "alpha_red_gap_preserve" [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] goal
      (.impI (.sub tyN1 tyN1 (.mul a l0) (.mul m f0)) pChain)
  b

-- ============================================================================
-- Part 9: Full Module Verification & Exported `[IPV]` Theorems
-- ============================================================================

private def fullMod : ModBuilder :=
  buildGadgetAndMain (buildRecDefs (buildNormTheory buildN1Theory))

private def fullNamedItems : List (String × KThmEntry) :=
  fullMod.revItems.reverse

private def fullEntries : List KThmEntry :=
  fullNamedItems.map Prod.snd

private theorem all_entries_pass :
    firstFailingGo [] fullNamedItems = none := rfl

private theorem fullMod_valid : ModuleValid fullEntries :=
  checkModule_sound fullEntries (firstFailingGo_sound fullNamedItems [] all_entries_pass)

private theorem get_prv (nm : String) {ctx : Ctx} {goal : KFm}
    (hget : getEntrySpec? fullEntries (findIdxRev nm fullMod.revIdx) = some (ctx, goal, some Footprint.muIPV)) :
    NDPrv Footprint.muIPV ctx [] goal :=
  moduleValid_get_spec fullEntries (findIdxRev nm fullMod.revIdx) ctx goal Footprint.muIPV fullMod_valid hget

theorem w2_len_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  get_prv "w2_len_nil" rfl

theorem w2_len_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  get_prv "w2_len_cons" rfl

theorem count_ff_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1) :=
  get_prv "count_ff_nil" rfl

theorem count_ff_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1))))) :=
  get_prv "count_ff_cons" rfl

theorem eval_2csp4_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyAssign4] []
      (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  get_prv "eval_2csp4_at_nil" rfl

theorem eval_2csp4_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyAssign4, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo
                (_evalCon2_4Vals (_sym4Nth (.var 1) (.fst (.fst (.var 2))))
                                 (_sym4Nth (.var 1) (.snd (.fst (.var 2))))
                                 (.snd (.var 2)))
                (eval_2csp4_at (.var 0) (.var 1) (.var 3))))) :=
  get_prv "eval_2csp4_at_cons" rfl

theorem eval_2csp4_dec_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyProofWH] []
      (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  get_prv "eval_2csp4_dec_at_nil" rfl

theorem eval_2csp4_dec_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCon2_4 (.var 2) (.var 3))) (.var 0))
            (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
              (ktmCons tyTwo
                (_evalCon2_4Vals (_whDecode (_wh4Nth (.var 1) (.fst (.fst (.var 2)))))
                                 (_whDecode (_wh4Nth (.var 1) (.snd (.fst (.var 2)))))
                                 (.snd (.var 2)))
                (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3))))) :=
  get_prv "eval_2csp4_dec_at_cons" rfl

theorem alpha_red_at_nil :
    NDPrv Footprint.muIPV [tyN1, tyProofWH] []
      (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmNil tyCon2_4)) (ktmNil tyTwo)) :=
  get_prv "alpha_red_at_nil" rfl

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
  get_prv "alpha_red_at_cons" rfl

theorem wh_consistent_nil :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmNil tyCon2_4)) ktmTT) :=
  get_prv "wh_consistent_nil" rfl

theorem wh_consistent_cons :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCon2_4, tyCSP2_4] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmCons tyCon2_4 (.var 2) (.var 3)))
        (_band
          (_band (_wh4Eq (_wh4Nth (.var 1) (.fst (.fst (.var 2))))
                         (_whEncode (_sym4Nth (.var 0) (.fst (.fst (.var 2))))))
                 (_wh4Eq (_wh4Nth (.var 1) (.snd (.fst (.var 2))))
                         (_whEncode (_sym4Nth (.var 0) (.snd (.fst (.var 2)))))))
          (wh_consistent (.var 0) (.var 1) (.var 3)))) :=
  get_prv "wh_consistent_cons" rfl

theorem wh_blr_iff_codeword :
    NDPrv Footprint.muIPV [tyWH4] []
      (.and (.imp (.eq tyTwo (_whIsLinear (.var 0)) ktmTT)
                  (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0)))))
            (.imp (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0))))
                  (.eq tyTwo (_whIsLinear (.var 0)) ktmTT))) :=
  get_prv "wh_blr_iff_codeword" rfl

theorem alpha_red_count :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] []
      (.eq tyN1 (w2_len (alpha_red (.var 1) (.var 2)))
                (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 0) (.var 2))))) :=
  get_prv "alpha_red_count" rfl

theorem alpha_red_complete :
    NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] []
      (.imp (.eq tyN1 (count_ff (eval_2csp4 (.var 0) (.var 2))) ktmZeroN1)
            (.imp (.eq tyTwo (wh_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
                  (.eq tyN1 (count_ff (alpha_red (.var 1) (.var 2))) ktmZeroN1))) :=
  get_prv "alpha_red_complete" rfl

theorem alpha_red_unsat_le :
    NDPrv Footprint.muIPV [tyProofWH, tyCSP2_4] []
      (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec (.var 0) (.var 1)))
                      (count_ff (alpha_red (.var 0) (.var 1)))) :=
  get_prv "alpha_red_unsat_le" rfl

theorem alpha_red_gap_preserve :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] []
      (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_2csp4 (.var 2) (.var 4))))
                            (.mul (.var 1) (count_ff (eval_2csp4_dec (.var 3) (.var 4)))))
            (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (alpha_red (.var 3) (.var 4))))
                            (.mul (.mul (ktmNat 6) (.var 1)) (count_ff (alpha_red (.var 3) (.var 4)))))) :=
  get_prv "alpha_red_gap_preserve" rfl
