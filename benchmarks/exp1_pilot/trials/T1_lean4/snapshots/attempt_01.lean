import MuPVLean
open MuPVLean

private abbrev bnot' (x : KTm) : KTm := .case x ktmTT ktmFF
private abbrev band' (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private abbrev bor' (a b : KTm) : KTm := .case a (ktmShift b) ktmTT

def bxor (a b : KTm) : KTm :=
  .case a (ktmShift b) (.case (ktmShift b) ktmTT ktmFF)

def maj3 (a b c : KTm) : KTm :=
  .case a
    (.case (ktmShift b) ktmFF (ktmShift (ktmShift c)))
    (.case (ktmShift b) (ktmShift (ktmShift c)) ktmTT)

private def shiftKTmAt (cutoff : Nat) : KTm → KTm
  | .var n => if n < cutoff then .var n else .var (n + 1)
  | .absurd s r => .absurd s (shiftKTmAt cutoff r)
  | .unit => .unit
  | .pair a b => .pair (shiftKTmAt cutoff a) (shiftKTmAt cutoff b)
  | .fst r => .fst (shiftKTmAt cutoff r)
  | .snd r => .snd (shiftKTmAt cutoff r)
  | .inl s t r => .inl s t (shiftKTmAt cutoff r)
  | .inr s t r => .inr s t (shiftKTmAt cutoff r)
  | .case r u v => .case (shiftKTmAt cutoff r) (shiftKTmAt (cutoff + 1) u) (shiftKTmAt (cutoff + 1) v)
  | .in_ f r => .in_ f (shiftKTmAt cutoff r)
  | .out r => .out (shiftKTmAt cutoff r)
  | .map g alphas v bs => .map g alphas (shiftKTmAt cutoff v) (bs.map (shiftKTmAt (cutoff + 1)))
  | .norm r => .norm (shiftKTmAt cutoff r)
  | .add m n => .add (shiftKTmAt cutoff m) (shiftKTmAt cutoff n)
  | .mul m n => .mul (shiftKTmAt cutoff m) (shiftKTmAt cutoff n)
  | .iter fBody targetTy scrut step bound =>
      .iter fBody targetTy (shiftKTmAt cutoff scrut) (shiftKTmAt (cutoff + 1) step) (shiftKTmAt cutoff bound)

private def subst0Unit : KTm → Nat → KTm
  | .var n, d => if n == d then .unit else if n > d then .var (n - 1) else .var n
  | .absurd s r, d => .absurd s (subst0Unit r d)
  | .unit, _ => .unit
  | .pair a b, d => .pair (subst0Unit a d) (subst0Unit b d)
  | .fst r, d => .fst (subst0Unit r d)
  | .snd r, d => .snd (subst0Unit r d)
  | .inl s t r, d => .inl s t (subst0Unit r d)
  | .inr s t r, d => .inr s t (subst0Unit r d)
  | .case r u v, d => .case (subst0Unit r d) (subst0Unit u (d + 1)) (subst0Unit v (d + 1))
  | .in_ f r, d => .in_ f (subst0Unit r d)
  | .out r, d => .out (subst0Unit r d)
  | .map g alphas v bs, d => .map g alphas (subst0Unit v d) (bs.map (fun b => subst0Unit b (d + 1)))
  | .norm r, d => .norm (subst0Unit r d)
  | .add m n, d => .add (subst0Unit m d) (subst0Unit n d)
  | .mul m n, d => .mul (subst0Unit m d) (subst0Unit n d)
  | .iter fBody targetTy scrut step bound, d =>
      .iter fBody targetTy (subst0Unit scrut d) (subst0Unit step (d + 1)) (subst0Unit bound d)

private def evalTwo : Nat → KTm → Option (KTm × KProof)
  | 0, _ => none
  | fuel + 1, t =>
      if t == ktmFF then some (ktmFF, KProof.eqI tyTwo ktmFF)
      else if t == ktmTT then some (ktmTT, KProof.eqI tyTwo ktmTT)
      else match t with
      | .case scrut u v => do
          let (sv, pScrut) ← evalTwo fuel scrut
          let tmpl := .case (.var 0) (shiftKTmAt 1 u) (shiftKTmAt 1 v)
          let pCong := mkCong tyTwo tmpl scrut pScrut
          if sv == ktmFF then
            let pBeta := KProof.ax (KAxiom.d3BetaL .one .one .unit u v)
            let branch := subst0Unit u 0
            let (rv, pBranch) ← evalTwo fuel branch
            let p1 := mkEqTrans tyTwo t pCong pBeta
            some (rv, mkEqTrans tyTwo t p1 pBranch)
          else if sv == ktmTT then
            let pBeta := KProof.ax (KAxiom.d3BetaR .one .one .unit u v)
            let branch := subst0Unit v 0
            let (rv, pBranch) ← evalTwo fuel branch
            let p1 := mkEqTrans tyTwo t pCong pBeta
            some (rv, mkEqTrans tyTwo t p1 pBranch)
          else none
      | _ => none

private def proveTwoEq (lhs rhs : KTm) : KProof :=
  match evalTwo 64 lhs, evalTwo 64 rhs with
  | some (vL, pL), some (vR, pR) =>
      if vL == vR then
        mkEqTrans tyTwo lhs pL (mkEqSym tyTwo rhs pR)
      else KProof.eqI tyTwo lhs
  | _, _ => KProof.eqI tyTwo lhs

private def mkSingleThm (name : String) (ctx : Ctx) (goal : KFm) (proof : KProof) : KThmEntry :=
  { name := name, budget := some Footprint.muIPV, ctx := ctx, goal := goal, proof := proof }

private def bxorSpecGoal : KFm :=
  .and (.eq tyTwo (bxor ktmFF ktmFF) ktmFF)
    (.and (.eq tyTwo (bxor ktmFF ktmTT) ktmTT)
      (.and (.eq tyTwo (bxor ktmTT ktmFF) ktmTT)
        (.eq tyTwo (bxor ktmTT ktmTT) ktmFF)))

private def bxorSpecEntry : KThmEntry :=
  mkSingleThm "bxor_spec" [] bxorSpecGoal
    (KProof.andI
      (proveTwoEq (bxor ktmFF ktmFF) ktmFF)
      (KProof.andI
        (proveTwoEq (bxor ktmFF ktmTT) ktmTT)
        (KProof.andI
          (proveTwoEq (bxor ktmTT ktmFF) ktmTT)
          (proveTwoEq (bxor ktmTT ktmTT) ktmFF))))

theorem bxor_spec :
    NDPrv Footprint.muIPV [] []
      (.and (.eq tyTwo (bxor ktmFF ktmFF) ktmFF)
        (.and (.eq tyTwo (bxor ktmFF ktmTT) ktmTT)
          (.and (.eq tyTwo (bxor ktmTT ktmFF) ktmTT)
            (.eq tyTwo (bxor ktmTT ktmTT) ktmFF)))) :=
  checkSingle_sound bxorSpecEntry Footprint.muIPV rfl (by decide)

private def maj3SpecEntry : KThmEntry :=
  mkSingleThm "maj3_spec" [tyTwo, tyTwo]
    (.and (.eq tyTwo (maj3 ktmFF (.var 0) (.var 1)) (band' (.var 0) (.var 1)))
      (.eq tyTwo (maj3 ktmTT (.var 0) (.var 1)) (bor' (.var 0) (.var 1))))
    (KProof.andI
      (KProof.ax (KAxiom.d3BetaL .one .one .unit (.case (.var 1) ktmFF (.var 3)) (.case (.var 1) (.var 3) ktmTT)))
      (KProof.ax (KAxiom.d3BetaR .one .one .unit (.case (.var 1) ktmFF (.var 3)) (.case (.var 1) (.var 3) ktmTT))))

theorem maj3_spec :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.and (.eq tyTwo (maj3 ktmFF (.var 0) (.var 1)) (band' (.var 0) (.var 1)))
        (.eq tyTwo (maj3 ktmTT (.var 0) (.var 1)) (bor' (.var 0) (.var 1)))) :=
  checkSingle_sound maj3SpecEntry Footprint.muIPV rfl (by decide)

private def bxorCancelEntry : KThmEntry :=
  let motiveA : KFm := .eq tyTwo (bxor (.var 0) (bxor (.var 0) (.var 2))) (.var 2)
  let mkBranchA (ca : KTm) : KProof :=
    let motiveB : KFm := .eq tyTwo (bxor ca (bxor ca (.var 0))) (.var 0)
    mkTwoCases (.var 1) motiveB
      (proveTwoEq (bxor ca (bxor ca ktmFF)) ktmFF)
      (proveTwoEq (bxor ca (bxor ca ktmTT)) ktmTT)
  mkSingleThm "bxor_cancel_l" [tyTwo, tyTwo]
    (.eq tyTwo (bxor (.var 0) (bxor (.var 0) (.var 1))) (.var 1))
    (mkTwoCases (.var 0) motiveA (mkBranchA ktmFF) (mkBranchA ktmTT))

theorem bxor_cancel_l :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.eq tyTwo (bxor (.var 0) (bxor (.var 0) (.var 1))) (.var 1)) :=
  checkSingle_sound bxorCancelEntry Footprint.muIPV rfl (by decide)

private def maj3DemorganEntry : KThmEntry :=
  let motiveA : KFm :=
    .eq tyTwo
      (maj3 (bnot' (.var 0)) (bnot' (.var 2)) (bnot' (.var 3)))
      (bnot' (maj3 (.var 0) (.var 2) (.var 3)))
  let mkBranchA (ca : KTm) : KProof :=
    let motiveB : KFm :=
      .eq tyTwo
        (maj3 (bnot' ca) (bnot' (.var 0)) (bnot' (.var 3)))
        (bnot' (maj3 ca (.var 0) (.var 3)))
    let mkBranchB (cb : KTm) : KProof :=
      let motiveC : KFm :=
        .eq tyTwo
          (maj3 (bnot' ca) (bnot' cb) (bnot' (.var 0)))
          (bnot' (maj3 ca cb (.var 0)))
      mkTwoCases (.var 2) motiveC
        (proveTwoEq (maj3 (bnot' ca) (bnot' cb) (bnot' ktmFF)) (bnot' (maj3 ca cb ktmFF)))
        (proveTwoEq (maj3 (bnot' ca) (bnot' cb) (bnot' ktmTT)) (bnot' (maj3 ca cb ktmTT)))
    mkTwoCases (.var 1) motiveB (mkBranchB ktmFF) (mkBranchB ktmTT)
  mkSingleThm "maj3_demorgan" [tyTwo, tyTwo, tyTwo]
    (.eq tyTwo
      (maj3 (bnot' (.var 0)) (bnot' (.var 1)) (bnot' (.var 2)))
      (bnot' (maj3 (.var 0) (.var 1) (.var 2))))
    (mkTwoCases (.var 0) motiveA (mkBranchA ktmFF) (mkBranchA ktmTT))

theorem maj3_demorgan :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.eq tyTwo
        (maj3 (bnot' (.var 0)) (bnot' (.var 1)) (bnot' (.var 2)))
        (bnot' (maj3 (.var 0) (.var 1) (.var 2)))) :=
  checkSingle_sound maj3DemorganEntry Footprint.muIPV rfl (by decide)
