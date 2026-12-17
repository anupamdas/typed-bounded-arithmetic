import MuPVLean
open MuPVLean

theorem _unfold_zero_guard : (ktmZeroN1, kfmGuardEq tyN1 .one (.eq tyN1 (.var 0) .unit)) = (.unit, .bot) := by
  dsimp [ktmZeroN1, kfmGuardEq]

theorem _test_s3L :
    checkModule [⟨[tyN1, .one],
      kfmIff (.sub tyN1 (.sum .one tyN1) (.var 0) (.inl .one tyN1 (.var 1)))
             ((kfmGuardEq tyN1 (.sum .one tyN1) (.eq tyN1 (.var 0) (.inl .one tyN1 (.var 1)))).or
              (.sub tyN1 .one (.var 0) (.var 1))),
      some .muIPV, .ax (.s3L tyN1 (.var 0) (.var 1))⟩] = true := rfl

-- Helper: lift sub tyN1 tyN1 a b -> sub tyN1 tyN1 a (ktmSucc b)
def pfLeSuccStep (a b : KTm) (pLe : KProof) : KProof :=
  let sumTy := Ty.sum .one tyN1
  let inrB := KTm.inr .one tyN1 b
  let g1 := kfmGuardEq tyN1 sumTy (.eq tyN1 a inrB)
  let pInr : KProof := .impE (.andE2 (.ax (.s3R .one a b))) (.orI2 g1 pLe)
  let g2 := kfmGuardEq tyN1 tyN1 (.eq tyN1 a (ktmSucc b))
  .impE (.andE2 (.ax (.s4 fN1 a inrB))) (.orI2 g2 pInr)

-- Test pf_succ_le_mono in [tyN1, tyN1]: (.var 0 <= .var 1) -> (ktmSucc (.var 0) <= ktmSucc (.var 1))
def pfSuccLeMono : Option KProof :=
  let x := KTm.var 1
  let y := KTm.var 0
  let phi : KFm := .imp (.sub tyN1 tyN1 x y) (.sub tyN1 tyN1 (ktmSucc x) (ktmSucc y))
  -- Base case in [tyN1, tyN1]: .var 0 <= 0 -> succ (.var 0) <= succ 0
  let x0 := KTm.var 0
  let goalBase := KFm.sub tyN1 tyN1 (ktmSucc x0) (ktmSucc ktmZeroN1)
  let pRefl0 := (mkSubReflOfTy tyN1 (ktmSucc ktmZeroN1)).getD (.eqI x0)
  let pBaseEq : KProof :=
    .eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1)) (mkEqSym tyN1 x0 (.hyp 0)) pRefl0
  let inl0 := KTm.inl .one tyN1 .unit
  let gL := kfmGuardEq tyN1 (.sum .one tyN1) (.eq tyN1 x0 inl0)
  let pBaseUnit : KProof :=
    .botE goalBase (.impE (.andE1 (.ax (.s1 x0))) (.hyp 0))
  let pBaseInl : KProof :=
    .orE (.impE (.andE1 (.ax (.s3L tyN1 x0 .unit))) (.hyp 0))
      (.botE goalBase (.hyp 0))
      pBaseUnit
  let pBase : KProof :=
    .impI (.sub tyN1 tyN1 x0 ktmZeroN1)
      (.orE (.impE (.andE1 (.ax (.s4 fN1 x0 inl0))) (.hyp 0)) pBaseEq pBaseInl)
  -- Step case in [tyN1, tyN1, tyN1]: Var 0 = k, Var 1 = x, Hyp 0 = phi[k]
  let k := KTm.var 0
  let xs := KTm.var 1
  let goalStep := KFm.sub tyN1 tyN1 (ktmSucc xs) (ktmSucc (ktmSucc k))
  let pReflS := (mkSubReflOfTy tyN1 (ktmSucc (ktmSucc k))).getD (.eqI k)
  let pStepEq : KProof :=
    .eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k)))) (mkEqSym tyN1 xs (.hyp 0)) pReflS
  let inrK := KTm.inr .one tyN1 k
  -- In this branch, hyp stack has: Hyp 0 = (xs <= k), Hyp 1 = (xs <= inrK), Hyp 2 = (xs <= succ k), Hyp 3 = phi[k]
  let pStepLe : KProof :=
    pfLeSuccStep (ktmSucc xs) (ktmSucc k) (.impE (.hyp 3) (.hyp 0))
  let pStepInr : KProof :=
    .orE (.impE (.andE1 (.ax (.s3R .one xs k))) (.hyp 0))
      (.botE goalStep (.hyp 0))
      pStepLe
  let pStep : KProof :=
    .impI (.sub tyN1 tyN1 xs (ktmSucc k))
      (.orE (.impE (.andE1 (.ax (.s4 fN1 xs inrK))) (.hyp 0)) pStepEq pStepInr)
  mkN1Ind (.var 1) phi pBase pStep

theorem _test_succ_le_mono :
    (match pfSuccLeMono with
     | some p => checkModule [⟨[tyN1, tyN1],
         .imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1))),
         some .muIPV, p⟩]
     | none => false) = true := rfl
