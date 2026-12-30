import MuPVLean
open MuPVLean

def amp_unsat_at (cap u0 k : KTm) : KTm :=
  .iter fN1 tyN1 k (.case (.var 0) (ktmShift (ktmShift u0)) (.add (.var 0) (.var 0))) cap

-- Macro substitution sanity check
private example (c0 c1 c2 : KTm) :
    ktmSubst (scons c0 (scons c1 (scons c2 KTm.var))) (amp_unsat_at (.var 0) (.var 1) (.var 2)) =
      amp_unsat_at c0 c1 c2 := rfl

-- ============================================================================
-- Private KProof Combinators
-- ============================================================================

private def mkEqChainGo (sig : Ty) (s : KTm) (acc : KProof) : List KProof → KProof
  | [] => acc
  | p :: rest => mkEqChainGo sig s (mkEqTrans sig s acc p) rest

private def mkEqChain (sig : Ty) (s : KTm) : List KProof → KProof
  | [] => .eqI s
  | p :: rest => mkEqChainGo sig s p rest

private def mkAddCongL (a1 b : KTm) (pA : KProof) : KProof :=
  mkCong tyN1 (.add (.var 0) (ktmShift b)) a1 pA

private def mkAddCongR (a b1 : KTm) (pB : KProof) : KProof :=
  mkCong tyN1 (.add (ktmShift a) (.var 0)) b1 pB

private def mkAddCong (a1 a2 b1 : KTm) (pA pB : KProof) : KProof :=
  mkEqTrans tyN1 (.add a1 b1) (mkAddCongL a1 b1 pA) (mkAddCongR a2 b1 pB)

private def mkMulCongL (a1 b : KTm) (pA : KProof) : KProof :=
  mkCong tyN1 (.mul (.var 0) (ktmShift b)) a1 pA

private def mkMulCongR (a b1 : KTm) (pB : KProof) : KProof :=
  mkCong tyN1 (.mul (ktmShift a) (.var 0)) b1 pB

private def mkSubRwL (r : KTm) (pEqL pSub : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift r)) pEqL pSub

private def mkSubRwR (l : KTm) (pEqR pSub : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (ktmShift l) (.var 0)) pEqR pSub

private def mkLeTrans (a b c : KTm) (pAB pBC : KProof) : KProof :=
  .impE (.ax (.s5Trans a b c)) (.andI pAB pBC)

private def mkN1Refl (a : KTm) : KProof :=
  (mkSubReflOfTy tyN1 a).getD .topI

-- ============================================================================
-- Group A: N1 Ring & Order Entries (Indices 0 .. 20)
-- ============================================================================

-- 0: m + 0 = m
private def lidAddZeroR : Nat := 0
private def entryAddZeroR : KThmEntry :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let pBase := KProof.ax (.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc : KProof :=
    let axStep := KProof.ax (.n1AddSucc k ktmZeroN1)
    let congSucc := mkCong tyN1 (ktmSucc (.var 0)) (.add k ktmZeroN1) (.hyp 0)
    mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1) axStep congSucc
  { ctx := [tyN1]
  , goal := kfmSubst0 m phi
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- 1: m + succ(n) = succ(m + n)
private def lidAddSuccR : Nat := 1
private def entryAddSuccR : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nShifted := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc nShifted)) (ktmSucc (.add (.var 0) nShifted))
  let pBase : KProof :=
    let p1 := KProof.ax (.n1AddZero (ktmSucc (.var 1)))
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.var 1)
      (mkEqSym tyN1 (.add ktmZeroN1 (.var 1)) (.ax (.n1AddZero (.var 1))))
    mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc (.var 1))) p1 p2
  let k := KTm.var 0
  let nInStep := KTm.var 2
  let pSucc : KProof :=
    let p1 := KProof.ax (.n1AddSucc k (ktmSucc nInStep))
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k (ktmSucc nInStep)) (.hyp 0)
    let p3 := mkCong tyN1 (ktmSucc (.var 0)) (ktmSucc (.add k nInStep))
      (mkEqSym tyN1 (.add (ktmSucc k) nInStep) (.ax (.n1AddSucc k nInStep)))
    mkEqChain tyN1 (.add (ktmSucc k) (ktmSucc nInStep)) [p1, p2, p3]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- 2: m + n = n + m
private def lidAddComm : Nat := 2
private def entryAddComm : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nShifted := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) nShifted) (.add nShifted (.var 0))
  let pBase : KProof :=
    let p1 := KProof.ax (.n1AddZero (.var 1))
    let p2 := mkEqSym tyN1 (.add (.var 1) ktmZeroN1) (.lemma lidAddZeroR [.var 1])
    mkEqTrans tyN1 (.add ktmZeroN1 (.var 1)) p1 p2
  let k := KTm.var 0
  let nInStep := KTm.var 2
  let pSucc : KProof :=
    let p1 := KProof.ax (.n1AddSucc k nInStep)
    let p2 := mkCong tyN1 (ktmSucc (.var 0)) (.add k nInStep) (.hyp 0)
    let p3 := mkEqSym tyN1 (.add nInStep (ktmSucc k)) (.lemma lidAddSuccR [nInStep, k])
    mkEqChain tyN1 (.add (ktmSucc k) nInStep) [p1, p2, p3]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m n) (.add n m)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- 3: (a + b) + c = a + (b + c)
private def lidAddAssoc : Nat := 3
private def entryAddAssoc : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.add (.var 0) (.var 2)) (.var 3))
                         (.add (.var 0) (.add (.var 2) (.var 3)))
  let pBase : KProof :=
    let p1 := mkAddCongL (.add ktmZeroN1 b) c (.ax (.n1AddZero b))
    let p2 := mkEqSym tyN1 (.add ktmZeroN1 (.add b c)) (.ax (.n1AddZero (.add b c)))
    mkEqTrans tyN1 (.add (.add ktmZeroN1 b) c) p1 p2
  let pSucc : KProof :=
    let k := KTm.var 0
    let bS := KTm.var 2
    let cS := KTm.var 3
    let p1 := mkAddCongL (.add (ktmSucc k) bS) cS (.ax (.n1AddSucc k bS))
    let p2 := KProof.ax (.n1AddSucc (.add k bS) cS)
    let p3 := mkCong tyN1 (ktmSucc (.var 0)) (.add (.add k bS) cS) (.hyp 0)
    let p4 := mkEqSym tyN1 (.add (ktmSucc k) (.add bS cS)) (.ax (.n1AddSucc k (.add bS cS)))
    mkEqChain tyN1 (.add (.add (ktmSucc k) bS) cS) [p1, p2, p3, p4]
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.add (.add a b) c) (.add a (.add b c))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind a phi pBase pSucc).getD .topI }

-- 4: m * 0 = 0
private def lidMulZeroR : Nat := 4
private def entryMulZeroR : KThmEntry :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1
  let pBase := KProof.ax (.n1MulZero ktmZeroN1)
  let pSucc : KProof :=
    let k := KTm.var 0
    let p1 := KProof.ax (.n1MulSucc k ktmZeroN1)
    let p2 := KProof.ax (.n1AddZero (.mul k ktmZeroN1))
    mkEqChain tyN1 (.mul (ktmSucc k) ktmZeroN1) [p1, p2, .hyp 0]
  { ctx := [tyN1]
  , goal := .eq tyN1 (.mul m ktmZeroN1) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- 5: m * succ(n) = m + (m * n)
private def lidMulSuccR : Nat := 5
private def entryMulSuccR : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let phi := KFm.eq tyN1 (.mul (.var 0) (ktmSucc (.var 2)))
                         (.add (.var 0) (.mul (.var 0) (.var 2)))
  let pBase : KProof :=
    let p1 := KProof.ax (.n1MulZero (ktmSucc n))
    let p2 := mkEqSym tyN1 (.mul ktmZeroN1 n) (.ax (.n1MulZero n))
    let p3 := mkEqSym tyN1 (.add ktmZeroN1 (.mul ktmZeroN1 n))
      (.ax (.n1AddZero (.mul ktmZeroN1 n)))
    mkEqChain tyN1 (.mul ktmZeroN1 (ktmSucc n)) [p1, p2, p3]
  let pSucc : KProof :=
    let k := KTm.var 0
    let nS := KTm.var 2
    let p1 := KProof.ax (.n1MulSucc k (ktmSucc nS))
    let p2 := mkAddCongR (ktmSucc nS) (.mul k (ktmSucc nS)) (.hyp 0)
    let p3 := KProof.ax (.n1AddSucc nS (.add k (.mul k nS)))
    let pMid := mkEqChain tyN1 (.add nS (.add k (.mul k nS)))
      [ mkEqSym tyN1 (.add (.add nS k) (.mul k nS)) (.lemma lidAddAssoc [nS, k, .mul k nS])
      , mkAddCongL (.add nS k) (.mul k nS) (.lemma lidAddComm [nS, k])
      , .lemma lidAddAssoc [k, nS, .mul k nS] ]
    let p4 := mkCong tyN1 (ktmSucc (.var 0)) (.add nS (.add k (.mul k nS))) pMid
    let p5 := mkEqSym tyN1 (.add (ktmSucc k) (.add nS (.mul k nS)))
      (.ax (.n1AddSucc k (.add nS (.mul k nS))))
    let p6 := mkAddCongR (ktmSucc k) (.add nS (.mul k nS))
      (mkEqSym tyN1 (.mul (ktmSucc k) nS) (.ax (.n1MulSucc k nS)))
    mkEqChain tyN1 (.mul (ktmSucc k) (ktmSucc nS)) [p1, p2, p3, p4, p5, p6]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.mul m (ktmSucc n)) (.add m (.mul m n))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- 6: m * n = n * m
private def lidMulComm : Nat := 6
private def entryMulComm : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let phi := KFm.eq tyN1 (.mul (.var 0) (.var 2)) (.mul (.var 2) (.var 0))
  let pBase : KProof :=
    mkEqTrans tyN1 (.mul ktmZeroN1 n)
      (.ax (.n1MulZero n))
      (mkEqSym tyN1 (.mul n ktmZeroN1) (.lemma lidMulZeroR [n]))
  let pSucc : KProof :=
    let k := KTm.var 0
    let nS := KTm.var 2
    let p1 := KProof.ax (.n1MulSucc k nS)
    let p2 := mkAddCongR nS (.mul k nS) (.hyp 0)
    let p3 := mkEqSym tyN1 (.mul nS (ktmSucc k)) (.lemma lidMulSuccR [nS, k])
    mkEqChain tyN1 (.mul (ktmSucc k) nS) [p1, p2, p3]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.mul m n) (.mul n m)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

-- 7: (a + b) * c = (a * c) + (b * c)
private def lidMulAddDistrR : Nat := 7
private def entryMulAddDistrR : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let phi := KFm.eq tyN1 (.mul (.add (.var 0) (.var 2)) (.var 3))
                         (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 3)))
  let pBase : KProof :=
    let p1 := mkMulCongL (.add ktmZeroN1 b) c (.ax (.n1AddZero b))
    let p2 := mkEqSym tyN1 (.add ktmZeroN1 (.mul b c)) (.ax (.n1AddZero (.mul b c)))
    let p3 := mkAddCongL ktmZeroN1 (.mul b c)
      (mkEqSym tyN1 (.mul ktmZeroN1 c) (.ax (.n1MulZero c)))
    mkEqChain tyN1 (.mul (.add ktmZeroN1 b) c) [p1, p2, p3]
  let pSucc : KProof :=
    let k := KTm.var 0
    let bS := KTm.var 2
    let cS := KTm.var 3
    let p1 := mkMulCongL (.add (ktmSucc k) bS) cS (.ax (.n1AddSucc k bS))
    let p2 := KProof.ax (.n1MulSucc (.add k bS) cS)
    let p3 := mkAddCongR cS (.mul (.add k bS) cS) (.hyp 0)
    let p4 := mkEqSym tyN1 (.add (.add cS (.mul k cS)) (.mul bS cS))
      (.lemma lidAddAssoc [cS, .mul k cS, .mul bS cS])
    let p5 := mkAddCongL (.add cS (.mul k cS)) (.mul bS cS)
      (mkEqSym tyN1 (.mul (ktmSucc k) cS) (.ax (.n1MulSucc k cS)))
    mkEqChain tyN1 (.mul (.add (ktmSucc k) bS) cS) [p1, p2, p3, p4, p5]
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind a phi pBase pSucc).getD .topI }

-- 8: a * (b + c) = (a * b) + (a * c)
private def lidMulAddDistrL : Nat := 8
private def entryMulAddDistrL : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let p1 := KProof.lemma lidMulComm [a, .add b c]
  let p2 := KProof.lemma lidMulAddDistrR [b, c, a]
  let p3 := mkAddCong (.mul b a) (.mul a b) (.mul c a)
    (.lemma lidMulComm [b, a]) (.lemma lidMulComm [c, a])
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  , budget := some Footprint.muIPV
  , proof := mkEqChain tyN1 (.mul a (.add b c)) [p1, p2, p3] }

-- 9: (a * b) * c = a * (b * c)
private def lidMulAssoc : Nat := 9
private def entryMulAssoc : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let phi := KFm.eq tyN1 (.mul (.mul (.var 0) (.var 2)) (.var 3))
                         (.mul (.var 0) (.mul (.var 2) (.var 3)))
  let pBase : KProof :=
    let p1 := mkMulCongL (.mul ktmZeroN1 b) c (.ax (.n1MulZero b))
    let p2 := KProof.ax (.n1MulZero c)
    let p3 := mkEqSym tyN1 (.mul ktmZeroN1 (.mul b c)) (.ax (.n1MulZero (.mul b c)))
    mkEqChain tyN1 (.mul (.mul ktmZeroN1 b) c) [p1, p2, p3]
  let pSucc : KProof :=
    let k := KTm.var 0
    let bS := KTm.var 2
    let cS := KTm.var 3
    let p1 := mkMulCongL (.mul (ktmSucc k) bS) cS (.ax (.n1MulSucc k bS))
    let p2 := KProof.lemma lidMulAddDistrR [bS, .mul k bS, cS]
    let p3 := mkAddCongR (.mul bS cS) (.mul (.mul k bS) cS) (.hyp 0)
    let p4 := mkEqSym tyN1 (.mul (ktmSucc k) (.mul bS cS)) (.ax (.n1MulSucc k (.mul bS cS)))
    mkEqChain tyN1 (.mul (.mul (ktmSucc k) bS) cS) [p1, p2, p3, p4]
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul (.mul a b) c) (.mul a (.mul b c))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind a phi pBase pSucc).getD .topI }

-- 10: x <= succ(x)
private def lidLeSucc : Nat := 10
private def entryLeSucc : KThmEntry :=
  let x := KTm.var 0
  let s3r := KProof.ax (.s3R .one x x)
  let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot (mkN1Refl x))
  let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
  let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
  { ctx := [tyN1], goal := .sub tyN1 tyN1 x (ktmSucc x), budget := some Footprint.muIPV, proof := prf }

-- 11: 0 <= x
private def lidLeZero : Nat := 11
private def entryLeZero : KThmEntry :=
  let n := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := mkN1Refl ktmZeroN1
  let k := KTm.var 0
  let pSucc : KProof :=
    mkLeTrans ktmZeroN1 k (ktmSucc k) (.hyp 0) (.lemma lidLeSucc [k])
  { ctx := [tyN1]
  , goal := phi
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind n phi pBase pSucc).getD .topI }

-- 12: m <= n -> succ(m) <= succ(n) (in [n, m])
private def lidSuccLeMonoSwapped : Nat := 12
private def entrySuccLeMonoSwapped : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 2) (.var 0))
                     (.sub tyN1 tyN1 (ktmSucc (.var 2)) (ktmSucc (.var 0)))
  let pBase : KProof :=
    let m0 := KTm.var 1
    let s4 := KProof.ax (.s4 fN1 m0 (.inl .one tyN1 .unit))
    let hMSubInlOr := KProof.impE (.andE1 s4) (.hyp 0)
    let refl0 := mkN1Refl (ktmSucc ktmZeroN1)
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
    let hOr := KProof.impE (.andE1 s4) (.hyp 0)
    let reflSucc := mkN1Refl (ktmSucc (ktmSucc k))
    let brEq := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k))))
      (mkEqSym tyN1 mS (.hyp 0)) reflSucc
    let s3r := KProof.ax (.s3R .one mS k)
    let hOr2 := KProof.impE (.andE1 s3r) (.hyp 0)
    let brBot := KProof.botE goalS (.hyp 0)
    let brSub := mkLeTrans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))
      (.impE (.hyp 3) (.hyp 0)) (.lemma lidLeSucc [ktmSucc k])
    let brSum := KProof.orE hOr2 brBot brSub
    .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq brSum)
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 1) (.var 0))
                 (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind (.var 0) phi pBase pSucc).getD .topI }

-- 13: a <= b -> succ(a) <= succ(b)
private def lidSuccLeMono : Nat := 13
private def entrySuccLeMono : KThmEntry :=
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 0) (.var 1))
                 (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
  , budget := some Footprint.muIPV
  , proof := .lemma lidSuccLeMonoSwapped [.var 1, .var 0] }

-- 14: succ(a) <= succ(b) -> a <= b
private def lidSuccLeCancel : Nat := 14
private def entrySuccLeCancel : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let predSuccEq (x : KTm) : KProof :=
    let pOut := KProof.ax (.d4Beta fN1 (.inr .one tyN1 x))
    let pCaseOut := mkCong tyN1 (.case (.var 0) ktmZeroN1 (.var 0)) (.out (ktmSucc x)) pOut
    let pCaseBeta := KProof.ax (.d3BetaR .one x ktmZeroN1 (.var 0))
    mkEqTrans tyN1 (.case (.out (ktmSucc x)) ktmZeroN1 (.var 0)) pCaseOut pCaseBeta
  let s4Ax := KProof.ax (.s4 fN1 (ktmSucc a) (.inr .one tyN1 b))
  let hOr1 := KProof.impE (.andE1 s4Ax) (.hyp 0)
  let brEq : KProof :=
    let predTemplate := KTm.case (.out (.var 0)) ktmZeroN1 (.var 0)
    let pCong := mkCong tyN1 predTemplate (ktmSucc a) (.hyp 0)
    let pAEqPred := mkEqSym tyN1 (.case (.out (ktmSucc a)) ktmZeroN1 (.var 0)) (predSuccEq a)
    let pAEqB := mkEqChain tyN1 a [pAEqPred, pCong, predSuccEq b]
    mkSubRwR a pAEqB (mkN1Refl a)
  let brInr : KProof :=
    let s3rAx := KProof.ax (.s3R .one (ktmSucc a) b)
    let hOr2 := KProof.impE (.andE1 s3rAx) (.hyp 0)
    let brBot := KProof.botE (.sub tyN1 tyN1 a b) (.hyp 0)
    let brSub := mkLeTrans a (ktmSucc a) b (.lemma lidLeSucc [a]) (.hyp 0)
    KProof.orE hOr2 brBot brSub
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (ktmSucc a) (ktmSucc b)) (.sub tyN1 tyN1 a b)
  , budget := some Footprint.muIPV
  , proof := .impI (.sub tyN1 tyN1 (ktmSucc a) (ktmSucc b)) (.orE hOr1 brEq brInr) }

-- 15: a <= a + b
private def lidLeAddR : Nat := 15
private def entryLeAddR : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let phi := KFm.sub tyN1 tyN1 (.var 1) (.add (.var 1) (.var 0))
  let pBase : KProof :=
    mkSubRwR a (mkEqSym tyN1 (.add a ktmZeroN1) (.lemma lidAddZeroR [a])) (mkN1Refl a)
  let pSucc : KProof :=
    let k := KTm.var 0
    let aS := KTm.var 1
    let pLe := mkLeTrans aS (.add aS k) (ktmSucc (.add aS k))
      (.hyp 0) (.lemma lidLeSucc [.add aS k])
    mkSubRwR aS (mkEqSym tyN1 (.add aS (ktmSucc k)) (.lemma lidAddSuccR [aS, k])) pLe
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 a (.add a b)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind b phi pBase pSucc).getD .topI }

-- 16: a <= b -> a + c <= b + c
private def lidAddLeMonoR : Nat := 16
private def entryAddLeMonoR : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 1) (.var 2))
                     (.sub tyN1 tyN1 (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0)))
  let pBase : KProof :=
    let pL := mkSubRwL b (mkEqSym tyN1 (.add a ktmZeroN1) (.lemma lidAddZeroR [a])) (.hyp 0)
    let pLR := mkSubRwR (.add a ktmZeroN1)
      (mkEqSym tyN1 (.add b ktmZeroN1) (.lemma lidAddZeroR [b])) pL
    .impI (.sub tyN1 tyN1 a b) pLR
  let pSucc : KProof :=
    let k := KTm.var 0
    let aS := KTm.var 1
    let bS := KTm.var 2
    let pIH := KProof.impE (.hyp 1) (.hyp 0)
    let pSuccLe := KProof.impE (.lemma lidSuccLeMono [.add aS k, .add bS k]) pIH
    let pL := mkSubRwL (ktmSucc (.add bS k))
      (mkEqSym tyN1 (.add aS (ktmSucc k)) (.lemma lidAddSuccR [aS, k])) pSuccLe
    let pLR := mkSubRwR (.add aS (ktmSucc k))
      (mkEqSym tyN1 (.add bS (ktmSucc k)) (.lemma lidAddSuccR [bS, k])) pL
    .impI (.sub tyN1 tyN1 aS bS) pLR
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 a b) (.sub tyN1 tyN1 (.add a c) (.add b c))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind c phi pBase pSucc).getD .topI }

-- 17: a <= b -> c <= d -> a + c <= b + d
private def lidAddLeMono : Nat := 17
private def entryAddLeMono : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let d := KTm.var 3
  let p1 := KProof.impE (.lemma lidAddLeMonoR [a, b, c]) (.hyp 1)
  let p2 := KProof.impE (.lemma lidAddLeMonoR [c, d, b]) (.hyp 0)
  let p2L := mkSubRwL (.add d b) (.lemma lidAddComm [c, b]) p2
  let p2LR := mkSubRwR (.add b c) (.lemma lidAddComm [d, b]) p2L
  { ctx := [tyN1, tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 a b)
                 (.imp (.sub tyN1 tyN1 c d) (.sub tyN1 tyN1 (.add a c) (.add b d)))
  , budget := some Footprint.muIPV
  , proof := .impI (.sub tyN1 tyN1 a b)
               (.impI (.sub tyN1 tyN1 c d) (mkLeTrans (.add a c) (.add b c) (.add b d) p1 p2LR)) }

-- 18: a + c <= b + c -> a <= b
private def lidAddLeCancelR : Nat := 18
private def entryAddLeCancelR : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0)))
                     (.sub tyN1 tyN1 (.var 1) (.var 2))
  let pBase : KProof :=
    let pL := mkSubRwL (.add b ktmZeroN1) (.lemma lidAddZeroR [a]) (.hyp 0)
    let pLR := mkSubRwR a (.lemma lidAddZeroR [b]) pL
    .impI (.sub tyN1 tyN1 (.add a ktmZeroN1) (.add b ktmZeroN1)) pLR
  let pSucc : KProof :=
    let k := KTm.var 0
    let aS := KTm.var 1
    let bS := KTm.var 2
    let pL := mkSubRwL (.add bS (ktmSucc k)) (.lemma lidAddSuccR [aS, k]) (.hyp 0)
    let pLR := mkSubRwR (ktmSucc (.add aS k)) (.lemma lidAddSuccR [bS, k]) pL
    let pCanc := KProof.impE (.lemma lidSuccLeCancel [.add aS k, .add bS k]) pLR
    .impI (.sub tyN1 tyN1 (.add aS (ktmSucc k)) (.add bS (ktmSucc k))) (.impE (.hyp 1) pCanc)
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.add a c) (.add b c)) (.sub tyN1 tyN1 a b)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind c phi pBase pSucc).getD .topI }

-- 19: succ(0) <= u -> x <= x * u
private def lidLeMulOfOneLe : Nat := 19
private def entryLeMulOfOneLe : KThmEntry :=
  let x := KTm.var 0
  let u := KTm.var 1
  let oneTm := ktmSucc ktmZeroN1
  let phi := KFm.imp (.sub tyN1 tyN1 oneTm (.var 0))
                     (.sub tyN1 tyN1 (.var 1) (.mul (.var 1) (.var 0)))
  let pBase : KProof :=
    let goalBase := KFm.sub tyN1 tyN1 x (.mul x ktmZeroN1)
    let s4Ax := KProof.ax (.s4 fN1 oneTm (.inl .one tyN1 .unit))
    let hOr1 := KProof.impE (.andE1 s4Ax) (.hyp 0)
    let brEq : KProof :=
      let pOutEq := mkCong (.sum .one tyN1) (.out (.var 0)) oneTm (.hyp 0)
      let pOutZeroSym := mkEqSym (.sum .one tyN1) (.out ktmZeroN1)
        (.ax (.d4Beta fN1 (.inl .one tyN1 .unit)))
      let pOutOne := KProof.ax (.d4Beta fN1 (.inr .one tyN1 ktmZeroN1))
      let pInlEqInr := mkEqChain (.sum .one tyN1) (.inl .one tyN1 .unit)
        [pOutZeroSym, mkEqSym (.sum .one tyN1) (.out oneTm) pOutEq, pOutOne]
      KProof.botE goalBase (.impE (.ax (.d3Disj .unit ktmZeroN1)) pInlEqInr)
    let brInl : KProof :=
      let hOr2 := KProof.impE (.andE1 (.ax (.s3L tyN1 oneTm .unit))) (.hyp 0)
      let brBot1 := KProof.botE goalBase (.hyp 0)
      let brOne := KProof.botE goalBase (.impE (.andE1 (.ax (.s1 oneTm))) (.hyp 0))
      KProof.orE hOr2 brBot1 brOne
    .impI (.sub tyN1 tyN1 oneTm ktmZeroN1) (.orE hOr1 brEq brInl)
  let pSucc : KProof :=
    let k := KTm.var 0
    let xS := KTm.var 1
    let pLeAdd := KProof.lemma lidLeAddR [xS, .mul xS k]
    let pMulSuccSym := mkEqSym tyN1 (.mul xS (ktmSucc k)) (.lemma lidMulSuccR [xS, k])
    .impI (.sub tyN1 tyN1 oneTm (ktmSucc k)) (mkSubRwR xS pMulSuccSym pLeAdd)
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 oneTm u) (.sub tyN1 tyN1 x (.mul x u))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind u phi pBase pSucc).getD .topI }

-- 20: a <= b -> c * a <= c * b
private def lidMulLeMonoR : Nat := 20
private def entryMulLeMonoR : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 1) (.var 2))
                     (.sub tyN1 tyN1 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
  let pBase : KProof :=
    let pL := mkSubRwL ktmZeroN1
      (mkEqSym tyN1 (.mul ktmZeroN1 a) (.ax (.n1MulZero a))) (mkN1Refl ktmZeroN1)
    let pLR := mkSubRwR (.mul ktmZeroN1 a)
      (mkEqSym tyN1 (.mul ktmZeroN1 b) (.ax (.n1MulZero b))) pL
    .impI (.sub tyN1 tyN1 a b) pLR
  let pSucc : KProof :=
    let k := KTm.var 0
    let aS := KTm.var 1
    let bS := KTm.var 2
    let pIH := KProof.impE (.hyp 1) (.hyp 0)
    let pSum := KProof.impE (.impE (.lemma lidAddLeMono [aS, bS, .mul k aS, .mul k bS]) (.hyp 0)) pIH
    let pL := mkSubRwL (.add bS (.mul k bS))
      (mkEqSym tyN1 (.mul (ktmSucc k) aS) (.ax (.n1MulSucc k aS))) pSum
    let pLR := mkSubRwR (.mul (ktmSucc k) aS)
      (mkEqSym tyN1 (.mul (ktmSucc k) bS) (.ax (.n1MulSucc k bS))) pL
    .impI (.sub tyN1 tyN1 aS bS) pLR
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 a b) (.sub tyN1 tyN1 (.mul c a) (.mul c b))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind c phi pBase pSucc).getD .topI }

-- ============================================================================
-- Group B: Exported P5 Specification Entries (Indices 21 .. 27)
-- ============================================================================

-- 21: amp_unsat_at_zero
private def lidAmpUnsatAtZero : Nat := 21
private def entryAmpUnsatAtZero : KThmEntry :=
  let cap := KTm.var 0
  let u0 := KTm.var 1
  let step := KTm.case (.var 0) (ktmShift (ktmShift u0)) (.add (.var 0) (.var 0))
  let vZero := KTm.inl .one tyN1 .unit
  let iterBr := KTm.iter fN1 tyN1 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift cap)
  let cand := iterStepCand fN1 tyN1 vZero step cap
  let mapped := KTm.map fN1 [tyN1] vZero [iterBr]
  let s0 := KTm.map .one [tyN1] .unit [iterBr]
  let pD5 := KProof.ax (.d5SumL .one (.var 0) [tyN1] [iterBr] .unit)
  let pCaseCong := mkCong tyN1 step mapped pD5
  let pBetaL := KProof.ax (.d3BetaL tyN1 s0 (ktmShift u0) (.add (.var 0) (.var 0)))
  let pCandEqU0 := mkEqTrans tyN1 cand pCaseCong pBetaL
  let pNormU0LeCap := KProof.impE (.ax (.s5NormMono u0 cap)) (.hyp 0)
  let pNormU0EqCand := mkCong tyN1 (.norm (.var 0)) u0 (mkEqSym tyN1 cand pCandEqU0)
  let pNormCandLeCap := mkSubRwL (.norm cap) pNormU0EqCand pNormU0LeCap
  let pI1 := KProof.impE (.ax (.i1 fN1 tyN1 vZero step cap)) pNormCandLeCap
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 u0 cap) (.eq tyN1 (amp_unsat_at cap u0 ktmZeroN1) u0)
  , budget := some Footprint.muIPV
  , proof := .impI (.sub tyN1 tyN1 u0 cap)
               (mkEqTrans tyN1 (amp_unsat_at cap u0 ktmZeroN1) pI1 pCandEqU0) }

-- 22: amp_unsat_at_succ
private def lidAmpUnsatAtSucc : Nat := 22
private def entryAmpUnsatAtSucc : KThmEntry :=
  let cap := KTm.var 0
  let u0 := KTm.var 1
  let k := KTm.var 2
  let prev := amp_unsat_at cap u0 k
  let step := KTm.case (.var 0) (ktmShift (ktmShift u0)) (.add (.var 0) (.var 0))
  let vSucc := KTm.inr .one tyN1 k
  let iterBr := KTm.iter fN1 tyN1 (.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift cap)
  let cand := iterStepCand fN1 tyN1 vSucc step cap
  let mapped := KTm.map fN1 [tyN1] vSucc [iterBr]
  let mapVar := KTm.map (.var 0) [tyN1] k [iterBr]
  let pD5R := KProof.ax (.d5SumR .one (.var 0) [tyN1] [iterBr] k)
  let pD5V := KProof.ax (.d5Var [tyN1] [iterBr] 0 k)
  let pInrCong := mkCong (.sum .one tyN1) (.inr .one tyN1 (.var 0)) mapVar pD5V
  let pMappedEq := mkEqTrans (.sum .one tyN1) mapped pD5R pInrCong
  let pCaseCong := mkCong tyN1 step mapped pMappedEq
  let pBetaR := KProof.ax (.d3BetaR .one prev (ktmShift u0) (.add (.var 0) (.var 0)))
  let pCandEqAdd := mkEqTrans tyN1 cand pCaseCong pBetaR
  let pNormAddLeCap := KProof.impE (.ax (.s5NormMono (.add prev prev) cap)) (.hyp 0)
  let pNormAddEqCand := mkCong tyN1 (.norm (.var 0)) (.add prev prev) (mkEqSym tyN1 cand pCandEqAdd)
  let pNormCandLeCap := mkSubRwL (.norm cap) pNormAddEqCand pNormAddLeCap
  let pI1 := KProof.impE (.ax (.i1 fN1 tyN1 vSucc step cap)) pNormCandLeCap
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.add prev prev) cap)
                 (.eq tyN1 (amp_unsat_at cap u0 (ktmSucc k)) (.add prev prev))
  , budget := some Footprint.muIPV
  , proof := .impI (.sub tyN1 tyN1 (.add prev prev) cap)
               (mkEqTrans tyN1 (amp_unsat_at cap u0 (ktmSucc k)) pI1 pCandEqAdd) }

-- 23: cl_amp_completeness
private def lidClAmpCompleteness : Nat := 23
private def entryClAmpCompleteness : KThmEntry :=
  let cap := KTm.var 0
  let k := KTm.var 1
  let phi := KFm.eq tyN1 (amp_unsat_at (.var 1) ktmZeroN1 (.var 0)) ktmZeroN1
  let pBase := KProof.impE (.lemma lidAmpUnsatAtZero [cap, ktmZeroN1]) (.lemma lidLeZero [cap])
  let pSucc : KProof :=
    let m := KTm.var 0
    let capS := KTm.var 1
    let prev := amp_unsat_at capS ktmZeroN1 m
    let pAddZero := mkEqTrans tyN1 (.add prev prev)
      (mkCong tyN1 (.add (.var 0) (.var 0)) prev (.hyp 0))
      (.ax (.n1AddZero ktmZeroN1))
    let pAddLeCap := mkSubRwL capS (mkEqSym tyN1 (.add prev prev) pAddZero) (.lemma lidLeZero [capS])
    let pStep := KProof.impE (.lemma lidAmpUnsatAtSucc [capS, ktmZeroN1, m]) pAddLeCap
    mkEqTrans tyN1 (amp_unsat_at capS ktmZeroN1 (ktmSucc m)) pStep pAddZero
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (amp_unsat_at cap ktmZeroN1 k) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind k phi pBase pSucc).getD .topI }

-- 24: cl_amp_linear_factor
private def lidClAmpLinearFactor : Nat := 24
private def entryClAmpLinearFactor : KThmEntry :=
  let cap := KTm.var 0
  let u0 := KTm.var 1
  let k := KTm.var 2
  let oneTm := ktmSucc ktmZeroN1
  let h1Fm := KFm.sub tyN1 tyN1 oneTm u0
  let h2Fm := KFm.sub tyN1 tyN1 u0 cap
  let h3Fm := kfmBForallSub tyN1 tyN1 k
    (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 3))
          (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 2) (.var 0))
                                (amp_unsat_at (.var 1) (.var 2) (.var 0)))
                          (.var 1)))
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 0) (.var 3))
    (.eq tyN1 (.mul (amp_unsat_at (.var 1) oneTm (.var 0)) (.var 2))
              (amp_unsat_at (.var 1) (.var 2) (.var 0)))
  let pBase : KProof :=
    let pOneLeCap := mkLeTrans oneTm u0 cap (.hyp 3) (.hyp 2)
    let pA1_0 := KProof.impE (.lemma lidAmpUnsatAtZero [cap, oneTm]) pOneLeCap
    let pAu0_0 := KProof.impE (.lemma lidAmpUnsatAtZero [cap, u0]) (.hyp 2)
    let pOneMulU0 := mkEqChain tyN1 (.mul oneTm u0)
      [ .ax (.n1MulSucc ktmZeroN1 u0)
      , mkAddCongR u0 (.mul ktmZeroN1 u0) (.ax (.n1MulZero u0))
      , .lemma lidAddZeroR [u0] ]
    let pEq0 := mkEqChain tyN1 (.mul (amp_unsat_at cap oneTm ktmZeroN1) u0)
      [ mkMulCongL (amp_unsat_at cap oneTm ktmZeroN1) u0 pA1_0
      , pOneMulU0
      , mkEqSym tyN1 (amp_unsat_at cap u0 ktmZeroN1) pAu0_0 ]
    .impI (.sub tyN1 tyN1 ktmZeroN1 k) pEq0
  let pSucc : KProof :=
    let j := KTm.var 0
    let capS := KTm.var 1
    let u0S := KTm.var 2
    let kS := KTm.var 3
    let a1j := amp_unsat_at capS oneTm j
    let auj := amp_unsat_at capS u0S j
    let pJLeK := mkLeTrans j (ktmSucc j) kS (.lemma lidLeSucc [j]) (.hyp 0)
    let pIH := KProof.impE (.hyp 1) pJLeK
    let pBndU := KProof.impE (.impE (.forallE (.hyp 2) j) pJLeK) (.hyp 0)
    let pStepU := KProof.impE (.lemma lidAmpUnsatAtSucc [capS, u0S, j]) pBndU
    let pA1LeMul := KProof.impE (.lemma lidLeMulOfOneLe [a1j, u0S]) (.hyp 4)
    let pA1LeAu := mkSubRwR a1j pIH pA1LeMul
    let pAdd1LeAddU := KProof.impE (.impE (.lemma lidAddLeMono [a1j, auj, a1j, auj]) pA1LeAu) pA1LeAu
    let pBnd1 := mkLeTrans (.add a1j a1j) (.add auj auj) capS pAdd1LeAddU pBndU
    let pStep1 := KProof.impE (.lemma lidAmpUnsatAtSucc [capS, oneTm, j]) pBnd1
    let pEqSucc := mkEqChain tyN1 (.mul (amp_unsat_at capS oneTm (ktmSucc j)) u0S)
      [ mkMulCongL (amp_unsat_at capS oneTm (ktmSucc j)) u0S pStep1
      , .lemma lidMulAddDistrR [a1j, a1j, u0S]
      , mkCong tyN1 (.add (.var 0) (.var 0)) (.mul a1j u0S) pIH
      , mkEqSym tyN1 (amp_unsat_at capS u0S (ktmSucc j)) pStepU ]
    .impI (.sub tyN1 tyN1 (ktmSucc j) kS) pEqSucc
  let pInd := (mkN1Ind k phi pBase pSucc).getD .topI
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp h1Fm (.imp h2Fm (.imp h3Fm
              (.eq tyN1 (.mul (amp_unsat_at cap oneTm k) u0) (amp_unsat_at cap u0 k))))
  , budget := some Footprint.muIPV
  , proof := .impI h1Fm (.impI h2Fm (.impI h3Fm (.impE pInd (mkN1Refl k)))) }

-- 25: pcp_log_rounds_reach_cap
private def lidPcpLogRoundsReachCap : Nat := 25
private def entryPcpLogRoundsReachCap : KThmEntry :=
  let cap := KTm.var 0
  let m := KTm.var 1
  let u0 := KTm.var 2
  let k := KTm.var 3
  let oneTm := ktmSucc ktmZeroN1
  let three := ktmNat 3
  let a1k := amp_unsat_at cap oneTm k
  let auk := amp_unsat_at cap u0 k
  let h1Fm := KFm.sub tyN1 tyN1 oneTm u0
  let h2Fm := KFm.sub tyN1 tyN1 u0 cap
  let h3Fm := kfmBForallSub tyN1 tyN1 k
    (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 4))
          (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 3) (.var 0))
                                (amp_unsat_at (.var 1) (.var 3) (.var 0)))
                          (.var 1)))
  let h4Fm := KFm.sub tyN1 tyN1 m (.mul three a1k)
  let pLin := KProof.impE (.impE (.impE (.lemma lidClAmpLinearFactor [cap, u0, k]) (.hyp 3)) (.hyp 2)) (.hyp 1)
  let pA1LeMul := KProof.impE (.lemma lidLeMulOfOneLe [a1k, u0]) (.hyp 3)
  let pA1LeAu := mkSubRwR a1k pLin pA1LeMul
  let p3A1Le3Au := KProof.impE (.lemma lidMulLeMonoR [a1k, auk, three]) pA1LeAu
  let pDone := mkLeTrans m (.mul three a1k) (.mul three auk) (.hyp 0) p3A1Le3Au
  { ctx := [tyN1, tyN1, tyN1, tyN1]
  , goal := .imp h1Fm (.imp h2Fm (.imp h3Fm (.imp h4Fm (.sub tyN1 tyN1 m (.mul three auk)))))
  , budget := some Footprint.muIPV
  , proof := .impI h1Fm (.impI h2Fm (.impI h3Fm (.impI h4Fm pDone))) }

-- 26: pcp_rep2_soundness_half
private def lidPcpRep2SoundnessHalf : Nat := 26
private def entryPcpRep2SoundnessHalf : KThmEntry :=
  let s := KTm.var 0
  let u := KTm.var 1
  let m := KTm.var 2
  let three := ktmNat 3
  let h1Fm := KFm.eq tyN1 (.add s u) m
  let h2Fm := KFm.sub tyN1 tyN1 m (.mul three u)
  let p1u := mkEqChain tyN1 (.mul (ktmNat 1) u)
    [ .ax (.n1MulSucc ktmZeroN1 u)
    , mkAddCongR u (.mul ktmZeroN1 u) (.ax (.n1MulZero u))
    , .lemma lidAddZeroR [u] ]
  let p2u := mkEqChain tyN1 (.mul (ktmNat 2) u)
    [ .ax (.n1MulSucc (ktmNat 1) u)
    , mkAddCongR u (.mul (ktmNat 1) u) p1u ]
  let p3u := mkEqChain tyN1 (.mul three u)
    [ .ax (.n1MulSucc (ktmNat 2) u)
    , mkAddCongR u (.mul (ktmNat 2) u) p2u
    , .lemma lidAddComm [u, .add u u] ]
  let pSuLe3u := mkSubRwL (.mul three u) (mkEqSym tyN1 (.add s u) (.hyp 1)) (.hyp 0)
  let pSuLeUuu := mkSubRwR (.add s u) p3u pSuLe3u
  let pSLe2u := KProof.impE (.lemma lidAddLeCancelR [s, .add u u, u]) pSuLeUuu
  let pSsLeS2u := KProof.impE (.lemma lidMulLeMonoR [s, .add u u, s]) pSLe2u
  let p2SsLe := KProof.impE
    (.impE (.lemma lidAddLeMono [.mul s s, .mul s s, .mul s s, .mul s (.add u u)])
           (mkN1Refl (.mul s s)))
    pSsLeS2u
  let pLePlusUu := KProof.lemma lidLeAddR [.add (.mul s s) (.mul s (.add u u)), .mul u u]
  let p2SsLeQuad := mkLeTrans
    (.add (.mul s s) (.mul s s))
    (.add (.mul s s) (.mul s (.add u u)))
    (.add (.add (.mul s s) (.mul s (.add u u))) (.mul u u))
    p2SsLe pLePlusUu
  let e1 := mkAddCongL (.add (.mul s s) (.mul s (.add u u))) (.mul u u)
    (mkAddCongR (.mul s s) (.mul s (.add u u)) (.lemma lidMulAddDistrL [s, u, u]))
  let e2 := mkAddCongL (.add (.mul s s) (.add (.mul s u) (.mul s u))) (.mul u u)
    (mkEqSym tyN1 (.add (.add (.mul s s) (.mul s u)) (.mul s u))
      (.lemma lidAddAssoc [.mul s s, .mul s u, .mul s u]))
  let e3 := KProof.lemma lidAddAssoc [.add (.mul s s) (.mul s u), .mul s u, .mul u u]
  let e4 := mkAddCong
    (.add (.mul s s) (.mul s u))
    (.mul s (.add s u))
    (.add (.mul s u) (.mul u u))
    (mkEqSym tyN1 (.mul s (.add s u)) (.lemma lidMulAddDistrL [s, s, u]))
    (mkAddCongL (.mul s u) (.mul u u) (.lemma lidMulComm [s, u]))
  let e5 := mkAddCongR (.mul s (.add s u)) (.add (.mul u s) (.mul u u))
    (mkEqSym tyN1 (.mul u (.add s u)) (.lemma lidMulAddDistrL [u, s, u]))
  let e6 := mkEqSym tyN1 (.mul (.add s u) (.add s u)) (.lemma lidMulAddDistrR [s, u, .add s u])
  let e7 := mkCong tyN1 (.mul (.var 0) (.var 0)) (.add s u) (.hyp 1)
  let pQuadEqMm := mkEqChain tyN1 (.add (.add (.mul s s) (.mul s (.add u u))) (.mul u u))
    [e1, e2, e3, e4, e5, e6, e7]
  let pDone := mkSubRwR (.add (.mul s s) (.mul s s)) pQuadEqMm p2SsLeQuad
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp h1Fm (.imp h2Fm (.sub tyN1 tyN1 (.add (.mul s s) (.mul s s)) (.mul m m)))
  , budget := some Footprint.muIPV
  , proof := .impI h1Fm (.impI h2Fm pDone) }

-- 27: pcp_gap_target_kpt
private def lidPcpGapTargetKpt : Nat := 27
private def entryPcpGapTargetKpt : KThmEntry :=
  let bodyY := KFm.forall_ tyN1
    (.imp (.eq tyN1 (amp_unsat_at (.var 2) (.var 0) (.var 3)) (.var 4))
          (.eq tyN1 (amp_unsat_at (.var 2) (.var 1) (.var 3)) (.var 4)))
  let goal := KFm.exists_ tyN1 bodyY
  let exBody := KFm.eq tyN1 (amp_unsat_at (.var 1) (.var 0) (.var 2)) (.var 3)
  let exFm := KFm.exists_ tyN1 exBody
  let innerYes := KProof.forallI tyN1
    (.impI (.eq tyN1 (amp_unsat_at (.var 2) (.var 0) (.var 3)) (.var 4)) (.hyp 1))
  let bodyYes := KProof.existsI tyN1 (kfmLift1 bodyY) (.var 0) innerYes
  let caseYes := KProof.existsE goal (.hyp 0) bodyYes
  let anteNo := KFm.eq tyN1 (amp_unsat_at (.var 1) (.var 0) (.var 2)) (.var 3)
  let consNo := KFm.eq tyN1 (amp_unsat_at (.var 1) ktmZeroN1 (.var 2)) (.var 3)
  let pExFromZ := KProof.existsI tyN1 (kfmLift1 exBody) (.var 0) (.hyp 0)
  let innerNo := KProof.forallI tyN1
    (.impI anteNo (.botE consNo (.impE (.hyp 1) pExFromZ)))
  let caseNo := KProof.existsI tyN1 bodyY ktmZeroN1 innerNo
  { ctx := [tyN1, tyN1, tyN1]
  , goal := goal
  , budget := some Footprint.muPV
  , proof := .orE (.lem exFm) caseYes caseNo }

-- ============================================================================
-- Module Soundness & Exported Theorems
-- ============================================================================

private def p5Module : List KThmEntry :=
  [ entryAddZeroR
  , entryAddSuccR
  , entryAddComm
  , entryAddAssoc
  , entryMulZeroR
  , entryMulSuccR
  , entryMulComm
  , entryMulAddDistrR
  , entryMulAddDistrL
  , entryMulAssoc
  , entryLeSucc
  , entryLeZero
  , entrySuccLeMonoSwapped
  , entrySuccLeMono
  , entrySuccLeCancel
  , entryLeAddR
  , entryAddLeMonoR
  , entryAddLeMono
  , entryAddLeCancelR
  , entryLeMulOfOneLe
  , entryMulLeMonoR
  , entryAmpUnsatAtZero
  , entryAmpUnsatAtSucc
  , entryClAmpCompleteness
  , entryClAmpLinearFactor
  , entryPcpLogRoundsReachCap
  , entryPcpRep2SoundnessHalf
  , entryPcpGapTargetKpt
  ]

private theorem moduleValid_get :
    ∀ (es : List KThmEntry) (idx : Nat) (e : KThmEntry) (b : Footprint),
      ModuleValid es →
      es[idx]? = some e →
      e.budget = some b →
      NDPrv b e.ctx [] e.goal
  | [], _, _, _, _, hget, _ => by simp at hget
  | _ :: _, 0, e, b, hm, hget, hb => by
      simp at hget
      subst hget
      have h0 := hm.1
      rw [hb] at h0
      exact h0.2.2
  | _ :: es, n + 1, e, b, hm, hget, hb =>
      moduleValid_get es n e b hm.2 hget hb

private theorem p5Module_valid : ModuleValid p5Module :=
  checkModule_sound p5Module rfl

theorem amp_unsat_at_zero :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp (.sub tyN1 tyN1 (.var 1) (.var 0))
            (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) ktmZeroN1) (.var 1))) :=
  moduleValid_get p5Module lidAmpUnsatAtZero entryAmpUnsatAtZero Footprint.muIPV p5Module_valid rfl rfl

theorem amp_unsat_at_succ :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 0) (.var 1) (.var 2))
                                  (amp_unsat_at (.var 0) (.var 1) (.var 2)))
                            (.var 0))
            (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) (ktmSucc (.var 2)))
                      (.add (amp_unsat_at (.var 0) (.var 1) (.var 2))
                            (amp_unsat_at (.var 0) (.var 1) (.var 2))))) :=
  moduleValid_get p5Module lidAmpUnsatAtSucc entryAmpUnsatAtSucc Footprint.muIPV p5Module_valid rfl rfl

theorem cl_amp_completeness :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1 (amp_unsat_at (.var 0) ktmZeroN1 (.var 1)) ktmZeroN1) :=
  moduleValid_get p5Module lidClAmpCompleteness entryClAmpCompleteness Footprint.muIPV p5Module_valid rfl rfl

theorem cl_amp_linear_factor :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 1))
        (.imp (.sub tyN1 tyN1 (.var 1) (.var 0))
          (.imp (kfmBForallSub tyN1 tyN1 (.var 2)
                  (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 3))
                        (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 2) (.var 0))
                                              (amp_unsat_at (.var 1) (.var 2) (.var 0)))
                                        (.var 1))))
                (.eq tyN1 (.mul (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 2)) (.var 1))
                          (amp_unsat_at (.var 0) (.var 1) (.var 2)))))) :=
  moduleValid_get p5Module lidClAmpLinearFactor entryClAmpLinearFactor Footprint.muIPV p5Module_valid rfl rfl

theorem pcp_log_rounds_reach_cap :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1, tyN1] []
      (.imp (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 2))
        (.imp (.sub tyN1 tyN1 (.var 2) (.var 0))
          (.imp (kfmBForallSub tyN1 tyN1 (.var 3)
                  (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 4))
                        (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 3) (.var 0))
                                              (amp_unsat_at (.var 1) (.var 3) (.var 0)))
                                        (.var 1))))
                (.imp (.sub tyN1 tyN1 (.var 1) (.mul (ktmNat 3) (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 3))))
                      (.sub tyN1 tyN1 (.var 1) (.mul (ktmNat 3) (amp_unsat_at (.var 0) (.var 2) (.var 3)))))))) :=
  moduleValid_get p5Module lidPcpLogRoundsReachCap entryPcpLogRoundsReachCap Footprint.muIPV p5Module_valid rfl rfl

theorem pcp_rep2_soundness_half :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp (.eq tyN1 (.add (.var 0) (.var 1)) (.var 2))
        (.imp (.sub tyN1 tyN1 (.var 2) (.mul (ktmNat 3) (.var 1)))
              (.sub tyN1 tyN1 (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
                              (.mul (.var 2) (.var 2))))) :=
  moduleValid_get p5Module lidPcpRep2SoundnessHalf entryPcpRep2SoundnessHalf Footprint.muIPV p5Module_valid rfl rfl

theorem pcp_gap_target_kpt :
    NDPrv Footprint.muPV [tyN1, tyN1, tyN1] []
      (.exists_ tyN1
        (.forall_ tyN1
          (.imp (.eq tyN1 (amp_unsat_at (.var 2) (.var 0) (.var 3)) (.var 4))
                (.eq tyN1 (amp_unsat_at (.var 2) (.var 1) (.var 3)) (.var 4))))) :=
  moduleValid_get p5Module lidPcpGapTargetKpt entryPcpGapTargetKpt Footprint.muPV p5Module_valid rfl rfl
