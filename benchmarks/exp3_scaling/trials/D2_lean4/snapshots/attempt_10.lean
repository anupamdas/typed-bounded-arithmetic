import MuPVLean
open MuPVLean

-- ============================================================================
-- Object-level macros: neg_bits and dup_bits
-- ============================================================================

def flipBit (b : KTm) : KTm :=
  KTm.case b ktmTT ktmFF

def fL : Ty := fList tyTwo
def unfL : Ty := unfoldMu fL
def prodHW : Ty := tyTwo.prod tyW2
def prodWW : Ty := tyW2.prod tyW2
def nil2 : KTm := ktmNil tyTwo
def cons2 (h t : KTm) : KTm := ktmCons tyTwo h t

def neg_step : KTm :=
  KTm.case (KTm.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (flipBit (KTm.fst (KTm.var 0))) (KTm.snd (KTm.var 0)))

def neg_bits_iter (w b : KTm) : KTm :=
  KTm.iter fL tyW2 w neg_step b

def neg_bits (w : KTm) : KTm :=
  neg_bits_iter w w

def dup_step : KTm :=
  KTm.case (KTm.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (KTm.fst (KTm.var 0))
      (ktmCons tyTwo (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0))))

def dup_bits_iter (w b : KTm) : KTm :=
  KTm.iter fL tyW2 w dup_step b

def dup_bits (w : KTm) : KTm :=
  dup_bits_iter w (KTm.pair w w)

-- ============================================================================
-- KProof helpers
-- ============================================================================

def iterSucc : Nat → KTm → KTm
  | 0, x => x
  | n + 1, x => ktmSucc (iterSucc n x)

def unwrapPrf : Option KProof → KProof
  | some p => p
  | none => KProof.topI

def mkSubRefl (sig : Ty) (t : KTm) : KProof :=
  unwrapPrf (mkSubReflOfTy sig t)

def mkPairCong (sig1 sig2 : Ty) (a1 a2 b1 _b2 : KTm) (pa pb : KProof) : KProof :=
  let ty := sig1.prod sig2
  let p1 := mkCong ty (KTm.pair (KTm.var 0) (ktmShift b1)) a1 pa
  let p2 := mkCong ty (KTm.pair (ktmShift a2) (KTm.var 0)) b1 pb
  mkEqTrans ty (KTm.pair a1 b1) p1 p2

def mkConsCong (h1 h2 t1 _t2 : KTm) (ph pt : KProof) : KProof :=
  let p1 := mkCong tyW2 (cons2 (KTm.var 0) (ktmShift t1)) h1 ph
  let p2 := mkCong tyW2 (cons2 (ktmShift h2) (KTm.var 0)) t1 pt
  mkEqTrans tyW2 (cons2 h1 t1) p1 p2

def mkAddCong (a1 a2 b1 _b2 : KTm) (pa pb : KProof) : KProof :=
  let p1 := mkCong tyN1 ((KTm.var 0).add (ktmShift b1)) a1 pa
  let p2 := mkCong tyN1 ((ktmShift a2).add (KTm.var 0)) b1 pb
  mkEqTrans tyN1 (a1.add b1) p1 p2

def mkSuccCong (a _b : KTm) (p : KProof) : KProof :=
  mkCong tyN1 (ktmSucc (KTm.var 0)) a p

def mkSuccCongN : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, p => p
  | n + 1, a, b, p =>
      mkSuccCong (iterSucc n a) (iterSucc n b) (mkSuccCongN n a b p)

def mkNormCong (_sig : Ty) (a _b : KTm) (p : KProof) : KProof :=
  mkCong tyN1 ((KTm.var 0).norm) a p

def mkSubEqL (sig tau : Ty) (_a1 _a2 b : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (KTm.var 0) (ktmShift b)) pEq pSub

def mkSubEqR (sig tau : Ty) (a _b1 _b2 : KTm) (pEq pSub : KProof) : KProof :=
  KProof.eqE (KFm.sub sig tau (ktmShift a) (KTm.var 0)) pEq pSub

def mkSubTrans (a b c : KTm) (pab pbc : KProof) : KProof :=
  (KProof.ax (KAxiom.s5Trans a b c)).impE (KProof.andI pab pbc)

def mkMapTwoId (h iterBranch : KTm) : KProof :=
  let iterBranchL := ktmRen (upRen Nat.succ) iterBranch
  let motive := KFm.eq tyTwo (KTm.map tyTwo [tyW2] (KTm.var 0) [iterBranchL]) (KTm.var 0)
  let pFF1 := KProof.ax (KAxiom.d5SumL Ty.one Ty.one [tyW2] [iterBranch] KTm.unit)
  let pFF2 := mkCong tyTwo (KTm.inl Ty.one Ty.one (KTm.var 0))
    (KTm.map Ty.one [tyW2] KTm.unit [iterBranch])
    (KProof.ax (KAxiom.d5One [tyW2] [iterBranch]))
  let pFF := mkEqTrans tyTwo (KTm.map tyTwo [tyW2] ktmFF [iterBranch]) pFF1 pFF2
  let pTT1 := KProof.ax (KAxiom.d5SumR Ty.one Ty.one [tyW2] [iterBranch] KTm.unit)
  let pTT2 := mkCong tyTwo (KTm.inr Ty.one Ty.one (KTm.var 0))
    (KTm.map Ty.one [tyW2] KTm.unit [iterBranch])
    (KProof.ax (KAxiom.d5One [tyW2] [iterBranch]))
  let pTT := mkEqTrans tyTwo (KTm.map tyTwo [tyW2] ktmTT [iterBranch]) pTT1 pTT2
  mkTwoCases h motive pFF pTT

def mkIterUnfoldNil (step b : KTm) (pBody : KProof) : KProof :=
  let v := KTm.inl Ty.one prodHW KTm.unit
  let iterBranch := KTm.iter fL tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let mapped := KTm.map fL [tyW2] v [iterBranch]
  let pSum := KProof.ax (KAxiom.d5SumL Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [iterBranch] KTm.unit)
  let pOne := mkCong unfL (KTm.inl Ty.one prodHW (KTm.var 0))
    (KTm.map Ty.one [tyW2] KTm.unit [iterBranch])
    (KProof.ax (KAxiom.d5One [tyW2] [iterBranch]))
  let pMap := mkEqTrans unfL mapped pSum pOne
  let pCand := mkCong tyW2 step mapped pMap
  mkEqTrans tyW2 (iterStepCand fL tyW2 v step b) pCand pBody

def mkNegCandNilEq (b : KTm) : KProof :=
  let pBeta := KProof.ax (KAxiom.d3BetaL prodHW KTm.unit nil2
    (cons2 (flipBit (KTm.fst (KTm.var 0))) (KTm.snd (KTm.var 0))))
  mkIterUnfoldNil neg_step b pBeta

def mkDupCandNilEq (b : KTm) : KProof :=
  let pBeta := KProof.ax (KAxiom.d3BetaL prodHW KTm.unit nil2
    (cons2 (KTm.fst (KTm.var 0)) (cons2 (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0)))))
  mkIterUnfoldNil dup_step b pBeta

def mkMapConsEq (h t step b : KTm) : KProof :=
  let pHT := KTm.pair h t
  let v := KTm.inr Ty.one prodHW pHT
  let iterBranch := KTm.iter fL tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) step) (ktmShift b)
  let mapped := KTm.map fL [tyW2] v [iterBranch]
  let pSum := KProof.ax (KAxiom.d5SumR Ty.one (tyTwo.prod (Ty.var 0)) [tyW2] [iterBranch] pHT)
  let pProd := KProof.ax (KAxiom.d5Prod tyTwo (Ty.var 0) [tyW2] [iterBranch] h t)
  let pTwo := mkMapTwoId h iterBranch
  let pRec := KProof.ax (KAxiom.d5Var [tyW2] [iterBranch] 0 t)
  let pPair := mkPairCong tyTwo tyW2
    (KTm.map tyTwo [tyW2] h [iterBranch]) h
    (KTm.map (Ty.var 0) [tyW2] t [iterBranch]) (KTm.iter fL tyW2 t step b)
    pTwo pRec
  let p12 := mkEqTrans prodHW
    (KTm.map (tyTwo.prod (Ty.var 0)) [tyW2] pHT [iterBranch]) pProd pPair
  let pInr := mkCong unfL (KTm.inr Ty.one prodHW (KTm.var 0))
    (KTm.map (tyTwo.prod (Ty.var 0)) [tyW2] pHT [iterBranch]) p12
  mkEqTrans unfL mapped pSum pInr

def mkNegCandConsEq (h t b : KTm) : KProof :=
  let pHT := KTm.pair h t
  let v := KTm.inr Ty.one prodHW pHT
  let iterBranch := KTm.iter fL tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) neg_step) (ktmShift b)
  let mapped := KTm.map fL [tyW2] v [iterBranch]
  let recTm := KTm.iter fL tyW2 t neg_step b
  let pMap := mkMapConsEq h t neg_step b
  let pCand := mkCong tyW2 neg_step mapped pMap
  let pRed := KTm.pair h recTm
  let pBeta := KProof.ax (KAxiom.d3BetaR Ty.one pRed nil2
    (cons2 (flipBit (KTm.fst (KTm.var 0))) (KTm.snd (KTm.var 0))))
  let pFst := mkCong tyTwo (flipBit (KTm.var 0)) (KTm.fst pRed)
    (KProof.ax (KAxiom.d2Fst h recTm))
  let pSnd := KProof.ax (KAxiom.d2Snd h recTm)
  let pCons := mkConsCong (flipBit (KTm.fst pRed)) (flipBit h) (KTm.snd pRed) recTm pFst pSnd
  let p12 := mkEqTrans tyW2 (iterStepCand fL tyW2 v neg_step b) pCand pBeta
  mkEqTrans tyW2 (iterStepCand fL tyW2 v neg_step b) p12 pCons

def mkDupCandConsEq (h t b : KTm) : KProof :=
  let pHT := KTm.pair h t
  let v := KTm.inr Ty.one prodHW pHT
  let iterBranch := KTm.iter fL tyW2 (KTm.var 0) (ktmRen (upRen Nat.succ) dup_step) (ktmShift b)
  let mapped := KTm.map fL [tyW2] v [iterBranch]
  let recTm := KTm.iter fL tyW2 t dup_step b
  let pMap := mkMapConsEq h t dup_step b
  let pCand := mkCong tyW2 dup_step mapped pMap
  let pRed := KTm.pair h recTm
  let pBeta := KProof.ax (KAxiom.d3BetaR Ty.one pRed nil2
    (cons2 (KTm.fst (KTm.var 0)) (cons2 (KTm.fst (KTm.var 0)) (KTm.snd (KTm.var 0)))))
  let pFst := KProof.ax (KAxiom.d2Fst h recTm)
  let pSnd := KProof.ax (KAxiom.d2Snd h recTm)
  let pInner := mkConsCong (KTm.fst pRed) h (KTm.snd pRed) recTm pFst pSnd
  let pOuter := mkConsCong (KTm.fst pRed) h (cons2 (KTm.fst pRed) (KTm.snd pRed)) (cons2 h recTm) pFst pInner
  let p12 := mkEqTrans tyW2 (iterStepCand fL tyW2 v dup_step b) pCand pBeta
  mkEqTrans tyW2 (iterStepCand fL tyW2 v dup_step b) p12 pOuter

-- ============================================================================
-- Module Entries (Indices 0 .. 15)
-- ============================================================================

-- 0: le_succ : [tyN1] |- x <= S x
def entry_le_succ : KThmEntry :=
  let x := KTm.var 0
  let pRefl := mkSubRefl tyN1 x
  let pInr := (KProof.ax (KAxiom.s3R Ty.one x x)).andE2.impE (KProof.orI2 KFm.bot pRefl)
  let pSucc := (KProof.ax (KAxiom.s4 fN1 x (KTm.inr Ty.one tyN1 x))).andE2.impE
    (KProof.orI2 (KFm.eq tyN1 x (ktmSucc x)) pInr)
  ⟨[tyN1], KFm.sub tyN1 tyN1 x (ktmSucc x), some Footprint.muIPV, pSucc⟩

-- 1: n1_add_succ_r : [tyN1, tyN1] |- x + S y = S (x + y)
def entry_add_succ_r : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let goal := KFm.eq tyN1 (x.add (ktmSucc y)) (ktmSucc (x.add y))
  -- phi in tyN1 :: [tyN1, tyN1] = [tyN1, tyN1, tyN1]: var 0 = x', var 1 = x, var 2 = y
  let phi := KFm.eq tyN1 ((KTm.var 0).add (ktmSucc (KTm.var 2))) (ktmSucc ((KTm.var 0).add (KTm.var 2)))
  let pBase :=
    let yb := KTm.var 1
    let pL := KProof.ax (KAxiom.n1AddZero (ktmSucc yb))
    let pR0 := KProof.ax (KAxiom.n1AddZero yb)
    let pR := mkSuccCong (ktmZeroN1.add yb) yb pR0
    mkEqTrans tyN1 (ktmZeroN1.add (ktmSucc yb)) pL
      (mkEqSym tyN1 (ktmSucc (ktmZeroN1.add yb)) pR)
  let pStep :=
    let k := KTm.var 0
    let ys := KTm.var 2
    let p1 := KProof.ax (KAxiom.n1AddSucc k (ktmSucc ys))
    let p2 := mkSuccCong (k.add (ktmSucc ys)) (ktmSucc (k.add ys)) (KProof.hyp 0)
    let p3a := KProof.ax (KAxiom.n1AddSucc k ys)
    let p3 := mkSuccCong (ktmSucc (k.add ys)) ((ktmSucc k).add ys)
      (mkEqSym tyN1 ((ktmSucc k).add ys) p3a)
    mkEqTrans tyN1 ((ktmSucc k).add (ktmSucc ys)) p1
      (mkEqTrans tyN1 (ktmSucc (k.add (ktmSucc ys))) p2 p3)
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, unwrapPrf (mkN1Ind x phi pBase pStep)⟩

-- 2: le_zero_eq : [tyN1] |- x <= 0 -> x = 0
def entry_le_zero_eq : KThmEntry :=
  let x := KTm.var 0
  let z := ktmZeroN1
  let hyp := KFm.sub tyN1 tyN1 x z
  let pS4 := (KProof.ax (KAxiom.s4 fN1 x (KTm.inl Ty.one tyN1 KTm.unit))).andE1.impE (KProof.hyp 0)
  let pS3L := (KProof.ax (KAxiom.s3L tyN1 x KTm.unit)).andE1.impE (KProof.hyp 0)
  let pBot := (KProof.ax (KAxiom.s1 x)).andE1.impE (KProof.hyp 0)
  let pRight := KProof.orE pS3L
    (KProof.botE (KFm.eq tyN1 x z) (KProof.hyp 0))
    (KProof.botE (KFm.eq tyN1 x z) pBot)
  let body := KProof.orE pS4 (KProof.hyp 0) pRight
  ⟨[tyN1], hyp.imp (KFm.eq tyN1 x z), some Footprint.muIPV, KProof.impI hyp body⟩

-- 3: succ_le_mono : [tyN1, tyN1] |- x <= y -> S x <= S y
def entry_succ_le_mono : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let goal := (KFm.sub tyN1 tyN1 x y).imp (KFm.sub tyN1 tyN1 (ktmSucc x) (ktmSucc y))
  let phi := (KFm.sub tyN1 tyN1 (KTm.var 1) (KTm.var 0)).imp
    (KFm.sub tyN1 tyN1 (ktmSucc (KTm.var 1)) (ktmSucc (KTm.var 0)))
  let pBase :=
    let ante := KFm.sub tyN1 tyN1 x ktmZeroN1
    let pEq0 := (KProof.lemma 2 [x]).impE (KProof.hyp 0)
    let pEqS := mkSuccCong x ktmZeroN1 pEq0
    let pSub := mkSubEqL tyN1 tyN1 (ktmSucc ktmZeroN1) (ktmSucc x) (ktmSucc ktmZeroN1)
      (mkEqSym tyN1 (ktmSucc x) pEqS) (mkSubRefl tyN1 (ktmSucc ktmZeroN1))
    KProof.impI ante pSub
  let pStep :=
    let k := KTm.var 0
    let x1 := KTm.var 1
    let ante := KFm.sub tyN1 tyN1 x1 (ktmSucc k)
    let pS4 := (KProof.ax (KAxiom.s4 fN1 x1 (KTm.inr Ty.one tyN1 k))).andE1.impE (KProof.hyp 0)
    let pL :=
      let pEqS := mkSuccCong x1 (ktmSucc k) (KProof.hyp 0)
      mkSubEqL tyN1 tyN1 (ktmSucc (ktmSucc k)) (ktmSucc x1) (ktmSucc (ktmSucc k))
        (mkEqSym tyN1 (ktmSucc x1) pEqS) (mkSubRefl tyN1 (ktmSucc (ktmSucc k)))
    let pS3R := (KProof.ax (KAxiom.s3R Ty.one x1 k)).andE1.impE (KProof.hyp 0)
    let pR_R :=
      let pIH := (KProof.hyp 3).impE (KProof.hyp 0)
      let pLe := KProof.lemma 0 [ktmSucc k]
      mkSubTrans (ktmSucc x1) (ktmSucc k) (ktmSucc (ktmSucc k)) pIH pLe
    let pR := KProof.orE pS3R
      (KProof.botE (KFm.sub tyN1 tyN1 (ktmSucc x1) (ktmSucc (ktmSucc k))) (KProof.hyp 0))
      pR_R
    KProof.impI ante (KProof.orE pS4 pL pR)
  ⟨[tyN1, tyN1], goal, some Footprint.muIPV, unwrapPrf (mkN1Ind y phi pBase pStep)⟩

-- 4: sub_cons_tail : [tyTwo, tyW2] |- t <= cons2 h t
def entry_sub_cons_tail : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let c := cons2 h t
  let pRefl := mkSubRefl tyW2 t
  let pPair := (KProof.ax (KAxiom.s2 t h t)).andE2.impE
    (KProof.orI2 (KFm.bot.or (KFm.sub tyW2 tyTwo t h)) pRefl)
  let pInr := (KProof.ax (KAxiom.s3R Ty.one t (KTm.pair h t))).andE2.impE
    (KProof.orI2 KFm.bot pPair)
  let pCons := (KProof.ax (KAxiom.s4 fL t (KTm.inr Ty.one prodHW (KTm.pair h t)))).andE2.impE
    (KProof.orI2 (KFm.eq tyW2 t c) pInr)
  ⟨[tyTwo, tyW2], KFm.sub tyW2 tyW2 t c, some Footprint.muIPV, pCons⟩

-- 5: two_norm_eq : [tyTwo] |- b.norm = S (S 0)
def entry_two_norm_eq : KThmEntry :=
  let k2 := ktmSucc (ktmSucc ktmZeroN1)
  let motive := KFm.eq tyN1 ((KTm.var 0).norm) k2
  let pUnit := KProof.ax KAxiom.n2Unit
  let pFF := mkEqTrans tyN1 ktmFF.norm
    (KProof.ax (KAxiom.n2Inl Ty.one KTm.unit))
    (mkSuccCong KTm.unit.norm (ktmSucc ktmZeroN1) pUnit)
  let pTT := mkEqTrans tyN1 ktmTT.norm
    (KProof.ax (KAxiom.n2Inr Ty.one KTm.unit))
    (mkSuccCong KTm.unit.norm (ktmSucc ktmZeroN1) pUnit)
  ⟨[tyTwo], KFm.eq tyN1 ((KTm.var 0).norm) k2, some Footprint.muIPV,
    mkTwoCases (KTm.var 0) motive pFF pTT⟩

-- 6: flip_two_norm : [tyTwo] |- (flipBit b).norm = b.norm
def entry_flip_two_norm : KThmEntry :=
  let b := KTm.var 0
  let motive := KFm.eq tyN1 ((flipBit (KTm.var 0)).norm) ((KTm.var 0).norm)
  let pFF1 := mkNormCong tyTwo (flipBit ktmFF) ktmTT
    (KProof.ax (KAxiom.d3BetaL Ty.one KTm.unit ktmTT ktmFF))
  let pFF2 := mkEqTrans tyN1 ktmTT.norm (KProof.lemma 5 [ktmTT])
    (mkEqSym tyN1 ktmFF.norm (KProof.lemma 5 [ktmFF]))
  let pFF := mkEqTrans tyN1 (flipBit ktmFF).norm pFF1 pFF2
  let pTT1 := mkNormCong tyTwo (flipBit ktmTT) ktmFF
    (KProof.ax (KAxiom.d3BetaR Ty.one KTm.unit ktmTT ktmFF))
  let pTT2 := mkEqTrans tyN1 ktmFF.norm (KProof.lemma 5 [ktmFF])
    (mkEqSym tyN1 ktmTT.norm (KProof.lemma 5 [ktmTT]))
  let pTT := mkEqTrans tyN1 (flipBit ktmTT).norm pTT1 pTT2
  ⟨[tyTwo], KFm.eq tyN1 ((flipBit b).norm) b.norm, some Footprint.muIPV,
    mkTwoCases b motive pFF pTT⟩

-- 7: cons_norm_eq : [tyTwo, tyW2] |- (cons2 h t).norm = S^5 (t.norm)
def entry_cons_norm_eq : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let c := cons2 h t
  let p1 := KProof.ax (KAxiom.n2In fL (KTm.inr Ty.one prodHW (KTm.pair h t)))
  let p2 := mkSuccCong ((KTm.inr Ty.one prodHW (KTm.pair h t)).norm)
    (ktmSucc (KTm.pair h t).norm) (KProof.ax (KAxiom.n2Inr Ty.one (KTm.pair h t)))
  let p3 := mkSuccCongN 2 (KTm.pair h t).norm (ktmSucc (h.norm.add t.norm))
    (KProof.ax (KAxiom.n2Pair h t))
  let p4 := mkSuccCongN 3 (h.norm.add t.norm) ((ktmSucc (ktmSucc ktmZeroN1)).add t.norm)
    (mkAddCong h.norm (ktmSucc (ktmSucc ktmZeroN1)) t.norm t.norm
      (KProof.lemma 5 [h]) (KProof.eqI t.norm))
  let p5 := mkSuccCongN 3 ((ktmSucc (ktmSucc ktmZeroN1)).add t.norm)
    (ktmSucc ((ktmSucc ktmZeroN1).add t.norm))
    (KProof.ax (KAxiom.n1AddSucc (ktmSucc ktmZeroN1) t.norm))
  let p6 := mkSuccCongN 4 ((ktmSucc ktmZeroN1).add t.norm) (ktmSucc (ktmZeroN1.add t.norm))
    (KProof.ax (KAxiom.n1AddSucc ktmZeroN1 t.norm))
  let p7 := mkSuccCongN 5 (ktmZeroN1.add t.norm) t.norm
    (KProof.ax (KAxiom.n1AddZero t.norm))
  let pChain :=
    mkEqTrans tyN1 c.norm p1
      (mkEqTrans tyN1 (ktmSucc (KTm.inr Ty.one prodHW (KTm.pair h t)).norm) p2
        (mkEqTrans tyN1 (iterSucc 2 (KTm.pair h t).norm) p3
          (mkEqTrans tyN1 (iterSucc 3 (h.norm.add t.norm)) p4
            (mkEqTrans tyN1 (iterSucc 3 ((ktmSucc (ktmSucc ktmZeroN1)).add t.norm)) p5
              (mkEqTrans tyN1 (iterSucc 4 ((ktmSucc ktmZeroN1).add t.norm)) p6 p7)))))
  ⟨[tyTwo, tyW2], KFm.eq tyN1 c.norm (iterSucc 5 t.norm), some Footprint.muIPV, pChain⟩

-- helper: add_succ_r_n n a b proves a + S^n b = S^n (a + b)
def mkAddSuccRN : Nat → KTm → KTm → KProof
  | 0, a, b => KProof.eqI (a.add b)
  | n + 1, a, b =>
      let pStep := KProof.lemma 1 [a, iterSucc n b]
      let pRec := mkSuccCong (a.add (iterSucc n b)) (iterSucc n (a.add b))
        (mkAddSuccRN n a b)
      mkEqTrans tyN1 (a.add (iterSucc (n + 1) b)) pStep pRec

-- helper: add_succ_l_n n a b proves (S^n a) + b = S^n (a + b)
def mkAddSuccLN : Nat → KTm → KTm → KProof
  | 0, a, b => KProof.eqI (a.add b)
  | n + 1, a, b =>
      let pStep := KProof.ax (KAxiom.n1AddSucc (iterSucc n a) b)
      let pRec := mkSuccCong ((iterSucc n a).add b) (iterSucc n (a.add b))
        (mkAddSuccLN n a b)
      mkEqTrans tyN1 ((iterSucc (n + 1) a).add b) pStep pRec

-- 8: pair_cons_norm_eq : [tyTwo, tyW2] |- (pair (cons2 h t) (cons2 h t)).norm = S^10 ((pair t t).norm)
def entry_pair_cons_norm_eq : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let c := cons2 h t
  let pc := KTm.pair c c
  let pt := KTm.pair t t
  let p1 := KProof.ax (KAxiom.n2Pair c c)
  let pC := KProof.lemma 7 [h, t]
  let p2 := mkSuccCong (c.norm.add c.norm)
    ((iterSucc 5 t.norm).add (iterSucc 5 t.norm))
    (mkAddCong c.norm (iterSucc 5 t.norm) c.norm (iterSucc 5 t.norm) pC pC)
  let p3 := mkSuccCong ((iterSucc 5 t.norm).add (iterSucc 5 t.norm))
    (iterSucc 5 (t.norm.add (iterSucc 5 t.norm)))
    (mkAddSuccLN 5 t.norm (iterSucc 5 t.norm))
  let p4 := mkSuccCongN 6 (t.norm.add (iterSucc 5 t.norm))
    (iterSucc 5 (t.norm.add t.norm))
    (mkAddSuccRN 5 t.norm t.norm)
  let p5 := mkSuccCongN 10 pt.norm (ktmSucc (t.norm.add t.norm))
    (KProof.ax (KAxiom.n2Pair t t))
  let p5sym := mkEqSym tyN1 (iterSucc 10 pt.norm) p5
  let pChain :=
    mkEqTrans tyN1 pc.norm p1
      (mkEqTrans tyN1 (ktmSucc (c.norm.add c.norm)) p2
        (mkEqTrans tyN1 (ktmSucc ((iterSucc 5 t.norm).add (iterSucc 5 t.norm))) p3
          (mkEqTrans tyN1 (iterSucc 6 (t.norm.add (iterSucc 5 t.norm))) p4 p5sym)))
  ⟨[tyTwo, tyW2], KFm.eq tyN1 pc.norm (iterSucc 10 pt.norm), some Footprint.muIPV, pChain⟩

-- helper: le_succ_n n a proves a <= S^n a
def mkLeSuccN : Nat → KTm → KProof
  | 0, a => mkSubRefl tyN1 a
  | n + 1, a =>
      mkSubTrans a (iterSucc n a) (iterSucc (n + 1) a)
        (mkLeSuccN n a) (KProof.lemma 0 [iterSucc n a])

-- helper: succ_le_mono_n n a b p proves S^n a <= S^n b from p : a <= b
def mkSuccLeMonoN : Nat → KTm → KTm → KProof → KProof
  | 0, _, _, p => p
  | n + 1, a, b, p =>
      (KProof.lemma 3 [iterSucc n a, iterSucc n b]).impE
        (mkSuccLeMonoN n a b p)

-- 9: neg_bits_iter_spec : [tyW2, tyW2, tyW2] |-
--    (x.norm <= b1.norm ∧ x.norm <= b2.norm) -> (neg_bits_iter x b1 = neg_bits_iter x b2 ∧ (neg_bits_iter x b1).norm = x.norm)
def entry_neg_bits_iter_spec : KThmEntry :=
  let mkGoal (x b1 b2 : KTm) : KFm :=
    ((KFm.sub tyN1 tyN1 x.norm b1.norm).and (KFm.sub tyN1 tyN1 x.norm b2.norm)).imp
      ((KFm.eq tyW2 (neg_bits_iter x b1) (neg_bits_iter x b2)).and
        (KFm.eq tyN1 (neg_bits_iter x b1).norm x.norm))
  let goal := mkGoal (KTm.var 0) (KTm.var 1) (KTm.var 2)
  -- phi in tyW2 :: [tyW2, tyW2, tyW2]: var 0 = x', var 1 = x, var 2 = b1, var 3 = b2
  let phi := mkGoal (KTm.var 0) (KTm.var 2) (KTm.var 3)
  let pNil :=
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    let ante := (KFm.sub tyN1 tyN1 nil2.norm b1.norm).and (KFm.sub tyN1 tyN1 nil2.norm b2.norm)
    let pC1 := mkNegCandNilEq b1
    let pC2 := mkNegCandNilEq b2
    let cand1 := iterStepCand fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) neg_step b1
    let cand2 := iterStepCand fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) neg_step b2
    let pBnd1 := mkSubEqL tyN1 tyN1 nil2.norm cand1.norm b1.norm
      (mkEqSym tyN1 cand1.norm (mkNormCong tyW2 cand1 nil2 pC1)) (KProof.hyp 0).andE1
    let pBnd2 := mkSubEqL tyN1 tyN1 nil2.norm cand2.norm b2.norm
      (mkEqSym tyN1 cand2.norm (mkNormCong tyW2 cand2 nil2 pC2)) (KProof.hyp 0).andE2
    let pIt1 := mkEqTrans tyW2 (neg_bits_iter nil2 b1)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) neg_step b1)).impE pBnd1) pC1
    let pIt2 := mkEqTrans tyW2 (neg_bits_iter nil2 b2)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) neg_step b2)).impE pBnd2) pC2
    let pEq := mkEqTrans tyW2 (neg_bits_iter nil2 b1) pIt1 (mkEqSym tyW2 (neg_bits_iter nil2 b2) pIt2)
    let pNorm := mkNormCong tyW2 (neg_bits_iter nil2 b1) nil2 pIt1
    KProof.impI ante (KProof.andI pEq pNorm)
  let pCons :=
    -- context: [tyW2, tyTwo, tyW2, tyW2, tyW2]: var 0 = t, var 1 = h, var 2 = x, var 3 = b1, var 4 = b2
    let t := KTm.var 0
    let h := KTm.var 1
    let b1 := KTm.var 3
    let b2 := KTm.var 4
    let c := cons2 h t
    let ante := (KFm.sub tyN1 tyN1 c.norm b1.norm).and (KFm.sub tyN1 tyN1 c.norm b2.norm)
    let pSubT := (KProof.ax (KAxiom.s5NormMono t c)).impE (KProof.lemma 4 [h, t])
    let pLe1 := mkSubTrans t.norm c.norm b1.norm pSubT (KProof.hyp 0).andE1
    let pLe2 := mkSubTrans t.norm c.norm b2.norm pSubT (KProof.hyp 0).andE2
    let pIH := (KProof.hyp 1).impE (KProof.andI pLe1 pLe2)
    let pEqT := pIH.andE1
    let pNormT1 := pIH.andE2
    let pNormT2 := mkEqTrans tyN1 (neg_bits_iter t b2).norm
      (mkNormCong tyW2 (neg_bits_iter t b2) (neg_bits_iter t b1)
        (mkEqSym tyW2 (neg_bits_iter t b1) pEqT)) pNormT1
    let fh := flipBit h
    let pC1 := mkNegCandConsEq h t b1
    let pC2 := mkNegCandConsEq h t b2
    let rhs1 := cons2 fh (neg_bits_iter t b1)
    let rhs2 := cons2 fh (neg_bits_iter t b2)
    let cand1 := iterStepCand fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) neg_step b1
    let cand2 := iterStepCand fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) neg_step b2
    let pNormC := KProof.lemma 7 [h, t]
    let pNormR1 := mkEqTrans tyN1 rhs1.norm (KProof.lemma 7 [fh, neg_bits_iter t b1])
      (mkEqTrans tyN1 (iterSucc 5 (neg_bits_iter t b1).norm)
        (mkSuccCongN 5 (neg_bits_iter t b1).norm t.norm pNormT1)
        (mkEqSym tyN1 c.norm pNormC))
    let pNormR2 := mkEqTrans tyN1 rhs2.norm (KProof.lemma 7 [fh, neg_bits_iter t b2])
      (mkEqTrans tyN1 (iterSucc 5 (neg_bits_iter t b2).norm)
        (mkSuccCongN 5 (neg_bits_iter t b2).norm t.norm pNormT2)
        (mkEqSym tyN1 c.norm pNormC))
    let pNormCand1 := mkEqTrans tyN1 cand1.norm (mkNormCong tyW2 cand1 rhs1 pC1) pNormR1
    let pNormCand2 := mkEqTrans tyN1 cand2.norm (mkNormCong tyW2 cand2 rhs2 pC2) pNormR2
    let pBnd1 := mkSubEqL tyN1 tyN1 c.norm cand1.norm b1.norm
      (mkEqSym tyN1 cand1.norm pNormCand1) (KProof.hyp 0).andE1
    let pBnd2 := mkSubEqL tyN1 tyN1 c.norm cand2.norm b2.norm
      (mkEqSym tyN1 cand2.norm pNormCand2) (KProof.hyp 0).andE2
    let pIt1 := mkEqTrans tyW2 (neg_bits_iter c b1)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) neg_step b1)).impE pBnd1) pC1
    let pIt2 := mkEqTrans tyW2 (neg_bits_iter c b2)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) neg_step b2)).impE pBnd2) pC2
    let pRhsEq := mkConsCong fh fh (neg_bits_iter t b1) (neg_bits_iter t b2) (KProof.eqI fh) pEqT
    let pEq := mkEqTrans tyW2 (neg_bits_iter c b1) pIt1
      (mkEqTrans tyW2 rhs1 pRhsEq (mkEqSym tyW2 (neg_bits_iter c b2) pIt2))
    let pNorm := mkEqTrans tyN1 (neg_bits_iter c b1).norm
      (mkNormCong tyW2 (neg_bits_iter c b1) rhs1 pIt1) pNormR1
    KProof.impI ante (KProof.andI pEq pNorm)
  ⟨[tyW2, tyW2, tyW2], goal, some Footprint.muIPV,
    unwrapPrf (mkListInd tyTwo (KTm.var 0) phi pNil pCons)⟩

-- 10: neg_bits_nil : [] |- neg_bits nil2 = nil2
def entry_neg_bits_nil : KThmEntry :=
  let pC := mkNegCandNilEq nil2
  let cand := iterStepCand fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) neg_step nil2
  let pBnd := mkSubEqL tyN1 tyN1 nil2.norm cand.norm nil2.norm
    (mkEqSym tyN1 cand.norm (mkNormCong tyW2 cand nil2 pC)) (mkSubRefl tyN1 nil2.norm)
  let pIt := mkEqTrans tyW2 (neg_bits nil2)
    ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) neg_step nil2)).impE pBnd) pC
  ⟨[], KFm.eq tyW2 (neg_bits nil2) nil2, some Footprint.muIPV, pIt⟩

-- 11: neg_bits_cons : [tyTwo, tyW2] |- neg_bits (cons2 h t) = cons2 (flipBit h) (neg_bits t)
def entry_neg_bits_cons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let c := cons2 h t
  let pSubT := (KProof.ax (KAxiom.s5NormMono t c)).impE (KProof.lemma 4 [h, t])
  let pSpec := (KProof.lemma 9 [t, c, t]).impE (KProof.andI pSubT (mkSubRefl tyN1 t.norm))
  let pEqRec := pSpec.andE1
  let pNormRec := pSpec.andE2
  let fh := flipBit h
  let pC := mkNegCandConsEq h t c
  let rhs := cons2 fh (neg_bits_iter t c)
  let cand := iterStepCand fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) neg_step c
  let pNormRhs := mkEqTrans tyN1 rhs.norm (KProof.lemma 7 [fh, neg_bits_iter t c])
    (mkEqTrans tyN1 (iterSucc 5 (neg_bits_iter t c).norm)
      (mkSuccCongN 5 (neg_bits_iter t c).norm t.norm pNormRec)
      (mkEqSym tyN1 c.norm (KProof.lemma 7 [h, t])))
  let pNormCand := mkEqTrans tyN1 cand.norm (mkNormCong tyW2 cand rhs pC) pNormRhs
  let pBnd := mkSubEqL tyN1 tyN1 c.norm cand.norm c.norm
    (mkEqSym tyN1 cand.norm pNormCand) (mkSubRefl tyN1 c.norm)
  let pIt := mkEqTrans tyW2 (neg_bits c)
    ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) neg_step c)).impE pBnd) pC
  let pRes := mkEqTrans tyW2 (neg_bits c) pIt
    (mkConsCong fh fh (neg_bits_iter t c) (neg_bits t) (KProof.eqI fh) pEqRec)
  ⟨[tyTwo, tyW2], KFm.eq tyW2 (neg_bits c) (cons2 fh (neg_bits t)), some Footprint.muIPV, pRes⟩

-- 12: dup_bits_iter_spec : [tyW2, prodWW, prodWW] |-
--     ((pair x x).norm <= b1.norm ∧ (pair x x).norm <= b2.norm) ->
--     (dup_bits_iter x b1 = dup_bits_iter x b2 ∧ (dup_bits_iter x b1).norm <= (pair x x).norm)
def entry_dup_bits_iter_spec : KThmEntry :=
  let mkGoal (x b1 b2 : KTm) : KFm :=
    let px := KTm.pair x x
    ((KFm.sub tyN1 tyN1 px.norm b1.norm).and (KFm.sub tyN1 tyN1 px.norm b2.norm)).imp
      ((KFm.eq tyW2 (dup_bits_iter x b1) (dup_bits_iter x b2)).and
        (KFm.sub tyN1 tyN1 (dup_bits_iter x b1).norm px.norm))
  let goal := mkGoal (KTm.var 0) (KTm.var 1) (KTm.var 2)
  -- phi in tyW2 :: [tyW2, prodWW, prodWW]: var 0 = x', var 1 = x, var 2 = b1, var 3 = b2
  let phi := mkGoal (KTm.var 0) (KTm.var 2) (KTm.var 3)
  let pNil :=
    let b1 := KTm.var 1
    let b2 := KTm.var 2
    let pnil := KTm.pair nil2 nil2
    let ante := (KFm.sub tyN1 tyN1 pnil.norm b1.norm).and (KFm.sub tyN1 tyN1 pnil.norm b2.norm)
    let pNilSubPair := (KProof.ax (KAxiom.s2 nil2 nil2 nil2)).andE2.impE
      (KProof.orI2 (KFm.bot.or (KFm.sub tyW2 tyW2 nil2 nil2)) (mkSubRefl tyW2 nil2))
    let pNilNormLe := (KProof.ax (KAxiom.s5NormMono nil2 pnil)).impE pNilSubPair
    let pLe1 := mkSubTrans nil2.norm pnil.norm b1.norm pNilNormLe (KProof.hyp 0).andE1
    let pLe2 := mkSubTrans nil2.norm pnil.norm b2.norm pNilNormLe (KProof.hyp 0).andE2
    let pC1 := mkDupCandNilEq b1
    let pC2 := mkDupCandNilEq b2
    let cand1 := iterStepCand fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) dup_step b1
    let cand2 := iterStepCand fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) dup_step b2
    let pBnd1 := mkSubEqL tyN1 tyN1 nil2.norm cand1.norm b1.norm
      (mkEqSym tyN1 cand1.norm (mkNormCong tyW2 cand1 nil2 pC1)) pLe1
    let pBnd2 := mkSubEqL tyN1 tyN1 nil2.norm cand2.norm b2.norm
      (mkEqSym tyN1 cand2.norm (mkNormCong tyW2 cand2 nil2 pC2)) pLe2
    let pIt1 := mkEqTrans tyW2 (dup_bits_iter nil2 b1)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) dup_step b1)).impE pBnd1) pC1
    let pIt2 := mkEqTrans tyW2 (dup_bits_iter nil2 b2)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) dup_step b2)).impE pBnd2) pC2
    let pEq := mkEqTrans tyW2 (dup_bits_iter nil2 b1) pIt1 (mkEqSym tyW2 (dup_bits_iter nil2 b2) pIt2)
    let pNorm := mkSubEqL tyN1 tyN1 nil2.norm (dup_bits_iter nil2 b1).norm pnil.norm
      (mkEqSym tyN1 (dup_bits_iter nil2 b1).norm (mkNormCong tyW2 (dup_bits_iter nil2 b1) nil2 pIt1))
      pNilNormLe
    KProof.impI ante (KProof.andI pEq pNorm)
  let pCons :=
    -- context: [tyW2, tyTwo, tyW2, prodWW, prodWW]: var 0 = t, var 1 = h, var 2 = x, var 3 = b1, var 4 = b2
    let t := KTm.var 0
    let h := KTm.var 1
    let b1 := KTm.var 3
    let b2 := KTm.var 4
    let c := cons2 h t
    let pc := KTm.pair c c
    let pt := KTm.pair t t
    let ante := (KFm.sub tyN1 tyN1 pc.norm b1.norm).and (KFm.sub tyN1 tyN1 pc.norm b2.norm)
    let pPairNorm := KProof.lemma 8 [h, t]
    let pPtLePc := mkSubEqR tyN1 tyN1 pt.norm (iterSucc 10 pt.norm) pc.norm
      (mkEqSym tyN1 pc.norm pPairNorm) (mkLeSuccN 10 pt.norm)
    let pLe1 := mkSubTrans pt.norm pc.norm b1.norm pPtLePc (KProof.hyp 0).andE1
    let pLe2 := mkSubTrans pt.norm pc.norm b2.norm pPtLePc (KProof.hyp 0).andE2
    let pIH := (KProof.hyp 1).impE (KProof.andI pLe1 pLe2)
    let pEqT := pIH.andE1
    let pNormLe1 := pIH.andE2
    let pNormLe2 := mkSubEqL tyN1 tyN1 (dup_bits_iter t b1).norm (dup_bits_iter t b2).norm pt.norm
      (mkNormCong tyW2 (dup_bits_iter t b1) (dup_bits_iter t b2) pEqT) pNormLe1
    let pC1 := mkDupCandConsEq h t b1
    let pC2 := mkDupCandConsEq h t b2
    let r1 := dup_bits_iter t b1
    let r2 := dup_bits_iter t b2
    let rhs1 := cons2 h (cons2 h r1)
    let rhs2 := cons2 h (cons2 h r2)
    let cand1 := iterStepCand fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step b1
    let cand2 := iterStepCand fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step b2
    let mkRhsNormEq (r : KTm) : KProof :=
      let pA := KProof.lemma 7 [h, cons2 h r]
      let pB := mkSuccCongN 5 (cons2 h r).norm (iterSucc 5 r.norm) (KProof.lemma 7 [h, r])
      mkEqTrans tyN1 (cons2 h (cons2 h r)).norm pA pB
    let pNormR1Le := mkSubEqR tyN1 tyN1 (iterSucc 10 r1.norm) (iterSucc 10 pt.norm) pc.norm
      (mkEqSym tyN1 pc.norm pPairNorm) (mkSuccLeMonoN 10 r1.norm pt.norm pNormLe1)
    let pNormR2Le := mkSubEqR tyN1 tyN1 (iterSucc 10 r2.norm) (iterSucc 10 pt.norm) pc.norm
      (mkEqSym tyN1 pc.norm pPairNorm) (mkSuccLeMonoN 10 r2.norm pt.norm pNormLe2)
    let pRhs1Le := mkSubEqL tyN1 tyN1 (iterSucc 10 r1.norm) rhs1.norm pc.norm
      (mkEqSym tyN1 rhs1.norm (mkRhsNormEq r1)) pNormR1Le
    let pRhs2Le := mkSubEqL tyN1 tyN1 (iterSucc 10 r2.norm) rhs2.norm pc.norm
      (mkEqSym tyN1 rhs2.norm (mkRhsNormEq r2)) pNormR2Le
    let pCand1Le := mkSubEqL tyN1 tyN1 rhs1.norm cand1.norm pc.norm
      (mkEqSym tyN1 cand1.norm (mkNormCong tyW2 cand1 rhs1 pC1)) pRhs1Le
    let pCand2Le := mkSubEqL tyN1 tyN1 rhs2.norm cand2.norm pc.norm
      (mkEqSym tyN1 cand2.norm (mkNormCong tyW2 cand2 rhs2 pC2)) pRhs2Le
    let pBnd1 := mkSubTrans cand1.norm pc.norm b1.norm pCand1Le (KProof.hyp 0).andE1
    let pBnd2 := mkSubTrans cand2.norm pc.norm b2.norm pCand2Le (KProof.hyp 0).andE2
    let pIt1 := mkEqTrans tyW2 (dup_bits_iter c b1)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step b1)).impE pBnd1) pC1
    let pIt2 := mkEqTrans tyW2 (dup_bits_iter c b2)
      ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step b2)).impE pBnd2) pC2
    let pRhsEq := mkConsCong h h (cons2 h r1) (cons2 h r2) (KProof.eqI h)
      (mkConsCong h h r1 r2 (KProof.eqI h) pEqT)
    let pEq := mkEqTrans tyW2 (dup_bits_iter c b1) pIt1
      (mkEqTrans tyW2 rhs1 pRhsEq (mkEqSym tyW2 (dup_bits_iter c b2) pIt2))
    let pOutLe := mkSubEqL tyN1 tyN1 cand1.norm (dup_bits_iter c b1).norm pc.norm
      (mkNormCong tyW2 cand1 (dup_bits_iter c b1)
        (mkEqSym tyW2 (dup_bits_iter c b1)
          ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step b1)).impE pBnd1)))
      pCand1Le
    KProof.impI ante (KProof.andI pEq pOutLe)
  ⟨[tyW2, prodWW, prodWW], goal, some Footprint.muIPV,
    unwrapPrf (mkListInd tyTwo (KTm.var 0) phi pNil pCons)⟩

-- 13: dup_bits_nil : [] |- dup_bits nil2 = nil2
def entry_dup_bits_nil : KThmEntry :=
  let pnil := KTm.pair nil2 nil2
  let pNilSubPair := (KProof.ax (KAxiom.s2 nil2 nil2 nil2)).andE2.impE
    (KProof.orI2 (KFm.bot.or (KFm.sub tyW2 tyW2 nil2 nil2)) (mkSubRefl tyW2 nil2))
  let pNilNormLe := (KProof.ax (KAxiom.s5NormMono nil2 pnil)).impE pNilSubPair
  let pC := mkDupCandNilEq pnil
  let cand := iterStepCand fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) dup_step pnil
  let pBnd := mkSubEqL tyN1 tyN1 nil2.norm cand.norm pnil.norm
    (mkEqSym tyN1 cand.norm (mkNormCong tyW2 cand nil2 pC)) pNilNormLe
  let pIt := mkEqTrans tyW2 (dup_bits nil2)
    ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inl Ty.one prodHW KTm.unit) dup_step pnil)).impE pBnd) pC
  ⟨[], KFm.eq tyW2 (dup_bits nil2) nil2, some Footprint.muIPV, pIt⟩

-- 14: dup_bits_cons : [tyTwo, tyW2] |- dup_bits (cons2 h t) = cons2 h (cons2 h (dup_bits t))
def entry_dup_bits_cons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let c := cons2 h t
  let pc := KTm.pair c c
  let pt := KTm.pair t t
  let pPairNorm := KProof.lemma 8 [h, t]
  let pPtLePc := mkSubEqR tyN1 tyN1 pt.norm (iterSucc 10 pt.norm) pc.norm
    (mkEqSym tyN1 pc.norm pPairNorm) (mkLeSuccN 10 pt.norm)
  let pSpec := (KProof.lemma 12 [t, pc, pt]).impE (KProof.andI pPtLePc (mkSubRefl tyN1 pt.norm))
  let pEqRec := pSpec.andE1
  let pNormRecLe := pSpec.andE2
  let r := dup_bits_iter t pc
  let rhs := cons2 h (cons2 h r)
  let cand := iterStepCand fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step pc
  let pC := mkDupCandConsEq h t pc
  let pRhsNorm := mkEqTrans tyN1 rhs.norm (KProof.lemma 7 [h, cons2 h r])
    (mkSuccCongN 5 (cons2 h r).norm (iterSucc 5 r.norm) (KProof.lemma 7 [h, r]))
  let pNormLe := mkSubEqR tyN1 tyN1 (iterSucc 10 r.norm) (iterSucc 10 pt.norm) pc.norm
    (mkEqSym tyN1 pc.norm pPairNorm) (mkSuccLeMonoN 10 r.norm pt.norm pNormRecLe)
  let pRhsLe := mkSubEqL tyN1 tyN1 (iterSucc 10 r.norm) rhs.norm pc.norm
    (mkEqSym tyN1 rhs.norm pRhsNorm) pNormLe
  let pBnd := mkSubEqL tyN1 tyN1 rhs.norm cand.norm pc.norm
    (mkEqSym tyN1 cand.norm (mkNormCong tyW2 cand rhs pC)) pRhsLe
  let pIt := mkEqTrans tyW2 (dup_bits c)
    ((KProof.ax (KAxiom.i1 fL tyW2 (KTm.inr Ty.one prodHW (KTm.pair h t)) dup_step pc)).impE pBnd) pC
  let pRes := mkEqTrans tyW2 (dup_bits c) pIt
    (mkConsCong h h (cons2 h r) (cons2 h (dup_bits t)) (KProof.eqI h)
      (mkConsCong h h r (dup_bits t) (KProof.eqI h) pEqRec))
  ⟨[tyTwo, tyW2], KFm.eq tyW2 (dup_bits c) (cons2 h (cons2 h (dup_bits t))), some Footprint.muIPV, pRes⟩

-- 15: d2_comp : [tyW2] |- dup_bits (neg_bits (.var 0)) = neg_bits (dup_bits (.var 0))
def entry_d2_comp : KThmEntry :=
  let phi := KFm.eq tyW2 (dup_bits (neg_bits (KTm.var 0))) (neg_bits (dup_bits (KTm.var 0)))
  let pNil :=
    let pL1 := mkCong tyW2 (dup_bits (KTm.var 0)) (neg_bits nil2) (KProof.lemma 10 [])
    let pL2 := KProof.lemma 13 []
    let pL := mkEqTrans tyW2 (dup_bits (neg_bits nil2)) pL1 pL2
    let pR1 := mkCong tyW2 (neg_bits (KTm.var 0)) (dup_bits nil2) (KProof.lemma 13 [])
    let pR2 := KProof.lemma 10 []
    let pR := mkEqTrans tyW2 (neg_bits (dup_bits nil2)) pR1 pR2
    mkEqTrans tyW2 (dup_bits (neg_bits nil2)) pL (mkEqSym tyW2 (neg_bits (dup_bits nil2)) pR)
  let pCons :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c := cons2 h t
    let fh := flipBit h
    let pL1 := mkCong tyW2 (dup_bits (KTm.var 0)) (neg_bits c) (KProof.lemma 11 [h, t])
    let pL2 := KProof.lemma 14 [fh, neg_bits t]
    let pL3 := mkConsCong fh fh (cons2 fh (dup_bits (neg_bits t))) (cons2 fh (neg_bits (dup_bits t)))
      (KProof.eqI fh)
      (mkConsCong fh fh (dup_bits (neg_bits t)) (neg_bits (dup_bits t)) (KProof.eqI fh) (KProof.hyp 0))
    let pL := mkEqTrans tyW2 (dup_bits (neg_bits c)) pL1
      (mkEqTrans tyW2 (dup_bits (cons2 fh (neg_bits t))) pL2 pL3)
    let pR1 := mkCong tyW2 (neg_bits (KTm.var 0)) (dup_bits c) (KProof.lemma 14 [h, t])
    let pR2 := KProof.lemma 11 [h, cons2 h (dup_bits t)]
    let pR3 := mkConsCong fh fh (neg_bits (cons2 h (dup_bits t))) (cons2 fh (neg_bits (dup_bits t)))
      (KProof.eqI fh) (KProof.lemma 11 [h, dup_bits t])
    let pR := mkEqTrans tyW2 (neg_bits (dup_bits c)) pR1
      (mkEqTrans tyW2 (neg_bits (cons2 h (cons2 h (dup_bits t)))) pR2 pR3)
    mkEqTrans tyW2 (dup_bits (neg_bits c)) pL
      (mkEqSym tyW2 (neg_bits (dup_bits c)) pR)
  ⟨[tyW2], phi, some Footprint.muIPV, unwrapPrf (mkListInd tyTwo (KTm.var 0) phi pNil pCons)⟩

def d2Entries : List KThmEntry :=
  [ entry_le_succ          -- 0
  , entry_add_succ_r       -- 1
  , entry_le_zero_eq       -- 2
  , entry_succ_le_mono     -- 3
  , entry_sub_cons_tail    -- 4
  , entry_two_norm_eq      -- 5
  , entry_flip_two_norm    -- 6
  , entry_cons_norm_eq     -- 7
  , entry_pair_cons_norm_eq -- 8
  , entry_neg_bits_iter_spec -- 9
  , entry_neg_bits_nil     -- 10
  , entry_neg_bits_cons    -- 11
  , entry_dup_bits_iter_spec -- 12
  , entry_dup_bits_nil     -- 13
  , entry_dup_bits_cons    -- 14
  , entry_d2_comp          -- 15
  ]

theorem chk_0 : checkModule (d2Entries.take 1) = true := by rfl
theorem chk_1 : checkModule (d2Entries.take 2) = true := by rfl
theorem chk_2 : checkModule (d2Entries.take 3) = true := by rfl
theorem chk_3 : checkModule (d2Entries.take 4) = true := by rfl
theorem chk_4 : checkModule (d2Entries.take 5) = true := by rfl
theorem chk_5 : checkModule (d2Entries.take 6) = true := by rfl
theorem chk_6 : checkModule (d2Entries.take 7) = true := by rfl
theorem chk_7 : checkModule (d2Entries.take 8) = true := by rfl
theorem chk_8 : checkModule (d2Entries.take 9) = true := by rfl
theorem chk_9 : checkModule (d2Entries.take 10) = true := by rfl
theorem chk_10 : checkModule (d2Entries.take 11) = true := by rfl
theorem chk_11 : checkModule (d2Entries.take 12) = true := by rfl
theorem chk_12 : checkModule (d2Entries.take 13) = true := by rfl
theorem chk_13 : checkModule (d2Entries.take 14) = true := by rfl
theorem chk_14 : checkModule (d2Entries.take 15) = true := by rfl

theorem d2_valid : ModuleValid d2Entries :=
  checkModule_sound d2Entries rfl

theorem neg_bits_subst_eq (c : KTm) :
    ktmSubst (scons c KTm.var) (neg_bits (.var 0)) = neg_bits c := by
  rfl

theorem neg_bits_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d2_valid.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem neg_bits_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1)))
        (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1)))) :=
  d2_valid.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem dup_bits_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  d2_valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem dup_bits_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2 (dup_bits (ktmCons tyTwo (.var 0) (.var 1)))
        (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (dup_bits (.var 1))))) :=
  d2_valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2

theorem d2_comp :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyW2 (dup_bits (neg_bits (.var 0))) (neg_bits (dup_bits (.var 0)))) :=
  d2_valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
