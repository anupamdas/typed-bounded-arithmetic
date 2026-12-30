import MuPVLean
open MuPVLean

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

-- ============================================================================
-- Part 1: Exported Object-Level Macros
-- ============================================================================

private def sum_vals_step : KTm :=
  .case (.var 0) ktmZeroN1 (.add (.fst (.var 0)) (.snd (.var 0)))

def sum_vals (vs : KTm) : KTm :=
  .iter (fList tyN1) tyN1 vs sum_vals_step vs

private def count_pos_step : KTm :=
  .case (.var 0) ktmZeroN1
    (.case (.out (.fst (.var 0))) (.snd (.var 1)) (ktmSucc (.snd (.var 1))))

def count_pos (vs : KTm) : KTm :=
  .iter (fList tyN1) tyN1 vs count_pos_step vs

private def sum_sq_step : KTm :=
  .case (.var 0) ktmZeroN1
    (.add (.mul (.fst (.var 0)) (.fst (.var 0))) (.snd (.var 0)))

def sum_sq_at (cap vs : KTm) : KTm :=
  .iter (fList tyN1) tyN1 vs sum_sq_step cap

def sum_sq_vals (vs : KTm) : KTm :=
  sum_sq_at (.mul (sum_vals vs) (sum_vals vs)) vs

-- Auxiliary fixed-bound iterators for bound-invariance proofs
private def sum_vals_at (b vs : KTm) : KTm :=
  .iter (fList tyN1) tyN1 vs sum_vals_step b

private def count_pos_at (b vs : KTm) : KTm :=
  .iter (fList tyN1) tyN1 vs count_pos_step b

-- Sanity checks on macro substitution commutation by rfl
private theorem _sum_vals_subst (sigma : Nat → KTm) (vs : KTm) :
    ktmSubst sigma (sum_vals vs) = sum_vals (ktmSubst sigma vs) := rfl

private theorem _count_pos_subst (sigma : Nat → KTm) (vs : KTm) :
    ktmSubst sigma (count_pos vs) = count_pos (ktmSubst sigma vs) := rfl

private theorem _sum_sq_at_subst (sigma : Nat → KTm) (cap vs : KTm) :
    ktmSubst sigma (sum_sq_at cap vs) = sum_sq_at (ktmSubst sigma cap) (ktmSubst sigma vs) := rfl

private theorem _sum_sq_vals_subst (sigma : Nat → KTm) (vs : KTm) :
    ktmSubst sigma (sum_sq_vals vs) = sum_sq_vals (ktmSubst sigma vs) := rfl

private theorem _sum_sq_vals_def (vs : KTm) :
    sum_sq_vals vs = sum_sq_at (.mul (sum_vals vs) (sum_vals vs)) vs := rfl

-- ============================================================================
-- Part 2: General KProof Combinators
-- ============================================================================

private def subRefl (sig : Ty) (tm : KTm) : KProof :=
  (mkSubReflOfTy sig tm).getD .topI

private def mkEqChain (sig : Ty) (start : KTm) : List KProof → KProof
  | []      => .eqI start
  | p :: ps => ps.foldl (mkEqTrans sig start) p

private def mkSuccCong (a : KTm) (pEq : KProof) : KProof :=
  mkCong tyN1 (ktmSucc (.var 0)) a pEq

private def mkNormCong (a : KTm) (pEq : KProof) : KProof :=
  mkCong tyN1 (.norm (.var 0)) a pEq

private def mkAddCongL (a b : KTm) (pEq : KProof) : KProof :=
  mkCong tyN1 (.add (.var 0) (ktmShift b)) a pEq

private def mkAddCongR (a b : KTm) (pEq : KProof) : KProof :=
  mkCong tyN1 (.add (ktmShift a) (.var 0)) b pEq

private def mkAddCong (a a' b : KTm) (pA pB : KProof) : KProof :=
  mkEqTrans tyN1 (.add a b) (mkAddCongL a b pA) (mkAddCongR a' b pB)

private def mkMulCongL (a b : KTm) (pEq : KProof) : KProof :=
  mkCong tyN1 (.mul (.var 0) (ktmShift b)) a pEq

private def mkMulCongR (a b : KTm) (pEq : KProof) : KProof :=
  mkCong tyN1 (.mul (ktmShift a) (.var 0)) b pEq

private def mkMulCong (a a' b : KTm) (pA pB : KProof) : KProof :=
  mkEqTrans tyN1 (.mul a b) (mkMulCongL a b pA) (mkMulCongR a' b pB)

private def mkLeTrans (a b c : KTm) (p1 p2 : KProof) : KProof :=
  .impE (.ax (.s5Trans a b c)) (.andI p1 p2)

private def mkLeChain (a : KTm) : List (KTm × KProof) → KProof
  | []            => subRefl tyN1 a
  | [(_, p)]      => p
  | (b, p) :: rest =>
      let rec go (cur : KTm) (acc : KProof) : List (KTm × KProof) → KProof
        | []              => acc
        | (nxt, pn) :: rs => go nxt (mkLeTrans a cur nxt acc pn) rs
      go b p rest

-- From pEq : a = b and pLe : b <= c, prove a <= c
private def mkEqLe (a c : KTm) (pEq pLe : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (.var 0) (ktmShift c)) (mkEqSym tyN1 a pEq) pLe

-- From pLe : a <= b and pEq : b = c, prove a <= c
private def mkLeEq (a : KTm) (pLe pEq : KProof) : KProof :=
  .eqE (.sub tyN1 tyN1 (ktmShift a) (.var 0)) pEq pLe

private def mkN1Cases (scrut : KTm) (motive : KFm) (pZero pSucc : KProof) : KProof :=
  (mkN1Ind scrut motive pZero (kproofShiftHyps 0 1 pSucc)).getD .topI

private def mkItem (e : KThmEntry) : EnvEntry :=
  ⟨e.ctx, e.goal, Footprint.muIPV⟩

-- ============================================================================
-- Part 3: Basic N1 Semiring Lemmas (Entries 0 .. 14)
-- ============================================================================

private def entryAddZeroR : KThmEntry :=
  let m := KTm.var 0
  let phi := KFm.eq tyN1 (.add (.var 0) ktmZeroN1) (.var 0)
  let pBase := KProof.ax (.n1AddZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc :=
    mkEqTrans tyN1 (.add (ktmSucc k) ktmZeroN1)
      (.ax (.n1AddSucc k ktmZeroN1))
      (mkSuccCong (.add k ktmZeroN1) (.hyp 0))
  { ctx := [tyN1], goal := kfmSubst0 m phi, budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

private def mod0 : List KThmEntry := []
private def env0 : List EnvEntry := []
private def lidAddZeroR : Nat := mod0.length
private def mod1 : List KThmEntry := mod0 ++ [entryAddZeroR]
private def env1 : List EnvEntry := env0 ++ [mkItem entryAddZeroR]
private theorem chk_addZeroR : checkEntry env0 entryAddZeroR = some (mkItem entryAddZeroR) := rfl

private def entryAddSuccR : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nS := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) (ktmSucc nS)) (ktmSucc (.add (.var 0) nS))
  let pBase :=
    mkEqTrans tyN1 (.add ktmZeroN1 (ktmSucc n))
      (.ax (.n1AddZero (ktmSucc n)))
      (mkSuccCong n (mkEqSym tyN1 (.add ktmZeroN1 n) (.ax (.n1AddZero n))))
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.add (ktmSucc k) (ktmSucc nS))
      [ .ax (.n1AddSucc k (ktmSucc nS))
      , mkSuccCong (.add k (ktmSucc nS)) (.hyp 0)
      , mkSuccCong (ktmSucc (.add k nS))
          (mkEqSym tyN1 (.add (ktmSucc k) nS) (.ax (.n1AddSucc k nS))) ]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m (ktmSucc n)) (ktmSucc (.add m n))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

private def lidAddSuccR : Nat := mod1.length
private def mod2 : List KThmEntry := mod1 ++ [entryAddSuccR]
private def env2 : List EnvEntry := env1 ++ [mkItem entryAddSuccR]
private theorem chk_addSuccR : checkEntry env1 entryAddSuccR = some (mkItem entryAddSuccR) := rfl

private def entryAddComm : KThmEntry :=
  let m := KTm.var 0
  let n := KTm.var 1
  let nS := KTm.var 2
  let phi := KFm.eq tyN1 (.add (.var 0) nS) (.add nS (.var 0))
  let pBase :=
    mkEqTrans tyN1 (.add ktmZeroN1 n)
      (.ax (.n1AddZero n))
      (mkEqSym tyN1 (.add n ktmZeroN1) (.lemma lidAddZeroR [n]))
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.add (ktmSucc k) nS)
      [ .ax (.n1AddSucc k nS)
      , mkSuccCong (.add k nS) (.hyp 0)
      , mkEqSym tyN1 (.add nS (ktmSucc k)) (.lemma lidAddSuccR [nS, k]) ]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.add m n) (.add n m)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

private def lidAddComm : Nat := mod2.length
private def mod3 : List KThmEntry := mod2 ++ [entryAddComm]
private def env3 : List EnvEntry := env2 ++ [mkItem entryAddComm]
private theorem chk_addComm : checkEntry env2 entryAddComm = some (mkItem entryAddComm) := rfl

private def entryAddAssoc : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  let yS := KTm.var 2
  let zS := KTm.var 3
  let phi := KFm.eq tyN1 (.add (.add (.var 0) yS) zS) (.add (.var 0) (.add yS zS))
  let pBase :=
    mkEqTrans tyN1 (.add (.add ktmZeroN1 y) z)
      (mkAddCongL (.add ktmZeroN1 y) z (.ax (.n1AddZero y)))
      (mkEqSym tyN1 (.add ktmZeroN1 (.add y z)) (.ax (.n1AddZero (.add y z))))
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.add (.add (ktmSucc k) yS) zS)
      [ mkAddCongL (.add (ktmSucc k) yS) zS (.ax (.n1AddSucc k yS))
      , .ax (.n1AddSucc (.add k yS) zS)
      , mkSuccCong (.add (.add k yS) zS) (.hyp 0)
      , mkEqSym tyN1 (.add (ktmSucc k) (.add yS zS)) (.ax (.n1AddSucc k (.add yS zS))) ]
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.add (.add x y) z) (.add x (.add y z))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind x phi pBase pSucc).getD .topI }

private def lidAddAssoc : Nat := mod3.length
private def mod4 : List KThmEntry := mod3 ++ [entryAddAssoc]
private def env4 : List EnvEntry := env3 ++ [mkItem entryAddAssoc]
private theorem chk_addAssoc : checkEntry env3 entryAddAssoc = some (mkItem entryAddAssoc) := rfl

private def entryAddLeftComm : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.add x (.add y z)) (.add y (.add x z))
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 (.add x (.add y z))
        [ mkEqSym tyN1 (.add (.add x y) z) (.lemma lidAddAssoc [x, y, z])
        , mkAddCongL (.add x y) z (.lemma lidAddComm [x, y])
        , .lemma lidAddAssoc [y, x, z] ] }

private def lidAddLeftComm : Nat := mod4.length
private def mod5 : List KThmEntry := mod4 ++ [entryAddLeftComm]
private def env5 : List EnvEntry := env4 ++ [mkItem entryAddLeftComm]
private theorem chk_addLeftComm : checkEntry env4 entryAddLeftComm = some (mkItem entryAddLeftComm) := rfl

private def entryMulZeroR : KThmEntry :=
  let x := KTm.var 0
  let phi := KFm.eq tyN1 (.mul (.var 0) ktmZeroN1) ktmZeroN1
  let pBase := KProof.ax (.n1MulZero ktmZeroN1)
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.mul (ktmSucc k) ktmZeroN1)
      [ .ax (.n1MulSucc k ktmZeroN1)
      , .ax (.n1AddZero (.mul k ktmZeroN1))
      , .hyp 0 ]
  { ctx := [tyN1], goal := kfmSubst0 x phi, budget := some Footprint.muIPV
  , proof := (mkN1Ind x phi pBase pSucc).getD .topI }

private def lidMulZeroR : Nat := mod5.length
private def mod6 : List KThmEntry := mod5 ++ [entryMulZeroR]
private def env6 : List EnvEntry := env5 ++ [mkItem entryMulZeroR]
private theorem chk_mulZeroR : checkEntry env5 entryMulZeroR = some (mkItem entryMulZeroR) := rfl

private def entryMulSuccR : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let yS := KTm.var 2
  let phi := KFm.eq tyN1 (.mul (.var 0) (ktmSucc yS)) (.add (.var 0) (.mul (.var 0) yS))
  let pBase :=
    mkEqChain tyN1 (.mul ktmZeroN1 (ktmSucc y))
      [ .ax (.n1MulZero (ktmSucc y))
      , mkEqSym tyN1 (.add ktmZeroN1 ktmZeroN1) (.ax (.n1AddZero ktmZeroN1))
      , mkAddCongR ktmZeroN1 ktmZeroN1 (mkEqSym tyN1 (.mul ktmZeroN1 y) (.ax (.n1MulZero y))) ]
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.mul (ktmSucc k) (ktmSucc yS))
      [ .ax (.n1MulSucc k (ktmSucc yS))
      , mkAddCongR (ktmSucc yS) (.mul k (ktmSucc yS)) (.hyp 0)
      , .ax (.n1AddSucc yS (.add k (.mul k yS)))
      , mkSuccCong (.add yS (.add k (.mul k yS))) (.lemma lidAddLeftComm [yS, k, .mul k yS])
      , mkSuccCong (.add k (.add yS (.mul k yS)))
          (mkAddCongR k (.add yS (.mul k yS))
            (mkEqSym tyN1 (.mul (ktmSucc k) yS) (.ax (.n1MulSucc k yS))))
      , mkEqSym tyN1 (.add (ktmSucc k) (.mul (ktmSucc k) yS))
          (.ax (.n1AddSucc k (.mul (ktmSucc k) yS))) ]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.mul x (ktmSucc y)) (.add x (.mul x y))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind x phi pBase pSucc).getD .topI }

private def lidMulSuccR : Nat := mod6.length
private def mod7 : List KThmEntry := mod6 ++ [entryMulSuccR]
private def env7 : List EnvEntry := env6 ++ [mkItem entryMulSuccR]
private theorem chk_mulSuccR : checkEntry env6 entryMulSuccR = some (mkItem entryMulSuccR) := rfl

private def entryMulComm : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let yS := KTm.var 2
  let phi := KFm.eq tyN1 (.mul (.var 0) yS) (.mul yS (.var 0))
  let pBase :=
    mkEqTrans tyN1 (.mul ktmZeroN1 y)
      (.ax (.n1MulZero y))
      (mkEqSym tyN1 (.mul y ktmZeroN1) (.lemma lidMulZeroR [y]))
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.mul (ktmSucc k) yS)
      [ .ax (.n1MulSucc k yS)
      , mkAddCongR yS (.mul k yS) (.hyp 0)
      , mkEqSym tyN1 (.mul yS (ktmSucc k)) (.lemma lidMulSuccR [yS, k]) ]
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1 (.mul x y) (.mul y x)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind x phi pBase pSucc).getD .topI }

private def lidMulComm : Nat := mod7.length
private def mod8 : List KThmEntry := mod7 ++ [entryMulComm]
private def env8 : List EnvEntry := env7 ++ [mkItem entryMulComm]
private theorem chk_mulComm : checkEntry env7 entryMulComm = some (mkItem entryMulComm) := rfl

private def entryMulAddR : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  let yS := KTm.var 2
  let zS := KTm.var 3
  let phi := KFm.eq tyN1 (.mul (.add (.var 0) yS) zS) (.add (.mul (.var 0) zS) (.mul yS zS))
  let pBase :=
    mkEqChain tyN1 (.mul (.add ktmZeroN1 y) z)
      [ mkMulCongL (.add ktmZeroN1 y) z (.ax (.n1AddZero y))
      , mkEqSym tyN1 (.add ktmZeroN1 (.mul y z)) (.ax (.n1AddZero (.mul y z)))
      , mkAddCongL ktmZeroN1 (.mul y z) (mkEqSym tyN1 (.mul ktmZeroN1 z) (.ax (.n1MulZero z))) ]
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.mul (.add (ktmSucc k) yS) zS)
      [ mkMulCongL (.add (ktmSucc k) yS) zS (.ax (.n1AddSucc k yS))
      , .ax (.n1MulSucc (.add k yS) zS)
      , mkAddCongR zS (.mul (.add k yS) zS) (.hyp 0)
      , mkEqSym tyN1 (.add (.add zS (.mul k zS)) (.mul yS zS))
          (.lemma lidAddAssoc [zS, .mul k zS, .mul yS zS])
      , mkAddCongL (.add zS (.mul k zS)) (.mul yS zS)
          (mkEqSym tyN1 (.mul (ktmSucc k) zS) (.ax (.n1MulSucc k zS))) ]
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind x phi pBase pSucc).getD .topI }

private def lidMulAddR : Nat := mod8.length
private def mod9 : List KThmEntry := mod8 ++ [entryMulAddR]
private def env9 : List EnvEntry := env8 ++ [mkItem entryMulAddR]
private theorem chk_mulAddR : checkEntry env8 entryMulAddR = some (mkItem entryMulAddR) := rfl

private def entryMulAddL : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 (.mul x (.add y z))
        [ .lemma lidMulComm [x, .add y z]
        , .lemma lidMulAddR [y, z, x]
        , mkAddCong (.mul y x) (.mul x y) (.mul z x)
            (.lemma lidMulComm [y, x])
            (.lemma lidMulComm [z, x]) ] }

private def lidMulAddL : Nat := mod9.length
private def mod10 : List KThmEntry := mod9 ++ [entryMulAddL]
private def env10 : List EnvEntry := env9 ++ [mkItem entryMulAddL]
private theorem chk_mulAddL : checkEntry env9 entryMulAddL = some (mkItem entryMulAddL) := rfl

private def entryMulAssoc : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  let yS := KTm.var 2
  let zS := KTm.var 3
  let phi := KFm.eq tyN1 (.mul (.mul (.var 0) yS) zS) (.mul (.var 0) (.mul yS zS))
  let pBase :=
    mkEqChain tyN1 (.mul (.mul ktmZeroN1 y) z)
      [ mkMulCongL (.mul ktmZeroN1 y) z (.ax (.n1MulZero y))
      , .ax (.n1MulZero z)
      , mkEqSym tyN1 (.mul ktmZeroN1 (.mul y z)) (.ax (.n1MulZero (.mul y z))) ]
  let k := KTm.var 0
  let pSucc :=
    mkEqChain tyN1 (.mul (.mul (ktmSucc k) yS) zS)
      [ mkMulCongL (.mul (ktmSucc k) yS) zS (.ax (.n1MulSucc k yS))
      , .lemma lidMulAddR [yS, .mul k yS, zS]
      , mkAddCongR (.mul yS zS) (.mul (.mul k yS) zS) (.hyp 0)
      , mkEqSym tyN1 (.mul (ktmSucc k) (.mul yS zS)) (.ax (.n1MulSucc k (.mul yS zS))) ]
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul (.mul x y) z) (.mul x (.mul y z))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind x phi pBase pSucc).getD .topI }

private def lidMulAssoc : Nat := mod10.length
private def mod11 : List KThmEntry := mod10 ++ [entryMulAssoc]
private def env11 : List EnvEntry := env10 ++ [mkItem entryMulAssoc]
private theorem chk_mulAssoc : checkEntry env10 entryMulAssoc = some (mkItem entryMulAssoc) := rfl

private def entryMulLeftComm : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul x (.mul y z)) (.mul y (.mul x z))
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 (.mul x (.mul y z))
        [ mkEqSym tyN1 (.mul (.mul x y) z) (.lemma lidMulAssoc [x, y, z])
        , mkMulCongL (.mul x y) z (.lemma lidMulComm [x, y])
        , .lemma lidMulAssoc [y, x, z] ] }

private def lidMulLeftComm : Nat := mod11.length
private def mod12 : List KThmEntry := mod11 ++ [entryMulLeftComm]
private def env12 : List EnvEntry := env11 ++ [mkItem entryMulLeftComm]
private theorem chk_mulLeftComm : checkEntry env11 entryMulLeftComm = some (mkItem entryMulLeftComm) := rfl

private def entryMulOneL : KThmEntry :=
  let x := KTm.var 0
  { ctx := [tyN1]
  , goal := .eq tyN1 (.mul (ktmNat 1) x) x
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 (.mul (ktmNat 1) x)
        [ .ax (.n1MulSucc ktmZeroN1 x)
        , mkAddCongR x (.mul ktmZeroN1 x) (.ax (.n1MulZero x))
        , .lemma lidAddZeroR [x] ] }

private def lidMulOneL : Nat := mod12.length
private def mod13 : List KThmEntry := mod12 ++ [entryMulOneL]
private def env13 : List EnvEntry := env12 ++ [mkItem entryMulOneL]
private theorem chk_mulOneL : checkEntry env12 entryMulOneL = some (mkItem entryMulOneL) := rfl

private def entryAtomNorm : KThmEntry :=
  let x := KTm.var 0
  { ctx := [tyN1]
  , goal := .eq tyN1 x (.add (.mul x (ktmNat 1)) ktmZeroN1)
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 x
        [ mkEqSym tyN1 (.mul (ktmNat 1) x) (.lemma lidMulOneL [x])
        , .lemma lidMulComm [ktmNat 1, x]
        , mkEqSym tyN1 (.add (.mul x (ktmNat 1)) ktmZeroN1)
            (.lemma lidAddZeroR [.mul x (ktmNat 1)]) ] }

private def lidAtomNorm : Nat := mod13.length
private def mod14 : List KThmEntry := mod13 ++ [entryAtomNorm]
private def env14 : List EnvEntry := env13 ++ [mkItem entryAtomNorm]
private theorem chk_atomNorm : checkEntry env13 entryAtomNorm = some (mkItem entryAtomNorm) := rfl

private def entrySuccEqOneAdd : KThmEntry :=
  let x := KTm.var 0
  { ctx := [tyN1]
  , goal := .eq tyN1 (ktmSucc x) (.add (ktmNat 1) x)
  , budget := some Footprint.muIPV
  , proof :=
      mkEqSym tyN1 (.add (ktmNat 1) x)
        (mkEqTrans tyN1 (.add (ktmNat 1) x)
          (.ax (.n1AddSucc ktmZeroN1 x))
          (mkSuccCong (.add ktmZeroN1 x) (.ax (.n1AddZero x)))) }

private def lidSuccEqOneAdd : Nat := mod14.length
private def mod15 : List KThmEntry := mod14 ++ [entrySuccEqOneAdd]
private def env15 : List EnvEntry := env14 ++ [mkItem entrySuccEqOneAdd]
private theorem chk_succEqOneAdd : checkEntry env14 entrySuccEqOneAdd = some (mkItem entrySuccEqOneAdd) := rfl

-- ============================================================================
-- Part 4: Proof-Producing Commutative Semiring Normalizer on N1
-- ============================================================================

private inductive RExpr where
  | zero : RExpr
  | one  : RExpr
  | atom : Nat → RExpr
  | succ : RExpr → RExpr
  | add  : RExpr → RExpr → RExpr
  | mul  : RExpr → RExpr → RExpr

private def atomTm (atoms : List KTm) (i : Nat) : KTm :=
  atoms.getD i ktmZeroN1

private def evalRExpr (atoms : List KTm) : RExpr → KTm
  | .zero    => ktmZeroN1
  | .one     => ktmNat 1
  | .atom i  => atomTm atoms i
  | .succ e  => ktmSucc (evalRExpr atoms e)
  | .add a b => .add (evalRExpr atoms a) (evalRExpr atoms b)
  | .mul a b => .mul (evalRExpr atoms a) (evalRExpr atoms b)

private def monoTm (atoms : List KTm) : List Nat → KTm
  | []     => ktmNat 1
  | i :: m => .mul (atomTm atoms i) (monoTm atoms m)

private def polyTm (atoms : List KTm) : List (List Nat) → KTm
  | []     => ktmZeroN1
  | m :: p => .add (monoTm atoms m) (polyTm atoms p)

private def insertNat (i : Nat) : List Nat → List Nat
  | []      => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertNat i js

private def monoLe : List Nat → List Nat → Bool
  | [], _            => true
  | _ :: _, []       => false
  | i :: is, j :: js => if i == j then monoLe is js else decide (i ≤ j)

private def insertMono (m : List Nat) : List (List Nat) → List (List Nat)
  | []       => [m]
  | m2 :: ms => if monoLe m m2 then m :: m2 :: ms else m2 :: insertMono m ms

private def mergeMono : List Nat → List Nat → List Nat
  | [], m2     => m2
  | i :: m1, m2 => insertNat i (mergeMono m1 m2)

private def mergePoly : List (List Nat) → List (List Nat) → List (List Nat)
  | [], p2     => p2
  | m :: p1, p2 => insertMono m (mergePoly p1 p2)

private def mulMP (m : List Nat) : List (List Nat) → List (List Nat)
  | []       => []
  | m2 :: p' => insertMono (mergeMono m m2) (mulMP m p')

private def mulPP : List (List Nat) → List (List Nat) → List (List Nat)
  | [], _       => []
  | m :: p1, p2 => mergePoly (mulMP m p2) (mulPP p1 p2)

private def mulAtomMono (atoms : List KTm) (i : Nat) : List Nat → KProof
  | [] => .eqI (.mul (atomTm atoms i) (ktmNat 1))
  | j :: js =>
      if i ≤ j then
        .eqI (.mul (atomTm atoms i) (monoTm atoms (j :: js)))
      else
        let ai := atomTm atoms i
        let aj := atomTm atoms j
        let mjs := monoTm atoms js
        mkEqTrans tyN1 (.mul ai (.mul aj mjs))
          (.lemma lidMulLeftComm [ai, aj, mjs])
          (mkMulCongR aj (.mul ai mjs) (mulAtomMono atoms i js))

private def mulMonos (atoms : List KTm) : List Nat → List Nat → KProof
  | [], m2 => .lemma lidMulOneL [monoTm atoms m2]
  | i :: m1, m2 =>
      let ai := atomTm atoms i
      let tm1 := monoTm atoms m1
      let tm2 := monoTm atoms m2
      mkEqChain tyN1 (.mul (.mul ai tm1) tm2)
        [ .lemma lidMulAssoc [ai, tm1, tm2]
        , mkMulCongR ai (.mul tm1 tm2) (mulMonos atoms m1 m2)
        , mulAtomMono atoms i (mergeMono m1 m2) ]

private def insertMonoPoly (atoms : List KTm) (m : List Nat) : List (List Nat) → KProof
  | [] => .eqI (.add (monoTm atoms m) ktmZeroN1)
  | m2 :: ms =>
      if monoLe m m2 then
        .eqI (.add (monoTm atoms m) (polyTm atoms (m2 :: ms)))
      else
        let tm := monoTm atoms m
        let tm2 := monoTm atoms m2
        let pms := polyTm atoms ms
        mkEqTrans tyN1 (.add tm (.add tm2 pms))
          (.lemma lidAddLeftComm [tm, tm2, pms])
          (mkAddCongR tm2 (.add tm pms) (insertMonoPoly atoms m ms))

private def addPolys (atoms : List KTm) : List (List Nat) → List (List Nat) → KProof
  | [], p2 => .ax (.n1AddZero (polyTm atoms p2))
  | m :: p1, p2 =>
      let tm := monoTm atoms m
      let tp1 := polyTm atoms p1
      let tp2 := polyTm atoms p2
      mkEqChain tyN1 (.add (.add tm tp1) tp2)
        [ .lemma lidAddAssoc [tm, tp1, tp2]
        , mkAddCongR tm (.add tp1 tp2) (addPolys atoms p1 p2)
        , insertMonoPoly atoms m (mergePoly p1 p2) ]

private def mulMonoPoly (atoms : List KTm) (m : List Nat) : List (List Nat) → KProof
  | [] => .lemma lidMulZeroR [monoTm atoms m]
  | m2 :: p' =>
      let tm := monoTm atoms m
      let tm2 := monoTm atoms m2
      let tp' := polyTm atoms p'
      mkEqChain tyN1 (.mul tm (.add tm2 tp'))
        [ .lemma lidMulAddL [tm, tm2, tp']
        , mkAddCong (.mul tm tm2) (monoTm atoms (mergeMono m m2)) (.mul tm tp')
            (mulMonos atoms m m2)
            (mulMonoPoly atoms m p')
        , insertMonoPoly atoms (mergeMono m m2) (mulMP m p') ]

private def mulPolys (atoms : List KTm) : List (List Nat) → List (List Nat) → KProof
  | [], p2 => .ax (.n1MulZero (polyTm atoms p2))
  | m :: p1, p2 =>
      let tm := monoTm atoms m
      let tp1 := polyTm atoms p1
      let tp2 := polyTm atoms p2
      mkEqChain tyN1 (.mul (.add tm tp1) tp2)
        [ .lemma lidMulAddR [tm, tp1, tp2]
        , mkAddCong (.mul tm tp2) (polyTm atoms (mulMP m p2)) (.mul tp1 tp2)
            (mulMonoPoly atoms m p2)
            (mulPolys atoms p1 p2)
        , addPolys atoms (mulMP m p2) (mulPP p1 p2) ]

private def normRExpr (atoms : List KTm) : RExpr → List (List Nat) × KProof
  | .zero => ([], .eqI ktmZeroN1)
  | .one =>
      ([[]], mkEqSym tyN1 (.add (ktmNat 1) ktmZeroN1) (.lemma lidAddZeroR [ktmNat 1]))
  | .atom i =>
      ([[i]], .lemma lidAtomNorm [atomTm atoms i])
  | .succ e =>
      let t := evalRExpr atoms e
      let (pe, prfE) := normRExpr atoms e
      let p1 := KProof.lemma lidSuccEqOneAdd [t]
      let pOne := mkEqSym tyN1 (.add (ktmNat 1) ktmZeroN1) (.lemma lidAddZeroR [ktmNat 1])
      let p2 := mkAddCong (ktmNat 1) (polyTm atoms [[]]) t pOne prfE
      let p3 := addPolys atoms [[]] pe
      (mergePoly [[]] pe, mkEqChain tyN1 (ktmSucc t) [p1, p2, p3])
  | .add a b =>
      let ta := evalRExpr atoms a
      let tb := evalRExpr atoms b
      let (pa, prfA) := normRExpr atoms a
      let (pb, prfB) := normRExpr atoms b
      let p1 := mkAddCong ta (polyTm atoms pa) tb prfA prfB
      let p2 := addPolys atoms pa pb
      (mergePoly pa pb, mkEqTrans tyN1 (.add ta tb) p1 p2)
  | .mul a b =>
      let ta := evalRExpr atoms a
      let tb := evalRExpr atoms b
      let (pa, prfA) := normRExpr atoms a
      let (pb, prfB) := normRExpr atoms b
      let p1 := mkMulCong ta (polyTm atoms pa) tb prfA prfB
      let p2 := mulPolys atoms pa pb
      (mulPP pa pb, mkEqTrans tyN1 (.mul ta tb) p1 p2)

private def mkRingEq (atoms : List KTm) (lhs rhs : RExpr) : KProof :=
  let (_, prf1) := normRExpr atoms lhs
  let (_, prf2) := normRExpr atoms rhs
  mkEqTrans tyN1 (evalRExpr atoms lhs) prf1 (mkEqSym tyN1 (evalRExpr atoms rhs) prf2)

-- ============================================================================
-- Part 5: N1 Order, Factored Ring Lemmas, Trichotomy, Cancellation, Norms
-- ============================================================================

private def entryLeSucc : KThmEntry :=
  let x := KTm.var 0
  let s3r := KProof.ax (.s3R .one x x)
  let xSubInr := KProof.impE (.andE2 s3r) (.orI2 .bot (subRefl tyN1 x))
  let s4 := KProof.ax (.s4 fN1 x (.inr .one tyN1 x))
  let prf := KProof.impE (.andE2 s4) (.orI2 (.eq tyN1 x (ktmSucc x)) xSubInr)
  { ctx := [tyN1], goal := .sub tyN1 tyN1 x (ktmSucc x), budget := some Footprint.muIPV, proof := prf }

private def lidLeSucc : Nat := mod15.length
private def mod16 : List KThmEntry := mod15 ++ [entryLeSucc]
private def env16 : List EnvEntry := env15 ++ [mkItem entryLeSucc]
private theorem chk_leSucc : checkEntry env15 entryLeSucc = some (mkItem entryLeSucc) := rfl

private def entryLeZero : KThmEntry :=
  let n := KTm.var 0
  let phi := KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)
  let pBase := subRefl tyN1 ktmZeroN1
  let k := KTm.var 0
  let pSucc := mkLeTrans ktmZeroN1 k (ktmSucc k) (.hyp 0) (.lemma lidLeSucc [k])
  { ctx := [tyN1], goal := phi, budget := some Footprint.muIPV
  , proof := (mkN1Ind n phi pBase pSucc).getD .topI }

private def lidLeZero : Nat := mod16.length
private def mod17 : List KThmEntry := mod16 ++ [entryLeZero]
private def env17 : List EnvEntry := env16 ++ [mkItem entryLeZero]
private theorem chk_leZero : checkEntry env16 entryLeZero = some (mkItem entryLeZero) := rfl

private def entrySuccLeMono : KThmEntry :=
  let phi := KFm.imp (.sub tyN1 tyN1 (.var 1) (.var 0))
                     (.sub tyN1 tyN1 (ktmSucc (.var 1)) (ktmSucc (.var 0)))
  let pBase : KProof :=
    let m0 := KTm.var 0
    let s4 := KProof.ax (.s4 fN1 m0 (.inl .one tyN1 .unit))
    let hOr := KProof.impE (.andE1 s4) (.hyp 0)
    let eqCase := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc ktmZeroN1))
      (mkEqSym tyN1 m0 (.hyp 0)) (subRefl tyN1 (ktmSucc ktmZeroN1))
    let goalBase := KFm.sub tyN1 tyN1 (ktmSucc m0) (ktmSucc ktmZeroN1)
    let hOr2 := KProof.impE (.andE1 (.ax (.s3L tyN1 m0 .unit))) (.hyp 0)
    let br1 := KProof.botE goalBase (.hyp 0)
    let br2 := KProof.botE goalBase (KProof.impE (.andE1 (.ax (.s1 m0))) (.hyp 0))
    .impI (.sub tyN1 tyN1 m0 ktmZeroN1) (.orE hOr eqCase (.orE hOr2 br1 br2))
  let pSucc : KProof :=
    let k := KTm.var 0
    let mS := KTm.var 1
    let goalS := KFm.sub tyN1 tyN1 (ktmSucc mS) (ktmSucc (ktmSucc k))
    let s4 := KProof.ax (.s4 fN1 mS (.inr .one tyN1 k))
    let hOr := KProof.impE (.andE1 s4) (.hyp 0)
    let brEq := KProof.eqE (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (ktmSucc (ktmShift k))))
      (mkEqSym tyN1 mS (.hyp 0)) (subRefl tyN1 (ktmSucc (ktmSucc k)))
    let hOr2 := KProof.impE (.andE1 (.ax (.s3R .one mS k))) (.hyp 0)
    let brBot := KProof.botE goalS (.hyp 0)
    let brSub := mkLeTrans (ktmSucc mS) (ktmSucc k) (ktmSucc (ktmSucc k))
      (.impE (.hyp 3) (.hyp 0))
      (.lemma lidLeSucc [ktmSucc k])
    .impI (.sub tyN1 tyN1 mS (ktmSucc k)) (.orE hOr brEq (.orE hOr2 brBot brSub))
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.var 0) (.var 1)) (.sub tyN1 tyN1 (ktmSucc (.var 0)) (ktmSucc (.var 1)))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind (.var 1) phi pBase pSucc).getD .topI }

private def lidSuccLeMono : Nat := mod17.length
private def mod18 : List KThmEntry := mod17 ++ [entrySuccLeMono]
private def env18 : List EnvEntry := env17 ++ [mkItem entrySuccLeMono]
private theorem chk_succLeMono : checkEntry env17 entrySuccLeMono = some (mkItem entrySuccLeMono) := rfl

private def entryAddLeSelfL : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  let phi := KFm.sub tyN1 tyN1 (.var 1) (.add (.var 1) (.var 0))
  let pBase :=
    mkLeEq x (subRefl tyN1 x)
      (mkEqSym tyN1 (.add x ktmZeroN1) (.lemma lidAddZeroR [x]))
  let k := KTm.var 0
  let xS := KTm.var 1
  let pSucc :=
    mkLeEq xS
      (mkLeTrans xS (.add xS k) (ktmSucc (.add xS k))
        (.hyp 0)
        (.lemma lidLeSucc [.add xS k]))
      (mkEqSym tyN1 (.add xS (ktmSucc k)) (.lemma lidAddSuccR [xS, k]))
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 x (.add x y)
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind y phi pBase pSucc).getD .topI }

private def lidAddLeSelfL : Nat := mod18.length
private def mod19 : List KThmEntry := mod18 ++ [entryAddLeSelfL]
private def env19 : List EnvEntry := env18 ++ [mkItem entryAddLeSelfL]
private theorem chk_addLeSelfL : checkEntry env18 entryAddLeSelfL = some (mkItem entryAddLeSelfL) := rfl

private def mkRingLeExtra (atoms : List KTm) (lhs rhs extra : RExpr) : KProof :=
  let tL := evalRExpr atoms lhs
  let tE := evalRExpr atoms extra
  mkLeEq tL (.lemma lidAddLeSelfL [tL, tE]) (mkRingEq atoms (.add lhs extra) rhs)

private def entryAddLeSelfR : KThmEntry :=
  let x := KTm.var 0
  let y := KTm.var 1
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 y (.add x y)
  , budget := some Footprint.muIPV
  , proof := mkLeEq y (.lemma lidAddLeSelfL [y, x]) (.lemma lidAddComm [y, x]) }

private def lidAddLeSelfR : Nat := mod19.length
private def mod19b : List KThmEntry := mod19 ++ [entryAddLeSelfR]
private def env19b : List EnvEntry := env19 ++ [mkItem entryAddLeSelfR]
private theorem chk_addLeSelfR : checkEntry env19 entryAddLeSelfR = some (mkItem entryAddLeSelfR) := rfl

-- Factored pure-variable ring lemmas (keep proof terms tiny and avoid redundant reduction!)
private def entryRingCancelSucc : KThmEntry :=
  let k := KTm.var 0
  let y := KTm.var 1
  let e := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1
      (ktmSucc (.add (.mul (ktmSucc k) y) (.add e (.mul k (ktmSucc e)))))
      (.mul (ktmSucc k) (.add y (ktmSucc e)))
  , budget := some Footprint.muIPV
  , proof := mkRingEq [k, y, e]
      (.succ (.add (.mul (.succ (.atom 0)) (.atom 1)) (.add (.atom 2) (.mul (.atom 0) (.succ (.atom 2))))))
      (.mul (.succ (.atom 0)) (.add (.atom 1) (.succ (.atom 2)))) }

private def lidRingCancelSucc : Nat := mod19b.length
private def mod19c : List KThmEntry := mod19b ++ [entryRingCancelSucc]
private def env19c : List EnvEntry := env19b ++ [mkItem entryRingCancelSucc]
private theorem chk_ringCancelSucc : checkEntry env19b entryRingCancelSucc = some (mkItem entryRingCancelSucc) := rfl

private def entryRingSqLeAddSq : KThmEntry :=
  let h := KTm.var 0
  let s := KTm.var 1
  let eh := RExpr.atom 0
  let es := RExpr.atom 1
  let ehs := RExpr.add eh es
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 (.mul s s) (.mul (.add h s) (.add h s))
  , budget := some Footprint.muIPV
  , proof := mkRingLeExtra [h, s] (.mul es es) (.mul ehs ehs)
      (.add (.mul eh eh) (.add (.mul eh es) (.mul eh es))) }

private def lidRingSqLeAddSq : Nat := mod19c.length
private def mod19d : List KThmEntry := mod19c ++ [entryRingSqLeAddSq]
private def env19d : List EnvEntry := env19c ++ [mkItem entryRingSqLeAddSq]
private theorem chk_ringSqLeAddSq : checkEntry env19c entryRingSqLeAddSq = some (mkItem entryRingSqLeAddSq) := rfl

private def entryRingSqAddSqLeAddSq : KThmEntry :=
  let h := KTm.var 0
  let s := KTm.var 1
  let eh := RExpr.atom 0
  let es := RExpr.atom 1
  let ehs := RExpr.add eh es
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 (.add (.mul h h) (.mul s s)) (.mul (.add h s) (.add h s))
  , budget := some Footprint.muIPV
  , proof := mkRingLeExtra [h, s] (.add (.mul eh eh) (.mul es es)) (.mul ehs ehs)
      (.add (.mul eh es) (.mul eh es)) }

private def lidRingSqAddSqLeAddSq : Nat := mod19d.length
private def mod19e : List KThmEntry := mod19d ++ [entryRingSqAddSqLeAddSq]
private def env19e : List EnvEntry := env19d ++ [mkItem entryRingSqAddSqLeAddSq]
private theorem chk_ringSqAddSqLeAddSq : checkEntry env19d entryRingSqAddSqLeAddSq = some (mkItem entryRingSqAddSqLeAddSq) := rfl

private def entryRingCrossL : KThmEntry :=
  let h := KTm.var 0
  let v := KTm.var 1
  let s := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1
      (.add (.mul h (.add v s)) (.mul h (.add v s)))
      (.add (.add (.mul h v) (.mul h v)) (.add (.mul h s) (.mul h s)))
  , budget := some Footprint.muIPV
  , proof := mkRingEq [h, v, s]
      (.add (.mul (.atom 0) (.add (.atom 1) (.atom 2))) (.mul (.atom 0) (.add (.atom 1) (.atom 2))))
      (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
            (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 0) (.atom 2)))) }

private def lidRingCrossL : Nat := mod19e.length
private def mod19f : List KThmEntry := mod19e ++ [entryRingCrossL]
private def env19f : List EnvEntry := env19e ++ [mkItem entryRingCrossL]
private theorem chk_ringCrossL : checkEntry env19e entryRingCrossL = some (mkItem entryRingCrossL) := rfl

private def entryRingCrossR : KThmEntry :=
  let h2 := KTm.var 0
  let v2 := KTm.var 1
  let c := KTm.var 2
  let q := KTm.var 3
  { ctx := [tyN1, tyN1, tyN1, tyN1]
  , goal := .eq tyN1
      (.add (.add h2 v2) (.add (.mul c h2) q))
      (.add (.mul (ktmSucc c) h2) (.add v2 q))
  , budget := some Footprint.muIPV
  , proof := mkRingEq [h2, v2, c, q]
      (.add (.add (.atom 0) (.atom 1)) (.add (.mul (.atom 2) (.atom 0)) (.atom 3)))
      (.add (.mul (.succ (.atom 2)) (.atom 0)) (.add (.atom 1) (.atom 3))) }

private def lidRingCrossR : Nat := mod19f.length
private def mod19g : List KThmEntry := mod19f ++ [entryRingCrossR]
private def env19g : List EnvEntry := env19f ++ [mkItem entryRingCrossR]
private theorem chk_ringCrossR : checkEntry env19f entryRingCrossR = some (mkItem entryRingCrossR) := rfl

private def entryRingPZL : KThmEntry :=
  let h := KTm.var 0
  let s := KTm.var 1
  { ctx := [tyN1, tyN1]
  , goal := .eq tyN1
      (.mul (.add h s) (.add h s))
      (.add (.add (.mul h h) (.add (.mul h s) (.mul h s))) (.mul s s))
  , budget := some Footprint.muIPV
  , proof := mkRingEq [h, s]
      (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
      (.add (.add (.mul (.atom 0) (.atom 0))
                  (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))))
            (.mul (.atom 1) (.atom 1))) }

private def lidRingPZL : Nat := mod19g.length
private def mod19h : List KThmEntry := mod19g ++ [entryRingPZL]
private def env19h : List EnvEntry := env19g ++ [mkItem entryRingPZL]
private theorem chk_ringPZL : checkEntry env19g entryRingPZL = some (mkItem entryRingPZL) := rfl

private def entryRingPZR : KThmEntry :=
  let h2 := KTm.var 0
  let c := KTm.var 1
  let q := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1
      (.add (.add h2 (.add (.mul c h2) q)) (.mul c q))
      (.mul (ktmSucc c) (.add h2 q))
  , budget := some Footprint.muIPV
  , proof := mkRingEq [h2, c, q]
      (.add (.add (.atom 0) (.add (.mul (.atom 1) (.atom 0)) (.atom 2))) (.mul (.atom 1) (.atom 2)))
      (.mul (.succ (.atom 1)) (.add (.atom 0) (.atom 2))) }

private def lidRingPZR : Nat := mod19h.length
private def mod19i : List KThmEntry := mod19h ++ [entryRingPZR]
private def env19i : List EnvEntry := env19h ++ [mkItem entryRingPZR]
private theorem chk_ringPZR : checkEntry env19h entryRingPZR = some (mkItem entryRingPZR) := rfl

private def entryRingMulSwap : KThmEntry :=
  let cnt := KTm.var 0
  let c := KTm.var 1
  let s := KTm.var 2
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .eq tyN1 (.mul cnt (.mul c s)) (.mul s (.mul c cnt))
  , budget := some Footprint.muIPV
  , proof := mkRingEq [cnt, c, s]
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
      (.mul (.atom 2) (.mul (.atom 1) (.atom 0))) }

private def lidRingMulSwap : Nat := mod19i.length
private def mod19j : List KThmEntry := mod19i ++ [entryRingMulSwap]
private def env19j : List EnvEntry := env19i ++ [mkItem entryRingMulSwap]
private theorem chk_ringMulSwap : checkEntry env19i entryRingMulSwap = some (mkItem entryRingMulSwap) := rfl

private def entryAddLeMonoR : KThmEntry :=
  -- [x, y, z]: x <= y -> z + x <= z + y
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  let x1 := KTm.var 1
  let y1 := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 x1 y1) (.sub tyN1 tyN1 (.add (.var 0) x1) (.add (.var 0) y1))
  let pBase :=
    KProof.impI (.sub tyN1 tyN1 x y)
      (mkEqLe (.add ktmZeroN1 x) (.add ktmZeroN1 y)
        (.ax (.n1AddZero x))
        (mkLeEq x (.hyp 0) (mkEqSym tyN1 (.add ktmZeroN1 y) (.ax (.n1AddZero y)))))
  let k := KTm.var 0
  let pSucc :=
    KProof.impI (.sub tyN1 tyN1 x1 y1)
      (mkEqLe (.add (ktmSucc k) x1) (.add (ktmSucc k) y1)
        (.ax (.n1AddSucc k x1))
        (mkLeEq (ktmSucc (.add k x1))
          (.impE (.lemma lidSuccLeMono [.add k x1, .add k y1]) (.impE (.hyp 1) (.hyp 0)))
          (mkEqSym tyN1 (.add (ktmSucc k) y1) (.ax (.n1AddSucc k y1)))))
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 x y) (.sub tyN1 tyN1 (.add z x) (.add z y))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind z phi pBase pSucc).getD .topI }

private def lidAddLeMonoR : Nat := mod19j.length
private def mod20 : List KThmEntry := mod19j ++ [entryAddLeMonoR]
private def env20 : List EnvEntry := env19j ++ [mkItem entryAddLeMonoR]
private theorem chk_addLeMonoR : checkEntry env19j entryAddLeMonoR = some (mkItem entryAddLeMonoR) := rfl

private def entryAddLeMono : KThmEntry :=
  -- [a, b, c, d]: (a <= b /\ c <= d) -> a + c <= b + d
  let a := KTm.var 0
  let b := KTm.var 1
  let c := KTm.var 2
  let d := KTm.var 3
  let p1 := KProof.impE (.lemma lidAddLeMonoR [c, d, a]) (.andE2 (.hyp 0))
  let p2 := mkLeEq (.add a c) p1 (.lemma lidAddComm [a, d])
  let p3 := KProof.impE (.lemma lidAddLeMonoR [a, b, d]) (.andE1 (.hyp 0))
  let p4 := mkLeEq (.add d a) p3 (.lemma lidAddComm [d, b])
  { ctx := [tyN1, tyN1, tyN1, tyN1]
  , goal := .imp (.and (.sub tyN1 tyN1 a b) (.sub tyN1 tyN1 c d)) (.sub tyN1 tyN1 (.add a c) (.add b d))
  , budget := some Footprint.muIPV
  , proof := .impI (.and (.sub tyN1 tyN1 a b) (.sub tyN1 tyN1 c d)) (mkLeTrans (.add a c) (.add d a) (.add b d) p2 p4) }

private def lidAddLeMono : Nat := mod20.length
private def mod21 : List KThmEntry := mod20 ++ [entryAddLeMono]
private def env21 : List EnvEntry := env20 ++ [mkItem entryAddLeMono]
private theorem chk_addLeMono : checkEntry env20 entryAddLeMono = some (mkItem entryAddLeMono) := rfl

private def mkAddLe (a b c d : KTm) (pAB pCD : KProof) : KProof :=
  .impE (.lemma lidAddLeMono [a, b, c, d]) (.andI pAB pCD)

private def entryMulLeMonoR : KThmEntry :=
  -- [x, y, z]: x <= y -> z * x <= z * y
  let x := KTm.var 0
  let y := KTm.var 1
  let z := KTm.var 2
  let x1 := KTm.var 1
  let y1 := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 x1 y1) (.sub tyN1 tyN1 (.mul (.var 0) x1) (.mul (.var 0) y1))
  let pBase :=
    KProof.impI (.sub tyN1 tyN1 x y)
      (mkEqLe (.mul ktmZeroN1 x) (.mul ktmZeroN1 y)
        (.ax (.n1MulZero x))
        (mkLeEq ktmZeroN1 (subRefl tyN1 ktmZeroN1)
          (mkEqSym tyN1 (.mul ktmZeroN1 y) (.ax (.n1MulZero y)))))
  let k := KTm.var 0
  let pSucc :=
    KProof.impI (.sub tyN1 tyN1 x1 y1)
      (mkEqLe (.mul (ktmSucc k) x1) (.mul (ktmSucc k) y1)
        (.ax (.n1MulSucc k x1))
        (mkLeEq (.add x1 (.mul k x1))
          (mkAddLe x1 y1 (.mul k x1) (.mul k y1) (.hyp 0) (.impE (.hyp 1) (.hyp 0)))
          (mkEqSym tyN1 (.mul (ktmSucc k) y1) (.ax (.n1MulSucc k y1)))))
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 x y) (.sub tyN1 tyN1 (.mul z x) (.mul z y))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind z phi pBase pSucc).getD .topI }

private def lidMulLeMonoR : Nat := mod21.length
private def mod22 : List KThmEntry := mod21 ++ [entryMulLeMonoR]
private def env22 : List EnvEntry := env21 ++ [mkItem entryMulLeMonoR]
private theorem chk_mulLeMonoR : checkEntry env21 entryMulLeMonoR = some (mkItem entryMulLeMonoR) := rfl

-- Trichotomy with additive witness: (exists d <= b, a + d = b) \/ (exists d <= a, b + d = a)
private def diffFm (x y : KTm) : KFm :=
  kfmBExistsSub tyN1 tyN1 y (.eq tyN1 (.add (ktmShift x) (.var 0)) (ktmShift y))

private def mkDiffWitness (x y w : KTm) (pLe pEq : KProof) : KProof :=
  let body := KFm.and (.sub tyN1 tyN1 (.var 0) (ktmShift y)) (.eq tyN1 (.add (ktmShift x) (.var 0)) (ktmShift y))
  .existsI tyN1 body w (.andI pLe pEq)

private def trichGoal (x y : KTm) : KFm :=
  .or (diffFm x y) (diffFm y x)

private def entryTrichotomyDiff : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let phi := trichGoal (.var 0) (.var 2)
  let pBase :=
    KProof.orI1
      (mkDiffWitness ktmZeroN1 b b (subRefl tyN1 b) (.ax (.n1AddZero b)))
      (diffFm b ktmZeroN1)
  let pSucc : KProof :=
    let k := KTm.var 0
    let bS := KTm.var 2
    let goalS := trichGoal (ktmSucc k) bS
    let brRight : KProof :=
      let d := KTm.var 0
      let k1 := KTm.var 1
      let b1 := KTm.var 3
      let pLe := KProof.impE (.lemma lidSuccLeMono [d, k1]) (.andE1 (.hyp 0))
      let pEq := mkEqTrans tyN1 (.add b1 (ktmSucc d))
        (.lemma lidAddSuccR [b1, d])
        (mkSuccCong (.add b1 d) (.andE2 (.hyp 0)))
      let bodyR := KProof.orI2 (diffFm (ktmSucc k1) b1) (mkDiffWitness b1 (ktmSucc k1) (ktmSucc d) pLe pEq)
      .existsE goalS (.hyp 0) bodyR
    let brLeft : KProof :=
      let d := KTm.var 0
      let k1 := KTm.var 1
      let b1 := KTm.var 3
      let motiveD : KFm :=
        let v := KTm.var 0
        let k2 := KTm.var 2
        let b2 := KTm.var 4
        .imp (.and (.sub tyN1 tyN1 v b2) (.eq tyN1 (.add k2 v) b2)) (trichGoal (ktmSucc k2) b2)
      let pZeroD : KProof :=
        let hypTy := KFm.and (.sub tyN1 tyN1 ktmZeroN1 b1) (.eq tyN1 (.add k1 ktmZeroN1) b1)
        let bEqK := mkEqTrans tyN1 b1
          (mkEqSym tyN1 (.add k1 ktmZeroN1) (.andE2 (.hyp 0)))
          (.lemma lidAddZeroR [k1])
        let pLe := KProof.impE (.lemma lidSuccLeMono [ktmZeroN1, k1]) (.lemma lidLeZero [k1])
        let pEq := mkEqChain tyN1 (.add b1 (ktmNat 1))
          [ mkAddCongL b1 (ktmNat 1) bEqK
          , .lemma lidAddSuccR [k1, ktmZeroN1]
          , mkSuccCong (.add k1 ktmZeroN1) (.lemma lidAddZeroR [k1]) ]
        .impI hypTy (.orI2 (diffFm (ktmSucc k1) b1) (mkDiffWitness b1 (ktmSucc k1) (ktmNat 1) pLe pEq))
      let pSuccD : KProof :=
        let e := KTm.var 0
        let k2 := KTm.var 2
        let b2 := KTm.var 4
        let hypTy := KFm.and (.sub tyN1 tyN1 (ktmSucc e) b2) (.eq tyN1 (.add k2 (ktmSucc e)) b2)
        let pLe := mkLeTrans e (ktmSucc e) b2 (.lemma lidLeSucc [e]) (.andE1 (.hyp 0))
        let pEq := mkEqChain tyN1 (.add (ktmSucc k2) e)
          [ .ax (.n1AddSucc k2 e)
          , mkEqSym tyN1 (.add k2 (ktmSucc e)) (.lemma lidAddSuccR [k2, e])
          , .andE2 (.hyp 0) ]
        .impI hypTy (.orI1 (mkDiffWitness (ktmSucc k2) b2 e pLe pEq) (diffFm b2 (ktmSucc k2)))
      let bodyL := KProof.impE (mkN1Cases d motiveD pZeroD pSuccD) (.hyp 0)
      .existsE goalS (.hyp 0) bodyL
    .orE (.hyp 0) brLeft brRight
  { ctx := [tyN1, tyN1]
  , goal := trichGoal a b
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind a phi pBase pSucc).getD .topI }

private def lidTrichotomyDiff : Nat := mod22.length
private def mod23 : List KThmEntry := mod22 ++ [entryTrichotomyDiff]
private def env23 : List EnvEntry := env22 ++ [mkItem entryTrichotomyDiff]
private theorem chk_trichotomyDiff : checkEntry env22 entryTrichotomyDiff = some (mkItem entryTrichotomyDiff) := rfl

-- Theorem 7: two_ab_le_sq_add_sq
private def entryTwoAbLeSqAddSq : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let goal := KFm.sub tyN1 tyN1
    (.add (.mul a b) (.mul a b))
    (.add (.mul a a) (.mul b b))
  let brL : KProof :=
    let d := KTm.var 0
    let a1 := KTm.var 1
    let ea := RExpr.atom 0
    let ed := RExpr.atom 1
    let eb := RExpr.add ea ed
    let pAlg := mkRingLeExtra [a1, d]
      (.add (.mul ea eb) (.mul ea eb))
      (.add (.mul ea ea) (.mul eb eb))
      (.mul ed ed)
    let a2 := KTm.var 2
    let motive := KFm.sub tyN1 tyN1
      (.add (.mul a2 (.var 0)) (.mul a2 (.var 0)))
      (.add (.mul a2 a2) (.mul (.var 0) (.var 0)))
    .existsE goal (.hyp 0) (.eqE motive (.andE2 (.hyp 0)) pAlg)
  let brR : KProof :=
    let d := KTm.var 0
    let b1 := KTm.var 2
    let eb := RExpr.atom 0
    let ed := RExpr.atom 1
    let ea := RExpr.add eb ed
    let pAlg := mkRingLeExtra [b1, d]
      (.add (.mul ea eb) (.mul ea eb))
      (.add (.mul ea ea) (.mul eb eb))
      (.mul ed ed)
    let b2 := KTm.var 3
    let motive := KFm.sub tyN1 tyN1
      (.add (.mul (.var 0) b2) (.mul (.var 0) b2))
      (.add (.mul (.var 0) (.var 0)) (.mul b2 b2))
    .existsE goal (.hyp 0) (.eqE motive (.andE2 (.hyp 0)) pAlg)
  { ctx := [tyN1, tyN1]
  , goal := goal
  , budget := some Footprint.muIPV
  , proof := .orE (.lemma lidTrichotomyDiff [a, b]) brL brR }

private def lidTwoAbLeSqAddSq : Nat := mod23.length
private def mod24 : List KThmEntry := mod23 ++ [entryTwoAbLeSqAddSq]
private def env24 : List EnvEntry := env23 ++ [mkItem entryTwoAbLeSqAddSq]
private theorem chk_twoAbLeSqAddSq : checkEntry env23 entryTwoAbLeSqAddSq = some (mkItem entryTwoAbLeSqAddSq) := rfl

-- Predecessor helper for succ(a) <= succ(b) -> a <= b
private def predN1 (x : KTm) : KTm :=
  .case (.out x) ktmZeroN1 (.var 0)

private def mkPredSuccEq (z : KTm) : KProof :=
  let p1 := mkCong tyN1 (.case (.var 0) ktmZeroN1 (.var 0))
    (.out (ktmSucc z)) (.ax (.d4Beta fN1 (.inr .one tyN1 z)))
  let p2 := KProof.ax (.d3BetaR .one z ktmZeroN1 (.var 0))
  mkEqTrans tyN1 (predN1 (ktmSucc z)) p1 p2

private def entrySuccLeSuccInv : KThmEntry :=
  let a := KTm.var 0
  let b := KTm.var 1
  let hypFm := KFm.sub tyN1 tyN1 (ktmSucc a) (ktmSucc b)
  let hOr := KProof.impE (.andE1 (.ax (.s4 fN1 (ktmSucc a) (.inr .one tyN1 b)))) (.hyp 0)
  let brEq : KProof :=
    let pCong := mkCong tyN1 (predN1 (.var 0)) (ktmSucc a) (.hyp 0)
    let aEqB := mkEqChain tyN1 a
      [ mkEqSym tyN1 (predN1 (ktmSucc a)) (mkPredSuccEq a)
      , pCong
      , mkPredSuccEq b ]
    mkLeEq a (subRefl tyN1 a) aEqB
  let brSub : KProof :=
    let hOr2 := KProof.impE (.andE1 (.ax (.s3R .one (ktmSucc a) b))) (.hyp 0)
    .orE hOr2
      (.botE (.sub tyN1 tyN1 a b) (.hyp 0))
      (mkLeTrans a (ktmSucc a) b (.lemma lidLeSucc [a]) (.hyp 0))
  { ctx := [tyN1, tyN1]
  , goal := .imp hypFm (.sub tyN1 tyN1 a b)
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (.orE hOr brEq brSub) }

private def lidSuccLeSuccInv : Nat := mod24.length
private def mod25 : List KThmEntry := mod24 ++ [entrySuccLeSuccInv]
private def env25 : List EnvEntry := env24 ++ [mkItem entrySuccLeSuccInv]
private theorem chk_succLeSuccInv : checkEntry env24 entrySuccLeSuccInv = some (mkItem entrySuccLeSuccInv) := rfl

private def entryNotSuccLeSelf : KThmEntry :=
  let m := KTm.var 0
  let phi := kfmNot (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 0))
  let pBase : KProof :=
    let s0 := ktmSucc ktmZeroN1
    let hyp0 := KFm.sub tyN1 tyN1 s0 ktmZeroN1
    let hOr := KProof.impE (.andE1 (.ax (.s4 fN1 s0 (.inl .one tyN1 .unit)))) (.hyp 0)
    let brEq : KProof :=
      let unf := unfoldMu fN1
      let pOutCong := mkCong unf (.out (.var 0)) s0 (.hyp 0)
      let pOutSucc := KProof.ax (.d4Beta fN1 (.inr .one tyN1 ktmZeroN1))
      let pOutZero := KProof.ax (.d4Beta fN1 (.inl .one tyN1 .unit))
      let pInlEqInr := mkEqChain unf (.inl .one tyN1 .unit)
        [ mkEqSym unf (.out ktmZeroN1) pOutZero
        , mkEqSym unf (.out s0) pOutCong
        , pOutSucc ]
      .impE (.ax (.d3Disj .unit ktmZeroN1)) pInlEqInr
    let brSub : KProof :=
      let hOr2 := KProof.impE (.andE1 (.ax (.s3L tyN1 s0 .unit))) (.hyp 0)
      .orE hOr2 (.hyp 0) (.impE (.andE1 (.ax (.s1 s0))) (.hyp 0))
    .impI hyp0 (.orE hOr brEq brSub)
  let pSucc : KProof :=
    let k := KTm.var 0
    let hypS := KFm.sub tyN1 tyN1 (ktmSucc (ktmSucc k)) (ktmSucc k)
    .impI hypS (.impE (.hyp 1) (.impE (.lemma lidSuccLeSuccInv [ktmSucc k, k]) (.hyp 0)))
  { ctx := [tyN1], goal := phi, budget := some Footprint.muIPV
  , proof := (mkN1Ind m phi pBase pSucc).getD .topI }

private def lidNotSuccLeSelf : Nat := mod25.length
private def mod26 : List KThmEntry := mod25 ++ [entryNotSuccLeSelf]
private def env26 : List EnvEntry := env25 ++ [mkItem entryNotSuccLeSelf]
private theorem chk_notSuccLeSelf : checkEntry env25 entryNotSuccLeSelf = some (mkItem entryNotSuccLeSelf) := rfl

private def entryMulSuccCancelLe : KThmEntry :=
  -- [k, x, y]: succ(k) * x <= succ(k) * y -> x <= y
  let k := KTm.var 0
  let x := KTm.var 1
  let y := KTm.var 2
  let hypFm := KFm.sub tyN1 tyN1 (.mul (ktmSucc k) x) (.mul (ktmSucc k) y)
  let goal := KFm.sub tyN1 tyN1 x y
  let brL : KProof :=
    let d := KTm.var 0
    let x1 := KTm.var 2
    .existsE goal (.hyp 0)
      (mkLeEq x1 (.lemma lidAddLeSelfL [x1, d]) (.andE2 (.hyp 0)))
  let brR : KProof :=
    let d := KTm.var 0
    let k1 := KTm.var 1
    let x1 := KTm.var 2
    let y1 := KTm.var 3
    let motiveD : KFm :=
      let v := KTm.var 0
      let k2 := KTm.var 2
      let x2 := KTm.var 3
      let y2 := KTm.var 4
      .imp (.and (.sub tyN1 tyN1 (.mul (ktmSucc k2) x2) (.mul (ktmSucc k2) y2))
                 (.eq tyN1 (.add y2 v) x2))
           (.sub tyN1 tyN1 x2 y2)
    let pZeroD : KProof :=
      let hyp0Ty := KFm.and (.sub tyN1 tyN1 (.mul (ktmSucc k1) x1) (.mul (ktmSucc k1) y1))
                            (.eq tyN1 (.add y1 ktmZeroN1) x1)
      let xEqY := mkEqTrans tyN1 x1
        (mkEqSym tyN1 (.add y1 ktmZeroN1) (.andE2 (.hyp 0)))
        (.lemma lidAddZeroR [y1])
      .impI hyp0Ty (mkLeEq x1 (subRefl tyN1 x1) xEqY)
    let pSuccD : KProof :=
      let e := KTm.var 0
      let k2 := KTm.var 2
      let x2 := KTm.var 3
      let y2 := KTm.var 4
      let hypSTy := KFm.and (.sub tyN1 tyN1 (.mul (ktmSucc k2) x2) (.mul (ktmSucc k2) y2))
                            (.eq tyN1 (.add y2 (ktmSucc e)) x2)
      let k3 := KTm.var 3
      let y3 := KTm.var 5
      let subMotive := KFm.sub tyN1 tyN1 (.mul (ktmSucc k3) (.var 0)) (.mul (ktmSucc k3) y3)
      let pSubSubst := KProof.eqE subMotive
        (mkEqSym tyN1 (.add y2 (ktmSucc e)) (.andE2 (.hyp 0)))
        (.andE1 (.hyp 0))
      let m := KTm.mul (ktmSucc k2) y2
      let rem := KTm.add e (.mul k2 (ktmSucc e))
      let pSuccMLe := mkLeEq (ktmSucc m)
        (.impE (.lemma lidSuccLeMono [m, .add m rem]) (.lemma lidAddLeSelfL [m, rem]))
        (.lemma lidRingCancelSucc [k2, y2, e])
      let pContra := mkLeTrans (ktmSucc m) (.mul (ktmSucc k2) (.add y2 (ktmSucc e))) m pSuccMLe pSubSubst
      .impI hypSTy (.botE (.sub tyN1 tyN1 x2 y2) (.impE (.lemma lidNotSuccLeSelf [m]) pContra))
    let bodyR := KProof.impE (mkN1Cases d motiveD pZeroD pSuccD)
      (.andI (.hyp 2) (.andE2 (.hyp 0)))
    .existsE goal (.hyp 0) bodyR
  { ctx := [tyN1, tyN1, tyN1]
  , goal := .imp hypFm goal
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (.orE (.lemma lidTrichotomyDiff [x, y]) brL brR) }

private def lidMulSuccCancelLe : Nat := mod26.length
private def mod27 : List KThmEntry := mod26 ++ [entryMulSuccCancelLe]
private def env27 : List EnvEntry := env26 ++ [mkItem entryMulSuccCancelLe]
private theorem chk_mulSuccCancelLe : checkEntry env26 entryMulSuccCancelLe = some (mkItem entryMulSuccCancelLe) := rfl

private def entrySqLeMulCancel : KThmEntry :=
  -- [s, y]: s * s <= s * y -> s <= y
  let s := KTm.var 0
  let y := KTm.var 1
  let y1 := KTm.var 2
  let motive := KFm.imp (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.mul (.var 0) y1))
                        (.sub tyN1 tyN1 (.var 0) y1)
  let pZero := KProof.impI (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.mul ktmZeroN1 y))
    (.lemma lidLeZero [y])
  let k := KTm.var 0
  let pSucc := KProof.impI (.sub tyN1 tyN1 (.mul (ktmSucc k) (ktmSucc k)) (.mul (ktmSucc k) y1))
    (.impE (.lemma lidMulSuccCancelLe [k, ktmSucc k, y1]) (.hyp 0))
  { ctx := [tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.mul s s) (.mul s y)) (.sub tyN1 tyN1 s y)
  , budget := some Footprint.muIPV
  , proof := mkN1Cases s motive pZero pSucc }

private def lidSqLeMulCancel : Nat := mod27.length
private def mod28 : List KThmEntry := mod27 ++ [entrySqLeMulCancel]
private def env28 : List EnvEntry := env27 ++ [mkItem entrySqLeMulCancel]
private theorem chk_sqLeMulCancel : checkEntry env27 entrySqLeMulCancel = some (mkItem entrySqLeMulCancel) := rfl

-- Structural Norm Helpers
private def mkNormSuccEq (x : KTm) : KProof :=
  mkEqTrans tyN1 (.norm (ktmSucc x))
    (.ax (.n2In fN1 (.inr .one tyN1 x)))
    (mkSuccCong (.norm (.inr .one tyN1 x)) (.ax (.n2Inr .one x)))

private def mkNormZeroEq3 : KProof :=
  mkEqChain tyN1 (.norm ktmZeroN1)
    [ .ax (.n2In fN1 (.inl .one tyN1 .unit))
    , mkSuccCong (.norm (.inl .one tyN1 .unit)) (.ax (.n2Inl tyN1 .unit))
    , mkSuccCong (ktmSucc (.norm .unit)) (mkSuccCong (.norm .unit) (.ax .n2Unit)) ]

private def mkNormNilEq3 : KProof :=
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  mkEqChain tyN1 (.norm (ktmNil tyN1))
    [ .ax (.n2In (fList tyN1) (.inl .one prodHL .unit))
    , mkSuccCong (.norm (.inl .one prodHL .unit)) (.ax (.n2Inl prodHL .unit))
    , mkSuccCong (ktmSucc (.norm .unit)) (mkSuccCong (.norm .unit) (.ax .n2Unit)) ]

private def mkNormZeroEqNil : KProof :=
  mkEqTrans tyN1 (.norm ktmZeroN1) mkNormZeroEq3 (mkEqSym tyN1 (.norm (ktmNil tyN1)) mkNormNilEq3)

private def mkNormConsEq (h t : KTm) : KProof :=
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let pr := KTm.pair h t
  mkEqChain tyN1 (.norm (ktmCons tyN1 h t))
    [ .ax (.n2In (fList tyN1) (.inr .one prodHL pr))
    , mkSuccCong (.norm (.inr .one prodHL pr)) (.ax (.n2Inr .one pr))
    , mkSuccCong (ktmSucc (.norm pr)) (mkSuccCong (.norm pr) (.ax (.n2Pair h t))) ]

private def entryNormAddLe : KThmEntry :=
  -- [a, b]: |a + b| <= |a| + |b|
  let a := KTm.var 0
  let b := KTm.var 1
  let bS := KTm.var 2
  let phi := KFm.sub tyN1 tyN1 (.norm (.add (.var 0) bS)) (.add (.norm (.var 0)) (.norm bS))
  let pBase :=
    mkEqLe (.norm (.add ktmZeroN1 b)) (.add (.norm ktmZeroN1) (.norm b))
      (mkNormCong (.add ktmZeroN1 b) (.ax (.n1AddZero b)))
      (.lemma lidAddLeSelfR [.norm ktmZeroN1, .norm b])
  let k := KTm.var 0
  let pSucc : KProof :=
    let pL := mkEqTrans tyN1 (.norm (.add (ktmSucc k) bS))
      (mkNormCong (.add (ktmSucc k) bS) (.ax (.n1AddSucc k bS)))
      (mkNormSuccEq (.add k bS))
    let pMid := KProof.impE (.lemma lidSuccLeMono [ktmSucc (.norm (.add k bS)), ktmSucc (.add (.norm k) (.norm bS))])
      (.impE (.lemma lidSuccLeMono [.norm (.add k bS), .add (.norm k) (.norm bS)]) (.hyp 0))
    let nk := KTm.norm k
    let nb := KTm.norm bS
    let pSuccAdd1 := mkEqSym tyN1 (.add (ktmSucc nk) nb) (.ax (.n1AddSucc nk nb))
    let pSuccAdd2 := mkEqSym tyN1 (.add (ktmSucc (ktmSucc nk)) nb) (.ax (.n1AddSucc (ktmSucc nk) nb))
    let pR := mkEqChain tyN1 (ktmSucc (ktmSucc (.add nk nb)))
      [ mkSuccCong (ktmSucc (.add nk nb)) pSuccAdd1
      , pSuccAdd2
      , mkAddCongL (ktmSucc (ktmSucc nk)) nb (mkEqSym tyN1 (.norm (ktmSucc k)) (mkNormSuccEq k)) ]
    mkEqLe (.norm (.add (ktmSucc k) bS)) (.add (.norm (ktmSucc k)) nb) pL
      (mkLeEq (ktmSucc (ktmSucc (.norm (.add k bS)))) pMid pR)
  { ctx := [tyN1, tyN1]
  , goal := .sub tyN1 tyN1 (.norm (.add a b)) (.add (.norm a) (.norm b))
  , budget := some Footprint.muIPV
  , proof := (mkN1Ind a phi pBase pSucc).getD .topI }

private def lidNormAddLe : Nat := mod28.length
private def mod29 : List KThmEntry := mod28 ++ [entryNormAddLe]
private def env29 : List EnvEntry := env28 ++ [mkItem entryNormAddLe]
private theorem chk_normAddLe : checkEntry env28 entryNormAddLe = some (mkItem entryNormAddLe) := rfl

-- ============================================================================
-- Part 6: Closed Map Identity on tyN1 and Iter Unfolding Combinators
-- ============================================================================

private def mkTailSubCons (h t : KTm) : KProof :=
  let listTy := tyList tyN1
  let prodHL := Ty.prod tyN1 listTy
  let fLst := fList tyN1
  let pr := KTm.pair h t
  let inrPr := KTm.inr .one prodHL pr
  let pSubPair := KProof.impE (.andE2 (.ax (.s2 t h t)))
    (.orI2 (.or .bot (.sub listTy tyN1 t h)) (subRefl listTy t))
  let pSubInr := KProof.impE (.andE2 (.ax (.s3R .one pr pr)))
    (.orI2 .bot (subRefl prodHL pr))
  let pSubUnf := KProof.impE (.ax (.s5Trans t pr inrPr)) (.andI pSubPair pSubInr)
  .impE (.andE2 (.ax (.s4 fLst t inrPr))) (.orI2 (.eq listTy t (ktmCons tyN1 h t)) pSubUnf)

private def mkTailNormLeCons (h t : KTm) : KProof :=
  .impE (.ax (.s5NormMono t (ktmCons tyN1 h t))) (mkTailSubCons h t)

private def mkMapN1Id (alpha : Ty) (branch x : KTm) : KProof :=
  let br1 := ktmRen (upRen Nat.succ) branch
  let phi := KFm.eq tyN1 (.map tyN1 [alpha] (.var 0) [br1]) (.var 0)
  let v0 := KTm.inl .one tyN1 .unit
  let rec0 := KTm.map tyN1 [alpha] (.var 0) [br1]
  let pBase :=
    mkEqChain tyN1 (.map tyN1 [alpha] ktmZeroN1 [branch])
      [ .ax (.d5Mu fN1 [alpha] [branch] v0)
      , mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 [tyN1, alpha] v0 [rec0, branch])
          (.ax (.d5SumL .one (.var 0) [tyN1, alpha] [rec0, branch] .unit))
      , mkCong tyN1 (.in_ fN1 (.inl .one tyN1 (.var 0)))
          (.map .one [tyN1, alpha] .unit [rec0, branch])
          (.ax (.d5One [tyN1, alpha] [rec0, branch])) ]
  let k := KTm.var 0
  let vk := KTm.inr .one tyN1 k
  let br2 := ktmRen (upRen Nat.succ) br1
  let rec1 := KTm.map tyN1 [alpha] (.var 0) [br2]
  let pSucc :=
    mkEqChain tyN1 (.map tyN1 [alpha] (ktmSucc k) [br1])
      [ .ax (.d5Mu fN1 [alpha] [br1] vk)
      , mkCong tyN1 (.in_ fN1 (.var 0)) (.map fN1 [tyN1, alpha] vk [rec1, br1])
          (.ax (.d5SumR .one (.var 0) [tyN1, alpha] [rec1, br1] k))
      , mkCong tyN1 (ktmSucc (.var 0)) (.map (.var 0) [tyN1, alpha] k [rec1, br1])
          (mkEqTrans tyN1 (.map (.var 0) [tyN1, alpha] k [rec1, br1])
            (.ax (.d5Var [tyN1, alpha] [rec1, br1] 0 k))
            (.hyp 0)) ]
  (mkN1Ind x phi pBase pSucc).getD .topI

private def mkIterNilEq (step rightBr b : KTm) (pZeroNormLeB : KProof) : KProof :=
  let fLst := fList tyN1
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let vNil := KTm.inl .one prodHL .unit
  let iterBranch := KTm.iter fLst tyN1 (.var 0) step (ktmShift b)
  let mapped := KTm.map fLst [tyList tyN1] vNil [iterBranch]
  let cand := iterStepCand fLst tyN1 vNil step b
  let mapOne := KTm.map .one [tyList tyN1] .unit [iterBranch]
  let pSumL := KProof.ax (.d5SumL .one (.prod tyN1 (.var 0)) [tyList tyN1] [iterBranch] .unit)
  let pCase := mkCong tyN1 step mapped pSumL
  let pBetaL := KProof.ax (.d3BetaL (.prod tyN1 tyN1) mapOne ktmZeroN1 rightBr)
  let pCandZero := mkEqTrans tyN1 cand pCase pBetaL
  let pCandNormLeB := mkEqLe (.norm cand) (.norm b) (mkNormCong cand pCandZero) pZeroNormLeB
  let pI1 := KProof.impE (.ax (.i1 fLst tyN1 vNil step b)) pCandNormLeB
  mkEqTrans tyN1 (.iter fLst tyN1 (ktmNil tyN1) step b) pI1 pCandZero

private def mkIterConsCandPairEq (step rightBr b h xs : KTm) : KProof :=
  let fLst := fList tyN1
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let vCons := KTm.inr .one prodHL (.pair h xs)
  let iterBranch := KTm.iter fLst tyN1 (.var 0) step (ktmShift b)
  let mapped := KTm.map fLst [tyList tyN1] vCons [iterBranch]
  let cand := iterStepCand fLst tyN1 vCons step b
  let mProd := KTm.map (.prod tyN1 (.var 0)) [tyList tyN1] (.pair h xs) [iterBranch]
  let mH := KTm.map tyN1 [tyList tyN1] h [iterBranch]
  let mXs := KTm.map (.var 0) [tyList tyN1] xs [iterBranch]
  let mXsSub := ktmSubst0 xs iterBranch
  let pSumR := KProof.ax (.d5SumR .one (.prod tyN1 (.var 0)) [tyList tyN1] [iterBranch] (.pair h xs))
  let pProd := KProof.ax (.d5Prod tyN1 (.var 0) [tyList tyN1] [iterBranch] h xs)
  let pMapH := mkMapN1Id (tyList tyN1) iterBranch h
  let pMapXs := KProof.ax (.d5Var [tyList tyN1] [iterBranch] 0 xs)
  let pPair1 := mkCong (.prod tyN1 tyN1) (.pair (.var 0) (ktmShift mXs)) mH pMapH
  let pPair2 := mkCong (.prod tyN1 tyN1) (.pair (ktmShift h) (.var 0)) mXs pMapXs
  let pInr := mkCong (.sum .one (.prod tyN1 tyN1))
    (.inr .one (.prod tyN1 tyN1) (.var 0)) mProd
    (mkEqChain (.prod tyN1 tyN1) mProd [pProd, pPair1, pPair2])
  let pMapped := mkEqTrans (.sum .one (.prod tyN1 tyN1)) mapped pSumR pInr
  let pCase := mkCong tyN1 step mapped pMapped
  let pBetaR := KProof.ax (.d3BetaR .one (.pair h mXsSub) ktmZeroN1 rightBr)
  mkEqTrans tyN1 cand pCase pBetaR

private def mkIterConsFire (step b h xs _target : KTm) (pCandTarget pTargetNormLeB : KProof) : KProof :=
  let fLst := fList tyN1
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let vCons := KTm.inr .one prodHL (.pair h xs)
  let cand := iterStepCand fLst tyN1 vCons step b
  let pCandNormLeB := mkEqLe (.norm cand) (.norm b) (mkNormCong cand pCandTarget) pTargetNormLeB
  let pI1 := KProof.impE (.ax (.i1 fLst tyN1 vCons step b)) pCandNormLeB
  mkEqTrans tyN1 (.iter fLst tyN1 (ktmCons tyN1 h xs) step b) pI1 pCandTarget

private def mkSumValsCandEq (b h xs : KTm) : KProof :=
  let fLst := fList tyN1
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let vCons := KTm.inr .one prodHL (.pair h xs)
  let rightBr := KTm.add (.fst (.var 0)) (.snd (.var 0))
  let recTm := ktmSubst0 xs (KTm.iter fLst tyN1 (.var 0) sum_vals_step (ktmShift b))
  let pr := KTm.pair h recTm
  mkEqTrans tyN1 (iterStepCand fLst tyN1 vCons sum_vals_step b)
    (mkIterConsCandPairEq sum_vals_step rightBr b h xs)
    (mkAddCong (.fst pr) h (.snd pr) (.ax (.d2Fst h recTm)) (.ax (.d2Snd h recTm)))

private def mkCountPosCandEq (b h xs : KTm) : KProof :=
  let fLst := fList tyN1
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let vCons := KTm.inr .one prodHL (.pair h xs)
  let rightBr := KTm.case (.out (.fst (.var 0))) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let recTm := ktmSubst0 xs (KTm.iter fLst tyN1 (.var 0) count_pos_step (ktmShift b))
  let pr := KTm.pair h recTm
  let sndPr := KTm.snd pr
  let tmpl1 := KTm.case (.out (.var 0)) (ktmShift (ktmShift sndPr)) (ktmSucc (ktmShift (ktmShift sndPr)))
  let tmpl2 := KTm.case (.out (ktmShift h)) (ktmShift (.var 0)) (ktmSucc (ktmShift (.var 0)))
  mkEqChain tyN1 (iterStepCand fLst tyN1 vCons count_pos_step b)
    [ mkIterConsCandPairEq count_pos_step rightBr b h xs
    , mkCong tyN1 tmpl1 (.fst pr) (.ax (.d2Fst h recTm))
    , mkCong tyN1 tmpl2 sndPr (.ax (.d2Snd h recTm)) ]

private def mkSumSqCandEq (b h xs : KTm) : KProof :=
  let fLst := fList tyN1
  let prodHL := Ty.prod tyN1 (tyList tyN1)
  let vCons := KTm.inr .one prodHL (.pair h xs)
  let rightBr := KTm.add (.mul (.fst (.var 0)) (.fst (.var 0))) (.snd (.var 0))
  let recTm := ktmSubst0 xs (KTm.iter fLst tyN1 (.var 0) sum_sq_step (ktmShift b))
  let pr := KTm.pair h recTm
  mkEqTrans tyN1 (iterStepCand fLst tyN1 vCons sum_sq_step b)
    (mkIterConsCandPairEq sum_sq_step rightBr b h xs)
    (mkAddCong (.mul (.fst pr) (.fst pr)) (.mul h h) (.snd pr)
      (mkMulCong (.fst pr) h (.fst pr) (.ax (.d2Fst h recTm)) (.ax (.d2Fst h recTm)))
      (.ax (.d2Snd h recTm)))

-- ============================================================================
-- Part 7: Unfolding & Bound-Invariance for sum_vals, count_pos, sum_sq_at
-- ============================================================================

-- Step-by-step checks for mkIterNilEq on sum_vals_nil
private theorem _diag_sv_1 : (synthProof [] [] [] mkNormZeroEqNil).isSome = true := rfl
private theorem _diag_sv_2 :
    let pSumL := KProof.ax (.d5SumL .one (.prod tyN1 (.var 0)) [tyList tyN1]
      [KTm.iter (fList tyN1) tyN1 (.var 0) sum_vals_step (ktmNil tyN1)] .unit)
    (synthProof [] [] [] pSumL).isSome = true := rfl
private theorem _diag_sv_3 :
    let fLst := fList tyN1
    let vNil := KTm.inl .one (.prod tyN1 (tyList tyN1)) .unit
    let iterBranch := KTm.iter fLst tyN1 (.var 0) sum_vals_step (ktmNil tyN1)
    let mapped := KTm.map fLst [tyList tyN1] vNil [iterBranch]
    let pSumL := KProof.ax (.d5SumL .one (.prod tyN1 (.var 0)) [tyList tyN1] [iterBranch] .unit)
    let pCase := mkCong tyN1 sum_vals_step mapped pSumL
    (synthProof [] [] [] pCase).isSome = true := rfl
private theorem _diag_sv_4 :
    let fLst := fList tyN1
    let iterBranch := KTm.iter fLst tyN1 (.var 0) sum_vals_step (ktmNil tyN1)
    let mapOne := KTm.map .one [tyList tyN1] .unit [iterBranch]
    let rightBr := KTm.add (.fst (.var 0)) (.snd (.var 0))
    let pBetaL := KProof.ax (.d3BetaL (.prod tyN1 tyN1) mapOne ktmZeroN1 rightBr)
    (synthProof [] [] [] pBetaL).isSome = true := rfl
private theorem _diag_sv_5 :
    let fLst := fList tyN1
    let vNil := KTm.inl .one (.prod tyN1 (tyList tyN1)) .unit
    (synthProof [] [] [] (.ax (.i1 fLst tyN1 vNil sum_vals_step (ktmNil tyN1)))).isSome = true := rfl
private theorem _diag_svc_1 :
    (synthProof [tyList tyN1, tyN1, tyList tyN1] [] []
      (mkSumValsCandEq (.var 0) (.var 1) (.var 2))).isSome = true := rfl

-- Theorem 1: sum_vals_nil
private def entrySumValsNil : KThmEntry :=
  let rightBr := KTm.add (.fst (.var 0)) (.snd (.var 0))
  let pZeroNormLeNil := mkLeEq (.norm ktmZeroN1) (subRefl tyN1 (.norm ktmZeroN1)) mkNormZeroEqNil
  { ctx := []
  , goal := .eq tyN1 (sum_vals (ktmNil tyN1)) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := mkIterNilEq sum_vals_step rightBr (ktmNil tyN1) pZeroNormLeNil }

private def lidSumValsNil : Nat := mod29.length
private def mod30 : List KThmEntry := mod29 ++ [entrySumValsNil]
private def env30 : List EnvEntry := env29 ++ [mkItem entrySumValsNil]
private theorem chk_sumValsNil : checkEntry env29 entrySumValsNil = some (mkItem entrySumValsNil) := rfl

private def mkAddNormLeConsNorm (h t r : KTm) (pRLeT : KProof) : KProof :=
  let nh := KTm.norm h
  let nr := KTm.norm r
  let nt := KTm.norm t
  let sumHT := KTm.add nh nt
  let p1 := KProof.lemma lidNormAddLe [h, r]
  let p2 := mkAddLe nh nh nr nt (subRefl tyN1 nh) pRLeT
  let p3 := KProof.lemma lidLeSucc [sumHT]
  let p4 := KProof.lemma lidLeSucc [ktmSucc sumHT]
  let p5 := KProof.lemma lidLeSucc [ktmSucc (ktmSucc sumHT)]
  let pChain := mkLeChain (.norm (.add h r))
    [ (.add nh nr, p1)
    , (sumHT, p2)
    , (ktmSucc sumHT, p3)
    , (ktmSucc (ktmSucc sumHT), p4)
    , (ktmSucc (ktmSucc (ktmSucc sumHT)), p5) ]
  mkLeEq (.norm (.add h r)) pChain (mkEqSym tyN1 (.norm (ktmCons tyN1 h t)) (mkNormConsEq h t))

private def entrySumValsAtNorm : KThmEntry :=
  let xs := KTm.var 0
  let b := KTm.var 1
  let b1 := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.norm b1))
                     (.sub tyN1 tyN1 (.norm (sum_vals_at b1 (.var 0))) (.norm (.var 0)))
  let rightBr := KTm.add (.fst (.var 0)) (.snd (.var 0))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let hypFm := KFm.sub tyN1 tyN1 (.norm nilTm) (.norm b)
    let pZLeB := mkEqLe (.norm ktmZeroN1) (.norm b) mkNormZeroEqNil (.hyp 0)
    let pEq0 := mkIterNilEq sum_vals_step rightBr b pZLeB
    let pNormLe := mkEqLe (.norm (sum_vals_at b nilTm)) (.norm nilTm)
      (mkNormCong (sum_vals_at b nilTm) pEq0)
      (mkLeEq (.norm ktmZeroN1) (subRefl tyN1 (.norm ktmZeroN1)) mkNormZeroEqNil)
    .impI hypFm pNormLe
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let bC := KTm.var 3
    let consHT := ktmCons tyN1 h t
    let hypFm := KFm.sub tyN1 tyN1 (.norm consHT) (.norm bC)
    let recTm := sum_vals_at bC t
    let target := KTm.add h recTm
    let pTLeB := mkLeTrans (.norm t) (.norm consHT) (.norm bC) (mkTailNormLeCons h t) (.hyp 0)
    let pRecLeT := KProof.impE (.hyp 1) pTLeB
    let pTargetLeCons := mkAddNormLeConsNorm h t recTm pRecLeT
    let pTargetLeB := mkLeTrans (.norm target) (.norm consHT) (.norm bC) pTargetLeCons (.hyp 0)
    let pFire := mkIterConsFire sum_vals_step bC h t target (mkSumValsCandEq bC h t) pTargetLeB
    let pRes := mkEqLe (.norm (sum_vals_at bC consHT)) (.norm consHT)
      (mkNormCong (sum_vals_at bC consHT) pFire) pTargetLeCons
    .impI hypFm pRes
  { ctx := [tyList tyN1, tyList tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.norm xs) (.norm b)) (.sub tyN1 tyN1 (.norm (sum_vals_at b xs)) (.norm xs))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 xs phi pNil pCons).getD .topI }

private def lidSumValsAtNorm : Nat := mod30.length
private def mod31 : List KThmEntry := mod30 ++ [entrySumValsAtNorm]
private def env31 : List EnvEntry := env30 ++ [mkItem entrySumValsAtNorm]
private theorem chk_sumValsAtNorm : checkEntry env30 entrySumValsAtNorm = some (mkItem entrySumValsAtNorm) := rfl

private def entrySumValsAtCons : KThmEntry :=
  let b := KTm.var 0
  let h := KTm.var 1
  let t := KTm.var 2
  let consHT := ktmCons tyN1 h t
  let hypFm := KFm.sub tyN1 tyN1 (.norm consHT) (.norm b)
  let recTm := sum_vals_at b t
  let target := KTm.add h recTm
  let pTLeB := mkLeTrans (.norm t) (.norm consHT) (.norm b) (mkTailNormLeCons h t) (.hyp 0)
  let pRecLeT := KProof.impE (.lemma lidSumValsAtNorm [t, b]) pTLeB
  let pTargetLeCons := mkAddNormLeConsNorm h t recTm pRecLeT
  let pTargetLeB := mkLeTrans (.norm target) (.norm consHT) (.norm b) pTargetLeCons (.hyp 0)
  { ctx := [tyList tyN1, tyN1, tyList tyN1]
  , goal := .imp hypFm (.eq tyN1 (sum_vals_at b consHT) target)
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (mkIterConsFire sum_vals_step b h t target (mkSumValsCandEq b h t) pTargetLeB) }

private def lidSumValsAtCons : Nat := mod31.length
private def mod32 : List KThmEntry := mod31 ++ [entrySumValsAtCons]
private def env32 : List EnvEntry := env31 ++ [mkItem entrySumValsAtCons]
private theorem chk_sumValsAtCons : checkEntry env31 entrySumValsAtCons = some (mkItem entrySumValsAtCons) := rfl

private def entrySumValsAtIrrel : KThmEntry :=
  let xs := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let b1S := KTm.var 2
  let b2S := KTm.var 3
  let phi := KFm.imp (.and (.sub tyN1 tyN1 (.norm (.var 0)) (.norm b1S))
                           (.sub tyN1 tyN1 (.norm (.var 0)) (.norm b2S)))
                     (.eq tyN1 (sum_vals_at b1S (.var 0)) (sum_vals_at b2S (.var 0)))
  let rightBr := KTm.add (.fst (.var 0)) (.snd (.var 0))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let hypFm := KFm.and (.sub tyN1 tyN1 (.norm nilTm) (.norm b1))
                         (.sub tyN1 tyN1 (.norm nilTm) (.norm b2))
    let p1 := mkIterNilEq sum_vals_step rightBr b1
      (mkEqLe (.norm ktmZeroN1) (.norm b1) mkNormZeroEqNil (.andE1 (.hyp 0)))
    let p2 := mkIterNilEq sum_vals_step rightBr b2
      (mkEqLe (.norm ktmZeroN1) (.norm b2) mkNormZeroEqNil (.andE2 (.hyp 0)))
    .impI hypFm (mkEqTrans tyN1 (sum_vals_at b1 nilTm) p1 (mkEqSym tyN1 (sum_vals_at b2 nilTm) p2))
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let b1C := KTm.var 3
    let b2C := KTm.var 4
    let consHT := ktmCons tyN1 h t
    let hypFm := KFm.and (.sub tyN1 tyN1 (.norm consHT) (.norm b1C))
                         (.sub tyN1 tyN1 (.norm consHT) (.norm b2C))
    let pT1 := mkLeTrans (.norm t) (.norm consHT) (.norm b1C) (mkTailNormLeCons h t) (.andE1 (.hyp 0))
    let pT2 := mkLeTrans (.norm t) (.norm consHT) (.norm b2C) (mkTailNormLeCons h t) (.andE2 (.hyp 0))
    let pIH := KProof.impE (.hyp 1) (.andI pT1 pT2)
    let pC1 := KProof.impE (.lemma lidSumValsAtCons [b1C, h, t]) (.andE1 (.hyp 0))
    let pC2 := KProof.impE (.lemma lidSumValsAtCons [b2C, h, t]) (.andE2 (.hyp 0))
    .impI hypFm
      (mkEqChain tyN1 (sum_vals_at b1C consHT)
        [ pC1
        , mkAddCongR h (sum_vals_at b1C t) pIH
        , mkEqSym tyN1 (sum_vals_at b2C consHT) pC2 ])
  { ctx := [tyList tyN1, tyList tyN1, tyList tyN1]
  , goal := .imp (.and (.sub tyN1 tyN1 (.norm xs) (.norm b1)) (.sub tyN1 tyN1 (.norm xs) (.norm b2)))
                 (.eq tyN1 (sum_vals_at b1 xs) (sum_vals_at b2 xs))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 xs phi pNil pCons).getD .topI }

private def lidSumValsAtIrrel : Nat := mod32.length
private def mod33 : List KThmEntry := mod32 ++ [entrySumValsAtIrrel]
private def env33 : List EnvEntry := env32 ++ [mkItem entrySumValsAtIrrel]
private theorem chk_sumValsAtIrrel : checkEntry env32 entrySumValsAtIrrel = some (mkItem entrySumValsAtIrrel) := rfl

-- Theorem 2: sum_vals_cons
private def entrySumValsCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyN1 h t
  let p1 := KProof.impE (.lemma lidSumValsAtCons [consHT, h, t]) (subRefl tyN1 (.norm consHT))
  let p2 := KProof.impE (.lemma lidSumValsAtIrrel [t, consHT, t])
    (.andI (mkTailNormLeCons h t) (subRefl tyN1 (.norm t)))
  { ctx := [tyN1, tyList tyN1]
  , goal := .eq tyN1 (sum_vals consHT) (.add h (sum_vals t))
  , budget := some Footprint.muIPV
  , proof := mkEqTrans tyN1 (sum_vals consHT) p1 (mkAddCongR h (sum_vals_at consHT t) p2) }

private def lidSumValsCons : Nat := mod33.length
private def mod34 : List KThmEntry := mod33 ++ [entrySumValsCons]
private def env34 : List EnvEntry := env33 ++ [mkItem entrySumValsCons]
private theorem chk_sumValsCons : checkEntry env33 entrySumValsCons = some (mkItem entrySumValsCons) := rfl

-- Theorem 3: count_pos_nil
private def entryCountPosNil : KThmEntry :=
  let rightBr := KTm.case (.out (.fst (.var 0))) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let pZeroNormLeNil := mkLeEq (.norm ktmZeroN1) (subRefl tyN1 (.norm ktmZeroN1)) mkNormZeroEqNil
  { ctx := []
  , goal := .eq tyN1 (count_pos (ktmNil tyN1)) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := mkIterNilEq count_pos_step rightBr (ktmNil tyN1) pZeroNormLeNil }

private def lidCountPosNil : Nat := mod34.length
private def mod35 : List KThmEntry := mod34 ++ [entryCountPosNil]
private def env35 : List EnvEntry := env34 ++ [mkItem entryCountPosNil]
private theorem chk_countPosNil : checkEntry env34 entryCountPosNil = some (mkItem entryCountPosNil) := rfl

private def entryCountPosCaseNormLe : KThmEntry :=
  let h := KTm.var 0
  let recTm := KTm.var 1
  let t := KTm.var 2
  let hypFm := KFm.sub tyN1 tyN1 (.norm recTm) (.norm t)
  let motive : KFm :=
    let h1 := KTm.var 1
    let rec1 := KTm.var 2
    let t1 := KTm.var 3
    .sub tyN1 tyN1
      (.norm (.case (.var 0) (ktmShift rec1) (ktmSucc (ktmShift rec1))))
      (.norm (ktmCons tyN1 h1 t1))
  let leftBr : KProof :=
    let u := KTm.var 0
    let hL := KTm.var 1
    let recL := KTm.var 2
    let tL := KTm.var 3
    let consL := ktmCons tyN1 hL tL
    let caseTm := KTm.case (.inl .one tyN1 u) (ktmShift recL) (ktmSucc (ktmShift recL))
    let pBeta := KProof.ax (.d3BetaL tyN1 u (ktmShift recL) (ktmSucc (ktmShift recL)))
    let pLe := mkLeTrans (.norm recL) (.norm tL) (.norm consL) (.hyp 0) (mkTailNormLeCons hL tL)
    mkEqLe (.norm caseTm) (.norm consL) (mkNormCong caseTm pBeta) pLe
  let rightBr : KProof :=
    let y := KTm.var 0
    let hR := KTm.var 1
    let recR := KTm.var 2
    let tR := KTm.var 3
    let consR := ktmCons tyN1 hR tR
    let caseTm := KTm.case (.inr .one tyN1 y) (ktmShift recR) (ktmSucc (ktmShift recR))
    let pBeta := KProof.ax (.d3BetaR .one y (ktmShift recR) (ktmSucc (ktmShift recR)))
    let pEq := mkEqTrans tyN1 (.norm caseTm) (mkNormCong caseTm pBeta) (mkNormSuccEq recR)
    let sumHT := KTm.add (.norm hR) (.norm tR)
    let pRecLeSum := mkLeTrans (.norm recR) (.norm tR) sumHT
      (.hyp 0)
      (.lemma lidAddLeSelfR [.norm hR, .norm tR])
    let pS1 := KProof.impE (.lemma lidSuccLeMono [.norm recR, sumHT]) pRecLeSum
    let pS2 := KProof.impE (.lemma lidSuccLeMono [ktmSucc (.norm recR), ktmSucc sumHT]) pS1
    let pS3 := mkLeTrans (ktmSucc (ktmSucc (.norm recR))) (ktmSucc (ktmSucc sumHT))
      (ktmSucc (ktmSucc (ktmSucc sumHT))) pS2 (.lemma lidLeSucc [ktmSucc (ktmSucc sumHT)])
    let pS4 := mkLeEq (ktmSucc (ktmSucc (.norm recR))) pS3
      (mkEqSym tyN1 (.norm consR) (mkNormConsEq hR tR))
    mkEqLe (.norm caseTm) (.norm consR) pEq pS4
  { ctx := [tyN1, tyN1, tyList tyN1]
  , goal := .imp hypFm
      (.sub tyN1 tyN1
        (.norm (.case (.out h) (ktmShift recTm) (ktmSucc (ktmShift recTm))))
        (.norm (ktmCons tyN1 h t)))
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (mkSumCases .one tyN1 (.out h) motive leftBr rightBr) }

private def lidCountPosCaseNormLe : Nat := mod35.length
private def mod36 : List KThmEntry := mod35 ++ [entryCountPosCaseNormLe]
private def env36 : List EnvEntry := env35 ++ [mkItem entryCountPosCaseNormLe]
private theorem chk_countPosCaseNormLe : checkEntry env35 entryCountPosCaseNormLe = some (mkItem entryCountPosCaseNormLe) := rfl

private def entryCountPosAtNorm : KThmEntry :=
  let xs := KTm.var 0
  let b := KTm.var 1
  let b1 := KTm.var 2
  let phi := KFm.imp (.sub tyN1 tyN1 (.norm (.var 0)) (.norm b1))
                     (.sub tyN1 tyN1 (.norm (count_pos_at b1 (.var 0))) (.norm (.var 0)))
  let rightBr := KTm.case (.out (.fst (.var 0))) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let hypFm := KFm.sub tyN1 tyN1 (.norm nilTm) (.norm b)
    let pZLeB := mkEqLe (.norm ktmZeroN1) (.norm b) mkNormZeroEqNil (.hyp 0)
    let pEq0 := mkIterNilEq count_pos_step rightBr b pZLeB
    let pNormLe := mkEqLe (.norm (count_pos_at b nilTm)) (.norm nilTm)
      (mkNormCong (count_pos_at b nilTm) pEq0)
      (mkLeEq (.norm ktmZeroN1) (subRefl tyN1 (.norm ktmZeroN1)) mkNormZeroEqNil)
    .impI hypFm pNormLe
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let bC := KTm.var 3
    let consHT := ktmCons tyN1 h t
    let hypFm := KFm.sub tyN1 tyN1 (.norm consHT) (.norm bC)
    let recTm := count_pos_at bC t
    let target := KTm.case (.out h) (ktmShift recTm) (ktmSucc (ktmShift recTm))
    let pTLeB := mkLeTrans (.norm t) (.norm consHT) (.norm bC) (mkTailNormLeCons h t) (.hyp 0)
    let pRecLeT := KProof.impE (.hyp 1) pTLeB
    let pTargetLeCons := KProof.impE (.lemma lidCountPosCaseNormLe [h, recTm, t]) pRecLeT
    let pTargetLeB := mkLeTrans (.norm target) (.norm consHT) (.norm bC) pTargetLeCons (.hyp 0)
    let pFire := mkIterConsFire count_pos_step bC h t target (mkCountPosCandEq bC h t) pTargetLeB
    let pRes := mkEqLe (.norm (count_pos_at bC consHT)) (.norm consHT)
      (mkNormCong (count_pos_at bC consHT) pFire) pTargetLeCons
    .impI hypFm pRes
  { ctx := [tyList tyN1, tyList tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.norm xs) (.norm b)) (.sub tyN1 tyN1 (.norm (count_pos_at b xs)) (.norm xs))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 xs phi pNil pCons).getD .topI }

private def lidCountPosAtNorm : Nat := mod36.length
private def mod37 : List KThmEntry := mod36 ++ [entryCountPosAtNorm]
private def env37 : List EnvEntry := env36 ++ [mkItem entryCountPosAtNorm]
private theorem chk_countPosAtNorm : checkEntry env36 entryCountPosAtNorm = some (mkItem entryCountPosAtNorm) := rfl

private def entryCountPosAtCons : KThmEntry :=
  let b := KTm.var 0
  let h := KTm.var 1
  let t := KTm.var 2
  let consHT := ktmCons tyN1 h t
  let hypFm := KFm.sub tyN1 tyN1 (.norm consHT) (.norm b)
  let recTm := count_pos_at b t
  let target := KTm.case (.out h) (ktmShift recTm) (ktmSucc (ktmShift recTm))
  let pTLeB := mkLeTrans (.norm t) (.norm consHT) (.norm b) (mkTailNormLeCons h t) (.hyp 0)
  let pRecLeT := KProof.impE (.lemma lidCountPosAtNorm [t, b]) pTLeB
  let pTargetLeCons := KProof.impE (.lemma lidCountPosCaseNormLe [h, recTm, t]) pRecLeT
  let pTargetLeB := mkLeTrans (.norm target) (.norm consHT) (.norm b) pTargetLeCons (.hyp 0)
  { ctx := [tyList tyN1, tyN1, tyList tyN1]
  , goal := .imp hypFm (.eq tyN1 (count_pos_at b consHT) target)
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (mkIterConsFire count_pos_step b h t target (mkCountPosCandEq b h t) pTargetLeB) }

private def lidCountPosAtCons : Nat := mod37.length
private def mod38 : List KThmEntry := mod37 ++ [entryCountPosAtCons]
private def env38 : List EnvEntry := env37 ++ [mkItem entryCountPosAtCons]
private theorem chk_countPosAtCons : checkEntry env37 entryCountPosAtCons = some (mkItem entryCountPosAtCons) := rfl

private def entryCountPosAtIrrel : KThmEntry :=
  let xs := KTm.var 0
  let b1 := KTm.var 1
  let b2 := KTm.var 2
  let b1S := KTm.var 2
  let b2S := KTm.var 3
  let phi := KFm.imp (.and (.sub tyN1 tyN1 (.norm (.var 0)) (.norm b1S))
                           (.sub tyN1 tyN1 (.norm (.var 0)) (.norm b2S)))
                     (.eq tyN1 (count_pos_at b1S (.var 0)) (count_pos_at b2S (.var 0)))
  let rightBr := KTm.case (.out (.fst (.var 0))) (.snd (.var 1)) (ktmSucc (.snd (.var 1)))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let hypFm := KFm.and (.sub tyN1 tyN1 (.norm nilTm) (.norm b1))
                         (.sub tyN1 tyN1 (.norm nilTm) (.norm b2))
    let p1 := mkIterNilEq count_pos_step rightBr b1
      (mkEqLe (.norm ktmZeroN1) (.norm b1) mkNormZeroEqNil (.andE1 (.hyp 0)))
    let p2 := mkIterNilEq count_pos_step rightBr b2
      (mkEqLe (.norm ktmZeroN1) (.norm b2) mkNormZeroEqNil (.andE2 (.hyp 0)))
    .impI hypFm (mkEqTrans tyN1 (count_pos_at b1 nilTm) p1 (mkEqSym tyN1 (count_pos_at b2 nilTm) p2))
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let b1C := KTm.var 3
    let b2C := KTm.var 4
    let consHT := ktmCons tyN1 h t
    let hypFm := KFm.and (.sub tyN1 tyN1 (.norm consHT) (.norm b1C))
                         (.sub tyN1 tyN1 (.norm consHT) (.norm b2C))
    let pT1 := mkLeTrans (.norm t) (.norm consHT) (.norm b1C) (mkTailNormLeCons h t) (.andE1 (.hyp 0))
    let pT2 := mkLeTrans (.norm t) (.norm consHT) (.norm b2C) (mkTailNormLeCons h t) (.andE2 (.hyp 0))
    let pIH := KProof.impE (.hyp 1) (.andI pT1 pT2)
    let pC1 := KProof.impE (.lemma lidCountPosAtCons [b1C, h, t]) (.andE1 (.hyp 0))
    let pC2 := KProof.impE (.lemma lidCountPosAtCons [b2C, h, t]) (.andE2 (.hyp 0))
    let tmpl := KTm.case (.out (ktmShift h)) (ktmShift (.var 0)) (ktmSucc (ktmShift (.var 0)))
    .impI hypFm
      (mkEqChain tyN1 (count_pos_at b1C consHT)
        [ pC1
        , mkCong tyN1 tmpl (count_pos_at b1C t) pIH
        , mkEqSym tyN1 (count_pos_at b2C consHT) pC2 ])
  { ctx := [tyList tyN1, tyList tyN1, tyList tyN1]
  , goal := .imp (.and (.sub tyN1 tyN1 (.norm xs) (.norm b1)) (.sub tyN1 tyN1 (.norm xs) (.norm b2)))
                 (.eq tyN1 (count_pos_at b1 xs) (count_pos_at b2 xs))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 xs phi pNil pCons).getD .topI }

private def lidCountPosAtIrrel : Nat := mod38.length
private def mod39 : List KThmEntry := mod38 ++ [entryCountPosAtIrrel]
private def env39 : List EnvEntry := env38 ++ [mkItem entryCountPosAtIrrel]
private theorem chk_countPosAtIrrel : checkEntry env38 entryCountPosAtIrrel = some (mkItem entryCountPosAtIrrel) := rfl

-- Theorem 4: count_pos_cons
private def entryCountPosCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyN1 h t
  let p1 := KProof.impE (.lemma lidCountPosAtCons [consHT, h, t]) (subRefl tyN1 (.norm consHT))
  let p2 := KProof.impE (.lemma lidCountPosAtIrrel [t, consHT, t])
    (.andI (mkTailNormLeCons h t) (subRefl tyN1 (.norm t)))
  let tmpl := KTm.case (.out (ktmShift h)) (ktmShift (.var 0)) (ktmSucc (ktmShift (.var 0)))
  { ctx := [tyN1, tyList tyN1]
  , goal := .eq tyN1 (count_pos consHT) (.case (.out h) (ktmShift (count_pos t)) (ktmSucc (ktmShift (count_pos t))))
  , budget := some Footprint.muIPV
  , proof := mkEqTrans tyN1 (count_pos consHT) p1 (mkCong tyN1 tmpl (count_pos_at consHT t) p2) }

private def lidCountPosCons : Nat := mod39.length
private def mod40 : List KThmEntry := mod39 ++ [entryCountPosCons]
private def env40 : List EnvEntry := env39 ++ [mkItem entryCountPosCons]
private theorem chk_countPosCons : checkEntry env39 entryCountPosCons = some (mkItem entryCountPosCons) := rfl

private def entryCountPosConsZero : KThmEntry :=
  let t := KTm.var 0
  let ct := count_pos t
  let tmpl := KTm.case (.var 0) (ktmShift (ktmShift ct)) (ktmSucc (ktmShift (ktmShift ct)))
  { ctx := [tyList tyN1]
  , goal := .eq tyN1 (count_pos (ktmCons tyN1 ktmZeroN1 t)) ct
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 (count_pos (ktmCons tyN1 ktmZeroN1 t))
        [ .lemma lidCountPosCons [ktmZeroN1, t]
        , mkCong tyN1 tmpl (.out ktmZeroN1) (.ax (.d4Beta fN1 (.inl .one tyN1 .unit)))
        , .ax (.d3BetaL tyN1 .unit (ktmShift ct) (ktmSucc (ktmShift ct))) ] }

private def lidCountPosConsZero : Nat := mod40.length
private def mod41 : List KThmEntry := mod40 ++ [entryCountPosConsZero]
private def env41 : List EnvEntry := env40 ++ [mkItem entryCountPosConsZero]
private theorem chk_countPosConsZero : checkEntry env40 entryCountPosConsZero = some (mkItem entryCountPosConsZero) := rfl

private def entryCountPosConsSucc : KThmEntry :=
  let k := KTm.var 0
  let t := KTm.var 1
  let ct := count_pos t
  let tmpl := KTm.case (.var 0) (ktmShift (ktmShift ct)) (ktmSucc (ktmShift (ktmShift ct)))
  { ctx := [tyN1, tyList tyN1]
  , goal := .eq tyN1 (count_pos (ktmCons tyN1 (ktmSucc k) t)) (ktmSucc ct)
  , budget := some Footprint.muIPV
  , proof :=
      mkEqChain tyN1 (count_pos (ktmCons tyN1 (ktmSucc k) t))
        [ .lemma lidCountPosCons [ktmSucc k, t]
        , mkCong tyN1 tmpl (.out (ktmSucc k)) (.ax (.d4Beta fN1 (.inr .one tyN1 k)))
        , .ax (.d3BetaR .one k (ktmShift ct) (ktmSucc (ktmShift ct))) ] }

private def lidCountPosConsSucc : Nat := mod41.length
private def mod42 : List KThmEntry := mod41 ++ [entryCountPosConsSucc]
private def env42 : List EnvEntry := env41 ++ [mkItem entryCountPosConsSucc]
private theorem chk_countPosConsSucc : checkEntry env41 entryCountPosConsSucc = some (mkItem entryCountPosConsSucc) := rfl

-- Theorem 5: sum_sq_at_nil
private def entrySumSqAtNil : KThmEntry :=
  let cap := KTm.var 0
  let rightBr := KTm.add (.mul (.fst (.var 0)) (.fst (.var 0))) (.snd (.var 0))
  let pZLeCap := KProof.impE (.ax (.s5NormMono ktmZeroN1 cap)) (.lemma lidLeZero [cap])
  { ctx := [tyN1]
  , goal := .eq tyN1 (sum_sq_at cap (ktmNil tyN1)) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := mkIterNilEq sum_sq_step rightBr cap pZLeCap }

private def lidSumSqAtNil : Nat := mod42.length
private def mod43 : List KThmEntry := mod42 ++ [entrySumSqAtNil]
private def env43 : List EnvEntry := env42 ++ [mkItem entrySumSqAtNil]
private theorem chk_sumSqAtNil : checkEntry env42 entrySumSqAtNil = some (mkItem entrySumSqAtNil) := rfl

private def mkSqTailLeSqCons (h t : KTm) : KProof :=
  let st := sum_vals t
  let sc := sum_vals (ktmCons tyN1 h t)
  let pEqSC := mkEqSym tyN1 sc (.lemma lidSumValsCons [h, t])
  mkLeEq (.mul st st)
    (.lemma lidRingSqLeAddSq [h, st])
    (mkMulCong (.add h st) sc (.add h st) pEqSC pEqSC)

private def mkH2AddQLeSqCons (cap h t : KTm) (pQLeS2 : KProof) : KProof :=
  let h2 := KTm.mul h h
  let st := sum_vals t
  let sc := sum_vals (ktmCons tyN1 h t)
  let qt := sum_sq_at cap t
  let p1 := mkAddLe h2 h2 qt (.mul st st) (subRefl tyN1 h2) pQLeS2
  let pEqSC := mkEqSym tyN1 sc (.lemma lidSumValsCons [h, t])
  let p2 := mkLeEq (.add h2 (.mul st st))
    (.lemma lidRingSqAddSqLeAddSq [h, st])
    (mkMulCong (.add h st) sc (.add h st) pEqSC pEqSC)
  mkLeTrans (.add h2 qt) (.add h2 (.mul st st)) (.mul sc sc) p1 p2

private def entrySumSqAtLe : KThmEntry :=
  let vs := KTm.var 0
  let cap := KTm.var 1
  let cap1 := KTm.var 2
  let sv0 := sum_vals (.var 0)
  let phi := KFm.imp (.sub tyN1 tyN1 (.mul sv0 sv0) cap1)
                     (.sub tyN1 tyN1 (sum_sq_at cap1 (.var 0)) (.mul sv0 sv0))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let svNil := sum_vals nilTm
    let hypFm := KFm.sub tyN1 tyN1 (.mul svNil svNil) cap
    .impI hypFm
      (mkEqLe (sum_sq_at cap nilTm) (.mul svNil svNil)
        (.lemma lidSumSqAtNil [cap])
        (.lemma lidLeZero [.mul svNil svNil]))
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let capC := KTm.var 3
    let consHT := ktmCons tyN1 h t
    let sc := sum_vals consHT
    let st := sum_vals t
    let hypFm := KFm.sub tyN1 tyN1 (.mul sc sc) capC
    let pSt2LeCap := mkLeTrans (.mul st st) (.mul sc sc) capC (mkSqTailLeSqCons h t) (.hyp 0)
    let pQLeSt2 := KProof.impE (.hyp 1) pSt2LeCap
    let target := KTm.add (.mul h h) (sum_sq_at capC t)
    let pTargetLeSc2 := mkH2AddQLeSqCons capC h t pQLeSt2
    let pTargetLeCap := mkLeTrans target (.mul sc sc) capC pTargetLeSc2 (.hyp 0)
    let pNormLe := KProof.impE (.ax (.s5NormMono target capC)) pTargetLeCap
    let pFire := mkIterConsFire sum_sq_step capC h t target (mkSumSqCandEq capC h t) pNormLe
    .impI hypFm (mkEqLe (sum_sq_at capC consHT) (.mul sc sc) pFire pTargetLeSc2)
  { ctx := [tyList tyN1, tyN1]
  , goal := .imp (.sub tyN1 tyN1 (.mul (sum_vals vs) (sum_vals vs)) cap)
                 (.sub tyN1 tyN1 (sum_sq_at cap vs) (.mul (sum_vals vs) (sum_vals vs)))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 vs phi pNil pCons).getD .topI }

private def lidSumSqAtLe : Nat := mod43.length
private def mod44 : List KThmEntry := mod43 ++ [entrySumSqAtLe]
private def env44 : List EnvEntry := env43 ++ [mkItem entrySumSqAtLe]
private theorem chk_sumSqAtLe : checkEntry env43 entrySumSqAtLe = some (mkItem entrySumSqAtLe) := rfl

-- Theorem 6: sum_sq_at_cons
private def entrySumSqAtCons : KThmEntry :=
  let cap := KTm.var 0
  let h := KTm.var 1
  let t := KTm.var 2
  let consHT := ktmCons tyN1 h t
  let sc := sum_vals consHT
  let st := sum_vals t
  let hypFm := KFm.sub tyN1 tyN1 (.mul sc sc) cap
  let pSt2LeCap := mkLeTrans (.mul st st) (.mul sc sc) cap (mkSqTailLeSqCons h t) (.hyp 0)
  let pQLeSt2 := KProof.impE (.lemma lidSumSqAtLe [t, cap]) pSt2LeCap
  let target := KTm.add (.mul h h) (sum_sq_at cap t)
  let pTargetLeSc2 := mkH2AddQLeSqCons cap h t pQLeSt2
  let pTargetLeCap := mkLeTrans target (.mul sc sc) cap pTargetLeSc2 (.hyp 0)
  let pNormLe := KProof.impE (.ax (.s5NormMono target cap)) pTargetLeCap
  { ctx := [tyN1, tyN1, tyList tyN1]
  , goal := .imp hypFm (.eq tyN1 (sum_sq_at cap consHT) target)
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (mkIterConsFire sum_sq_step cap h t target (mkSumSqCandEq cap h t) pNormLe) }

private def lidSumSqAtCons : Nat := mod44.length
private def mod45 : List KThmEntry := mod44 ++ [entrySumSqAtCons]
private def env45 : List EnvEntry := env44 ++ [mkItem entrySumSqAtCons]
private theorem chk_sumSqAtCons : checkEntry env44 entrySumSqAtCons = some (mkItem entrySumSqAtCons) := rfl

private def entrySumSqAtIrrel : KThmEntry :=
  let vs := KTm.var 0
  let cap1 := KTm.var 1
  let cap2 := KTm.var 2
  let c1S := KTm.var 2
  let c2S := KTm.var 3
  let sv0 := sum_vals (.var 0)
  let phi := KFm.imp (.and (.sub tyN1 tyN1 (.mul sv0 sv0) c1S) (.sub tyN1 tyN1 (.mul sv0 sv0) c2S))
                     (.eq tyN1 (sum_sq_at c1S (.var 0)) (sum_sq_at c2S (.var 0)))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let svNil := sum_vals nilTm
    let hypFm := KFm.and (.sub tyN1 tyN1 (.mul svNil svNil) cap1) (.sub tyN1 tyN1 (.mul svNil svNil) cap2)
    .impI hypFm
      (mkEqTrans tyN1 (sum_sq_at cap1 nilTm)
        (.lemma lidSumSqAtNil [cap1])
        (mkEqSym tyN1 (sum_sq_at cap2 nilTm) (.lemma lidSumSqAtNil [cap2])))
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let c1C := KTm.var 3
    let c2C := KTm.var 4
    let consHT := ktmCons tyN1 h t
    let sc := sum_vals consHT
    let st := sum_vals t
    let hypFm := KFm.and (.sub tyN1 tyN1 (.mul sc sc) c1C) (.sub tyN1 tyN1 (.mul sc sc) c2C)
    let pT1 := mkLeTrans (.mul st st) (.mul sc sc) c1C (mkSqTailLeSqCons h t) (.andE1 (.hyp 0))
    let pT2 := mkLeTrans (.mul st st) (.mul sc sc) c2C (mkSqTailLeSqCons h t) (.andE2 (.hyp 0))
    let pIH := KProof.impE (.hyp 1) (.andI pT1 pT2)
    let pE1 := KProof.impE (.lemma lidSumSqAtCons [c1C, h, t]) (.andE1 (.hyp 0))
    let pE2 := KProof.impE (.lemma lidSumSqAtCons [c2C, h, t]) (.andE2 (.hyp 0))
    .impI hypFm
      (mkEqChain tyN1 (sum_sq_at c1C consHT)
        [ pE1
        , mkAddCongR (.mul h h) (sum_sq_at c1C t) pIH
        , mkEqSym tyN1 (sum_sq_at c2C consHT) pE2 ])
  { ctx := [tyList tyN1, tyN1, tyN1]
  , goal := .imp (.and (.sub tyN1 tyN1 (.mul (sum_vals vs) (sum_vals vs)) cap1)
                       (.sub tyN1 tyN1 (.mul (sum_vals vs) (sum_vals vs)) cap2))
                 (.eq tyN1 (sum_sq_at cap1 vs) (sum_sq_at cap2 vs))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 vs phi pNil pCons).getD .topI }

private def lidSumSqAtIrrel : Nat := mod45.length
private def mod46 : List KThmEntry := mod45 ++ [entrySumSqAtIrrel]
private def env46 : List EnvEntry := env45 ++ [mkItem entrySumSqAtIrrel]
private theorem chk_sumSqAtIrrel : checkEntry env45 entrySumSqAtIrrel = some (mkItem entrySumSqAtIrrel) := rfl

private def entrySumSqValsNil : KThmEntry :=
  let nilTm := ktmNil tyN1
  let svNil := sum_vals nilTm
  { ctx := []
  , goal := .eq tyN1 (sum_sq_vals nilTm) ktmZeroN1
  , budget := some Footprint.muIPV
  , proof := .lemma lidSumSqAtNil [.mul svNil svNil] }

private def lidSumSqValsNil : Nat := mod46.length
private def mod47 : List KThmEntry := mod46 ++ [entrySumSqValsNil]
private def env47 : List EnvEntry := env46 ++ [mkItem entrySumSqValsNil]
private theorem chk_sumSqValsNil : checkEntry env46 entrySumSqValsNil = some (mkItem entrySumSqValsNil) := rfl

private def entrySumSqValsCons : KThmEntry :=
  let h := KTm.var 0
  let t := KTm.var 1
  let consHT := ktmCons tyN1 h t
  let capC := KTm.mul (sum_vals consHT) (sum_vals consHT)
  let capT := KTm.mul (sum_vals t) (sum_vals t)
  let p1 := KProof.impE (.lemma lidSumSqAtCons [capC, h, t]) (subRefl tyN1 capC)
  let p2 := KProof.impE (.lemma lidSumSqAtIrrel [t, capC, capT])
    (.andI (mkSqTailLeSqCons h t) (subRefl tyN1 capT))
  { ctx := [tyN1, tyList tyN1]
  , goal := .eq tyN1 (sum_sq_vals consHT) (.add (.mul h h) (sum_sq_vals t))
  , budget := some Footprint.muIPV
  , proof := mkEqTrans tyN1 (sum_sq_vals consHT) p1 (mkAddCongR (.mul h h) (sum_sq_at capC t) p2) }

private def lidSumSqValsCons : Nat := mod47.length
private def mod48 : List KThmEntry := mod47 ++ [entrySumSqValsCons]
private def env48 : List EnvEntry := env47 ++ [mkItem entrySumSqValsCons]
private theorem chk_sumSqValsCons : checkEntry env47 entrySumSqValsCons = some (mkItem entrySumSqValsCons) := rfl

-- ============================================================================
-- Part 8: Paley-Zygmund Second Moment & Dinur Walk Amplification
-- ============================================================================

private def entryCrossSumLe : KThmEntry :=
  let t := KTm.var 0
  let h := KTm.var 1
  let h1 := KTm.var 2
  let phi := KFm.sub tyN1 tyN1
    (.add (.mul h1 (sum_vals (.var 0))) (.mul h1 (sum_vals (.var 0))))
    (.add (.mul (count_pos (.var 0)) (.mul h1 h1)) (sum_sq_vals (.var 0)))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let sn := sum_vals nilTm
    let cn := count_pos nilTm
    let qn := sum_sq_vals nilTm
    let pH0 := KProof.lemma lidMulZeroR [h]
    let pL := mkEqChain tyN1 (.add (.mul h sn) (.mul h sn))
      [ mkAddCong (.mul h sn) (.mul h ktmZeroN1) (.mul h sn)
          (mkMulCongR h sn (.lemma lidSumValsNil []))
          (mkMulCongR h sn (.lemma lidSumValsNil []))
      , mkAddCong (.mul h ktmZeroN1) ktmZeroN1 (.mul h ktmZeroN1) pH0 pH0
      , .ax (.n1AddZero ktmZeroN1) ]
    let pR := mkEqChain tyN1 (.add (.mul cn (.mul h h)) qn)
      [ mkAddCong (.mul cn (.mul h h)) (.mul ktmZeroN1 (.mul h h)) qn
          (mkMulCongL cn (.mul h h) (.lemma lidCountPosNil []))
          (.lemma lidSumSqValsNil [])
      , mkAddCongL (.mul ktmZeroN1 (.mul h h)) ktmZeroN1 (.ax (.n1MulZero (.mul h h)))
      , .ax (.n1AddZero ktmZeroN1) ]
    mkEqLe (.add (.mul h sn) (.mul h sn)) (.add (.mul cn (.mul h h)) qn) pL
      (mkLeEq ktmZeroN1 (subRefl tyN1 ktmZeroN1) (mkEqSym tyN1 (.add (.mul cn (.mul h h)) qn) pR))
  let pCons : KProof :=
    let r := KTm.var 0
    let v := KTm.var 1
    let motiveV : KFm :=
      let x := KTm.var 0
      let r1 := KTm.var 1
      let h4 := KTm.var 4
      let cx := ktmCons tyN1 x r1
      .sub tyN1 tyN1
        (.add (.mul h4 (sum_vals cx)) (.mul h4 (sum_vals cx)))
        (.add (.mul (count_pos cx) (.mul h4 h4)) (sum_sq_vals cx))
    let pZeroV : KProof :=
      let hC := KTm.var 3
      let c0 := ktmCons tyN1 ktmZeroN1 r
      let sr := sum_vals r
      let cr := count_pos r
      let qr := sum_sq_vals r
      let pS := mkEqTrans tyN1 (sum_vals c0) (.lemma lidSumValsCons [ktmZeroN1, r]) (.ax (.n1AddZero sr))
      let pC := KProof.lemma lidCountPosConsZero [r]
      let pQ := mkEqChain tyN1 (sum_sq_vals c0)
        [ .lemma lidSumSqValsCons [ktmZeroN1, r]
        , mkAddCongL (.mul ktmZeroN1 ktmZeroN1) qr (.ax (.n1MulZero ktmZeroN1))
        , .ax (.n1AddZero qr) ]
      let pL := mkAddCong (.mul hC (sum_vals c0)) (.mul hC sr) (.mul hC (sum_vals c0))
        (mkMulCongR hC (sum_vals c0) pS) (mkMulCongR hC (sum_vals c0) pS)
      let pR := mkAddCong (.mul (count_pos c0) (.mul hC hC)) (.mul cr (.mul hC hC)) (sum_sq_vals c0)
        (mkMulCongL (count_pos c0) (.mul hC hC) pC) pQ
      mkEqLe (.add (.mul hC (sum_vals c0)) (.mul hC (sum_vals c0)))
        (.add (.mul (count_pos c0) (.mul hC hC)) (sum_sq_vals c0)) pL
        (mkLeEq (.add (.mul hC sr) (.mul hC sr)) (.hyp 0)
          (mkEqSym tyN1 (.add (.mul (count_pos c0) (.mul hC hC)) (sum_sq_vals c0)) pR))
    let pSuccV : KProof :=
      let k := KTm.var 0
      let r1 := KTm.var 1
      let h4 := KTm.var 4
      let vv := ktmSucc k
      let cv := ktmCons tyN1 vv r1
      let sr := sum_vals r1
      let cr := count_pos r1
      let qr := sum_sq_vals r1
      let pS := KProof.lemma lidSumValsCons [vv, r1]
      let pC := KProof.lemma lidCountPosConsSucc [k, r1]
      let pQ := KProof.lemma lidSumSqValsCons [vv, r1]
      let pL1 := mkAddCong (.mul h4 (sum_vals cv)) (.mul h4 (.add vv sr)) (.mul h4 (sum_vals cv))
        (mkMulCongR h4 (sum_vals cv) pS) (mkMulCongR h4 (sum_vals cv) pS)
      let pL2 := KProof.lemma lidRingCrossL [h4, vv, sr]
      let pMid := mkAddLe
        (.add (.mul h4 vv) (.mul h4 vv)) (.add (.mul h4 h4) (.mul vv vv))
        (.add (.mul h4 sr) (.mul h4 sr)) (.add (.mul cr (.mul h4 h4)) qr)
        (.lemma lidTwoAbLeSqAddSq [h4, vv])
        (.hyp 0)
      let pR1 := KProof.lemma lidRingCrossR [.mul h4 h4, .mul vv vv, cr, qr]
      let pR2 := mkAddCong (.mul (count_pos cv) (.mul h4 h4)) (.mul (ktmSucc cr) (.mul h4 h4)) (sum_sq_vals cv)
        (mkMulCongL (count_pos cv) (.mul h4 h4) pC) pQ
      let lhs := KTm.add (.mul h4 (sum_vals cv)) (.mul h4 (sum_vals cv))
      let rhs := KTm.add (.mul (count_pos cv) (.mul h4 h4)) (sum_sq_vals cv)
      let midL := KTm.add (.add (.mul h4 vv) (.mul h4 vv)) (.add (.mul h4 sr) (.mul h4 sr))
      mkEqLe lhs rhs (mkEqTrans tyN1 lhs pL1 pL2)
        (mkLeEq midL pMid (mkEqTrans tyN1
          (.add (.add (.mul h4 h4) (.mul vv vv)) (.add (.mul cr (.mul h4 h4)) qr))
          pR1 (mkEqSym tyN1 rhs pR2)))
    mkN1Cases v motiveV pZeroV pSuccV
  { ctx := [tyList tyN1, tyN1]
  , goal := .sub tyN1 tyN1
      (.add (.mul h (sum_vals t)) (.mul h (sum_vals t)))
      (.add (.mul (count_pos t) (.mul h h)) (sum_sq_vals t))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 t phi pNil pCons).getD .topI }

private def lidCrossSumLe : Nat := mod48.length
private def mod49 : List KThmEntry := mod48 ++ [entryCrossSumLe]
private def env49 : List EnvEntry := env48 ++ [mkItem entryCrossSumLe]
private theorem chk_crossSumLe : checkEntry env48 entryCrossSumLe = some (mkItem entryCrossSumLe) := rfl

-- Theorem 8: paley_zygmund_second_moment
private def entryPaleyZygmund : KThmEntry :=
  let vs := KTm.var 0
  let phi := KFm.sub tyN1 tyN1
    (.mul (sum_vals (.var 0)) (sum_vals (.var 0)))
    (.mul (count_pos (.var 0)) (sum_sq_vals (.var 0)))
  let pNil : KProof :=
    let nilTm := ktmNil tyN1
    let sn := sum_vals nilTm
    let cn := count_pos nilTm
    let qn := sum_sq_vals nilTm
    let pL := mkMulCong sn ktmZeroN1 sn (.lemma lidSumValsNil []) (.lemma lidSumValsNil [])
    let pR := mkMulCong cn ktmZeroN1 qn (.lemma lidCountPosNil []) (.lemma lidSumSqValsNil [])
    mkEqLe (.mul sn sn) (.mul cn qn) pL
      (mkLeEq (.mul ktmZeroN1 ktmZeroN1) (subRefl tyN1 (.mul ktmZeroN1 ktmZeroN1))
        (mkEqSym tyN1 (.mul cn qn) pR))
  let pCons : KProof :=
    let t := KTm.var 0
    let h := KTm.var 1
    let motiveH : KFm :=
      let x := KTm.var 0
      let t1 := KTm.var 1
      let cx := ktmCons tyN1 x t1
      .sub tyN1 tyN1 (.mul (sum_vals cx) (sum_vals cx)) (.mul (count_pos cx) (sum_sq_vals cx))
    let pZeroH : KProof :=
      let c0 := ktmCons tyN1 ktmZeroN1 t
      let st := sum_vals t
      let ct := count_pos t
      let qt := sum_sq_vals t
      let pS := mkEqTrans tyN1 (sum_vals c0) (.lemma lidSumValsCons [ktmZeroN1, t]) (.ax (.n1AddZero st))
      let pC := KProof.lemma lidCountPosConsZero [t]
      let pQ := mkEqChain tyN1 (sum_sq_vals c0)
        [ .lemma lidSumSqValsCons [ktmZeroN1, t]
        , mkAddCongL (.mul ktmZeroN1 ktmZeroN1) qt (.ax (.n1MulZero ktmZeroN1))
        , .ax (.n1AddZero qt) ]
      let pL := mkMulCong (sum_vals c0) st (sum_vals c0) pS pS
      let pR := mkMulCong (count_pos c0) ct (sum_sq_vals c0) pC pQ
      mkEqLe (.mul (sum_vals c0) (sum_vals c0)) (.mul (count_pos c0) (sum_sq_vals c0)) pL
        (mkLeEq (.mul st st) (.hyp 0) (mkEqSym tyN1 (.mul (count_pos c0) (sum_sq_vals c0)) pR))
    let pSuccH : KProof :=
      let k := KTm.var 0
      let t1 := KTm.var 1
      let hv := ktmSucc k
      let ch := ktmCons tyN1 hv t1
      let st := sum_vals t1
      let ct := count_pos t1
      let qt := sum_sq_vals t1
      let h2 := KTm.mul hv hv
      let pS := KProof.lemma lidSumValsCons [hv, t1]
      let pC := KProof.lemma lidCountPosConsSucc [k, t1]
      let pQ := KProof.lemma lidSumSqValsCons [hv, t1]
      let pL1 := mkMulCong (sum_vals ch) (.add hv st) (sum_vals ch) pS pS
      let pL2 := KProof.lemma lidRingPZL [hv, st]
      let pCross := mkAddLe h2 h2
        (.add (.mul hv st) (.mul hv st)) (.add (.mul ct h2) qt)
        (subRefl tyN1 h2)
        (.lemma lidCrossSumLe [t1, hv])
      let pMid := mkAddLe
        (.add h2 (.add (.mul hv st) (.mul hv st))) (.add h2 (.add (.mul ct h2) qt))
        (.mul st st) (.mul ct qt)
        pCross (.hyp 0)
      let pR1 := KProof.lemma lidRingPZR [h2, ct, qt]
      let pR2 := mkMulCong (count_pos ch) (ktmSucc ct) (sum_sq_vals ch) pC pQ
      let lhs := KTm.mul (sum_vals ch) (sum_vals ch)
      let rhs := KTm.mul (count_pos ch) (sum_sq_vals ch)
      let midL := KTm.add (.add h2 (.add (.mul hv st) (.mul hv st))) (.mul st st)
      mkEqLe lhs rhs (mkEqTrans tyN1 lhs pL1 pL2)
        (mkLeEq midL pMid (mkEqTrans tyN1
          (.add (.add h2 (.add (.mul ct h2) qt)) (.mul ct qt))
          pR1 (mkEqSym tyN1 rhs pR2)))
    mkN1Cases h motiveH pZeroH pSuccH
  { ctx := [tyList tyN1]
  , goal := .sub tyN1 tyN1 (.mul (sum_vals vs) (sum_vals vs)) (.mul (count_pos vs) (sum_sq_vals vs))
  , budget := some Footprint.muIPV
  , proof := (mkListInd tyN1 vs phi pNil pCons).getD .topI }

private def lidPaleyZygmund : Nat := mod49.length
private def mod50 : List KThmEntry := mod49 ++ [entryPaleyZygmund]
private def env50 : List EnvEntry := env49 ++ [mkItem entryPaleyZygmund]
private theorem chk_paleyZygmund : checkEntry env49 entryPaleyZygmund = some (mkItem entryPaleyZygmund) := rfl

-- Theorem 9: dinur_walk_amplification
private def entryDinurWalk : KThmEntry :=
  let vs := KTm.var 0
  let c := KTm.var 1
  let s := sum_vals vs
  let cnt := count_pos vs
  let q := sum_sq_vals vs
  let hypFm := KFm.sub tyN1 tyN1 q (.mul c s)
  let pPZ := KProof.lemma lidPaleyZygmund [vs]
  let pMul := KProof.impE (.lemma lidMulLeMonoR [q, .mul c s, cnt]) (.hyp 0)
  let pRing := KProof.lemma lidRingMulSwap [cnt, c, s]
  let pSSLe := mkLeEq (.mul s s) (mkLeTrans (.mul s s) (.mul cnt q) (.mul cnt (.mul c s)) pPZ pMul) pRing
  { ctx := [tyList tyN1, tyN1]
  , goal := .imp hypFm (.sub tyN1 tyN1 s (.mul c cnt))
  , budget := some Footprint.muIPV
  , proof := .impI hypFm (.impE (.lemma lidSqLeMulCancel [s, .mul c cnt]) pSSLe) }

private def lidDinurWalk : Nat := mod50.length
private def allEntries : List KThmEntry := mod50 ++ [entryDinurWalk]
private theorem chk_dinurWalk : checkEntry env50 entryDinurWalk = some (mkItem entryDinurWalk) := rfl

-- ============================================================================
-- Part 9: Soundness Extraction and Exported Theorems
-- ============================================================================

private theorem moduleValid_get :
    ∀ (es : List KThmEntry), ModuleValid es →
      ∀ (i : Nat) (e : KThmEntry) (b : Footprint),
        es[i]? = some e → e.budget = some b → NDPrv b e.ctx [] e.goal
  | [], _, _, _, _, hget, _ => by simp at hget
  | x :: xs, ⟨hx, _⟩, 0, e, b, hget, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [hb] at hx
      exact hx.2.2
  | _ :: xs, ⟨_, hxs⟩, i + 1, e, b, hget, hb => by
      simp only [List.getElem?_cons_succ] at hget
      exact moduleValid_get xs hxs i e b hget hb

private theorem allEntries_valid : ModuleValid allEntries :=
  checkModule_sound allEntries rfl

theorem sum_vals_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (sum_vals (ktmNil tyN1)) ktmZeroN1) :=
  moduleValid_get allEntries allEntries_valid lidSumValsNil entrySumValsNil Footprint.muIPV rfl rfl

theorem sum_vals_cons :
    NDPrv Footprint.muIPV [tyN1, tyList tyN1] []
      (.eq tyN1 (sum_vals (ktmCons tyN1 (.var 0) (.var 1))) (.add (.var 0) (sum_vals (.var 1)))) :=
  moduleValid_get allEntries allEntries_valid lidSumValsCons entrySumValsCons Footprint.muIPV rfl rfl

theorem count_pos_nil :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_pos (ktmNil tyN1)) ktmZeroN1) :=
  moduleValid_get allEntries allEntries_valid lidCountPosNil entryCountPosNil Footprint.muIPV rfl rfl

theorem count_pos_cons :
    NDPrv Footprint.muIPV [tyN1, tyList tyN1] []
      (.eq tyN1 (count_pos (ktmCons tyN1 (.var 0) (.var 1)))
        (.case (.out (.var 0)) (ktmShift (count_pos (.var 1))) (ktmSucc (ktmShift (count_pos (.var 1)))))) :=
  moduleValid_get allEntries allEntries_valid lidCountPosCons entryCountPosCons Footprint.muIPV rfl rfl

theorem sum_sq_at_nil :
    NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (sum_sq_at (.var 0) (ktmNil tyN1)) ktmZeroN1) :=
  moduleValid_get allEntries allEntries_valid lidSumSqAtNil entrySumSqAtNil Footprint.muIPV rfl rfl

theorem sum_sq_at_cons :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyList tyN1] []
      (.imp
        (.sub tyN1 tyN1
          (.mul (sum_vals (ktmCons tyN1 (.var 1) (.var 2)))
                (sum_vals (ktmCons tyN1 (.var 1) (.var 2))))
          (.var 0))
        (.eq tyN1
          (sum_sq_at (.var 0) (ktmCons tyN1 (.var 1) (.var 2)))
          (.add (.mul (.var 1) (.var 1)) (sum_sq_at (.var 0) (.var 2))))) :=
  moduleValid_get allEntries allEntries_valid lidSumSqAtCons entrySumSqAtCons Footprint.muIPV rfl rfl

theorem two_ab_le_sq_add_sq :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.sub tyN1 tyN1
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) :=
  moduleValid_get allEntries allEntries_valid lidTwoAbLeSqAddSq entryTwoAbLeSqAddSq Footprint.muIPV rfl rfl

theorem paley_zygmund_second_moment :
    NDPrv Footprint.muIPV [tyList tyN1] []
      (.sub tyN1 tyN1
        (.mul (sum_vals (.var 0)) (sum_vals (.var 0)))
        (.mul (count_pos (.var 0)) (sum_sq_vals (.var 0)))) :=
  moduleValid_get allEntries allEntries_valid lidPaleyZygmund entryPaleyZygmund Footprint.muIPV rfl rfl

theorem dinur_walk_amplification :
    NDPrv Footprint.muIPV [tyList tyN1, tyN1] []
      (.imp
        (.sub tyN1 tyN1 (sum_sq_vals (.var 0)) (.mul (.var 1) (sum_vals (.var 0))))
        (.sub tyN1 tyN1 (sum_vals (.var 0)) (.mul (.var 1) (count_pos (.var 0))))) :=
  moduleValid_get allEntries allEntries_valid lidDinurWalk entryDinurWalk Footprint.muIPV rfl rfl
