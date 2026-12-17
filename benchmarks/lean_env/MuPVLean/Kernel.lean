/-
  MuPVLean.Kernel: Axiom-free Lean 4 specification & computable proof checker
  for multi-sorted bounded arithmetic (muIPV, muPV, muIS^i_2, muS^i_2),
  ported 1-to-1 from rocq/theories/KernelChecker.v and prover/src/kernel/.
-/

namespace MuPVLean

-- ============================================================================
-- Part 1: Types, De Bruijn Operations, and Contexts
-- ============================================================================

inductive Ty : Type where
  | zero : Ty
  | one  : Ty
  | var  : Nat → Ty
  | sum  : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  | mu   : Ty → Ty
  deriving DecidableEq, Repr

abbrev Ctx := List Ty

def scons {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0     => x
  | n + 1 => f n

def upRen (xi : Nat → Nat) : Nat → Nat :=
  scons 0 (fun i => xi i + 1)

def tyRen (xi : Nat → Nat) : Ty → Ty
  | .zero     => .zero
  | .one      => .one
  | .var i    => .var (xi i)
  | .sum a b  => .sum (tyRen xi a) (tyRen xi b)
  | .prod a b => .prod (tyRen xi a) (tyRen xi b)
  | .mu body  => .mu (tyRen (upRen xi) body)

def tyShift (s : Ty) : Ty :=
  tyRen Nat.succ s

def upTy (sigma : Nat → Ty) : Nat → Ty :=
  scons (.var 0) (fun i => tyShift (sigma i))

def tySubst (sigma : Nat → Ty) : Ty → Ty
  | .zero     => .zero
  | .one      => .one
  | .var i    => sigma i
  | .sum a b  => .sum (tySubst sigma a) (tySubst sigma b)
  | .prod a b => .prod (tySubst sigma a) (tySubst sigma b)
  | .mu body  => .mu (tySubst (upTy sigma) body)

def tySubst0 (arg body : Ty) : Ty :=
  tySubst (scons arg Ty.var) body

def unfoldMu (body : Ty) : Ty :=
  tySubst0 (.mu body) body

def listTySubst (args : List Ty) (i : Nat) : Ty :=
  match args[i]? with
  | some a => a
  | none   => .var (i - args.length)

def tyInst (args : List Ty) (g : Ty) : Ty :=
  tySubst (listTySubst args) g

def upTyList (alphas : List Ty) : Nat → Ty
  | 0     => .var 0
  | i + 1 => tyShift (listTySubst alphas i)

def wfTy (k : Nat) : Ty → Bool
  | .zero     => true
  | .one      => true
  | .var i    => decide (i < k)
  | .sum a b  => wfTy k a && wfTy k b
  | .prod a b => wfTy k a && wfTy k b
  | .mu body  => wfTy (k + 1) body

def isClosed (s : Ty) : Bool :=
  wfTy 0 s

def wfCtx (G : Ctx) : Bool :=
  G.all isClosed

-- Canonical multi-sorted inductive sorts
def tyTwo : Ty := .sum .one .one
def fN1 : Ty := .sum .one (.var 0)
def tyN1 : Ty := .mu fN1
def fList (α : Ty) : Ty := .sum .one (.prod (tyShift α) (.var 0))
def tyList (α : Ty) : Ty := .mu (fList α)
def tyW2 : Ty := tyList tyTwo
def fPureTree : Ty := .sum .one (.prod (.var 0) (.var 0))
def tyPureTree : Ty := .mu fPureTree

-- ============================================================================
-- Part 2: Annotated Kernel Terms (KTm), Erasure, Substitution, Type Inference
-- ============================================================================

inductive KTm : Type where
  | var    : Nat → KTm
  | absurd : Ty → KTm → KTm
  | unit   : KTm
  | pair   : KTm → KTm → KTm
  | fst    : KTm → KTm
  | snd    : KTm → KTm
  | inl    : Ty → Ty → KTm → KTm
  | inr    : Ty → Ty → KTm → KTm
  | case   : KTm → KTm → KTm → KTm
  | in_    : Ty → KTm → KTm
  | out    : KTm → KTm
  | map    : Ty → List Ty → KTm → List KTm → KTm
  | norm   : KTm → KTm
  | add    : KTm → KTm → KTm
  | mul    : KTm → KTm → KTm
  | iter   : Ty → Ty → KTm → KTm → KTm → KTm

inductive Tm : Type where
  | var    : Nat → Tm
  | absurd : Ty → Tm → Tm
  | unit   : Tm
  | pair   : Tm → Tm → Tm
  | fst    : Tm → Tm
  | snd    : Tm → Tm
  | inl    : Ty → Ty → Tm → Tm
  | inr    : Ty → Ty → Tm → Tm
  | case   : Tm → Tm → Tm → Tm
  | in_    : Ty → Tm → Tm
  | out    : Tm → Tm
  | map    : Ty → Tm → List Tm → Tm
  | norm   : Tm → Tm
  | add    : Tm → Tm → Tm
  | mul    : Tm → Tm → Tm
  | iter   : Ty → Ty → Tm → Tm → Tm → Tm

mutual
  def eraseKTm : KTm → Tm
    | .var x            => .var x
    | .absurd s r       => .absurd s (eraseKTm r)
    | .unit             => .unit
    | .pair a b         => .pair (eraseKTm a) (eraseKTm b)
    | .fst r            => .fst (eraseKTm r)
    | .snd r            => .snd (eraseKTm r)
    | .inl s t r        => .inl s t (eraseKTm r)
    | .inr s t r        => .inr s t (eraseKTm r)
    | .case r u v       => .case (eraseKTm r) (eraseKTm u) (eraseKTm v)
    | .in_ f r          => .in_ f (eraseKTm r)
    | .out r            => .out (eraseKTm r)
    | .map g _ v bs     => .map g (eraseKTm v) (eraseKTmList bs)
    | .norm r           => .norm (eraseKTm r)
    | .add a b          => .add (eraseKTm a) (eraseKTm b)
    | .mul a b          => .mul (eraseKTm a) (eraseKTm b)
    | .iter f s u t b   => .iter f s (eraseKTm u) (eraseKTm t) (eraseKTm b)

  def eraseKTmList : List KTm → List Tm
    | []      => []
    | b :: bs => eraseKTm b :: eraseKTmList bs
end

mutual
  def ktmEqErased : KTm → KTm → Bool
    | .var x, .var y => x == y
    | .absurd s1 r1, .absurd s2 r2 => s1 == s2 && ktmEqErased r1 r2
    | .unit, .unit => true
    | .pair a1 b1, .pair a2 b2 => ktmEqErased a1 a2 && ktmEqErased b1 b2
    | .fst r1, .fst r2 => ktmEqErased r1 r2
    | .snd r1, .snd r2 => ktmEqErased r1 r2
    | .inl s1 t1 r1, .inl s2 t2 r2 => s1 == s2 && t1 == t2 && ktmEqErased r1 r2
    | .inr s1 t1 r1, .inr s2 t2 r2 => s1 == s2 && t1 == t2 && ktmEqErased r1 r2
    | .case r1 u1 v1, .case r2 u2 v2 =>
        ktmEqErased r1 r2 && ktmEqErased u1 u2 && ktmEqErased v1 v2
    | .in_ f1 r1, .in_ f2 r2 => f1 == f2 && ktmEqErased r1 r2
    | .out r1, .out r2 => ktmEqErased r1 r2
    | .map g1 _ v1 bs1, .map g2 _ v2 bs2 =>
        g1 == g2 && ktmEqErased v1 v2 && ktmEqErasedList bs1 bs2
    | .norm r1, .norm r2 => ktmEqErased r1 r2
    | .add a1 b1, .add a2 b2 => ktmEqErased a1 a2 && ktmEqErased b1 b2
    | .mul a1 b1, .mul a2 b2 => ktmEqErased a1 a2 && ktmEqErased b1 b2
    | .iter f1 s1 u1 t1 b1, .iter f2 s2 u2 t2 b2 =>
        f1 == f2 && s1 == s2 && ktmEqErased u1 u2 && ktmEqErased t1 t2 && ktmEqErased b1 b2
    | _, _ => false

  def ktmEqErasedList : List KTm → List KTm → Bool
    | [], [] => true
    | x :: xs, y :: ys => ktmEqErased x y && ktmEqErasedList xs ys
    | _, _ => false
end

mutual
  def ktmRen (xi : Nat → Nat) : KTm → KTm
    | .var x            => .var (xi x)
    | .absurd s r       => .absurd s (ktmRen xi r)
    | .unit             => .unit
    | .pair a b         => .pair (ktmRen xi a) (ktmRen xi b)
    | .fst r            => .fst (ktmRen xi r)
    | .snd r            => .snd (ktmRen xi r)
    | .inl s t r        => .inl s t (ktmRen xi r)
    | .inr s t r        => .inr s t (ktmRen xi r)
    | .case r u v       => .case (ktmRen xi r) (ktmRen (upRen xi) u) (ktmRen (upRen xi) v)
    | .in_ f r          => .in_ f (ktmRen xi r)
    | .out r            => .out (ktmRen xi r)
    | .map g al v bs    => .map g al (ktmRen xi v) (ktmRenList (upRen xi) bs)
    | .norm r           => .norm (ktmRen xi r)
    | .add a b          => .add (ktmRen xi a) (ktmRen xi b)
    | .mul a b          => .mul (ktmRen xi a) (ktmRen xi b)
    | .iter f s u t b   => .iter f s (ktmRen xi u) (ktmRen (upRen xi) t) (ktmRen xi b)

  def ktmRenList (xi : Nat → Nat) : List KTm → List KTm
    | []      => []
    | b :: bs => ktmRen xi b :: ktmRenList xi bs
end

def ktmShift (t : KTm) : KTm :=
  ktmRen Nat.succ t

def upKtm (sigma : Nat → KTm) : Nat → KTm :=
  scons (.var 0) (fun i => ktmShift (sigma i))

mutual
  def ktmSubst (sigma : Nat → KTm) : KTm → KTm
    | .var x            => sigma x
    | .absurd s r       => .absurd s (ktmSubst sigma r)
    | .unit             => .unit
    | .pair a b         => .pair (ktmSubst sigma a) (ktmSubst sigma b)
    | .fst r            => .fst (ktmSubst sigma r)
    | .snd r            => .snd (ktmSubst sigma r)
    | .inl s t r        => .inl s t (ktmSubst sigma r)
    | .inr s t r        => .inr s t (ktmSubst sigma r)
    | .case r u v       => .case (ktmSubst sigma r) (ktmSubst (upKtm sigma) u) (ktmSubst (upKtm sigma) v)
    | .in_ f r          => .in_ f (ktmSubst sigma r)
    | .out r            => .out (ktmSubst sigma r)
    | .map g al v bs    => .map g al (ktmSubst sigma v) (ktmSubstList (upKtm sigma) bs)
    | .norm r           => .norm (ktmSubst sigma r)
    | .add a b          => .add (ktmSubst sigma a) (ktmSubst sigma b)
    | .mul a b          => .mul (ktmSubst sigma a) (ktmSubst sigma b)
    | .iter f s u t b   => .iter f s (ktmSubst sigma u) (ktmSubst (upKtm sigma) t) (ktmSubst sigma b)

  def ktmSubstList (sigma : Nat → KTm) : List KTm → List KTm
    | []      => []
    | b :: bs => ktmSubst sigma b :: ktmSubstList sigma bs
end

def ktmSubst0 (arg body : KTm) : KTm :=
  ktmSubst (scons arg KTm.var) body

def listKtmSubst (args : List KTm) (i : Nat) : KTm :=
  match args[i]? with
  | some t => t
  | none   => .var (i - args.length)

mutual
  def usesVar (v : Nat) : KTm → Bool
    | .var x            => x == v
    | .absurd _ r       => usesVar v r
    | .unit             => false
    | .pair a b         => usesVar v a || usesVar v b
    | .fst r            => usesVar v r
    | .snd r            => usesVar v r
    | .inl _ _ r        => usesVar v r
    | .inr _ _ r        => usesVar v r
    | .case r u w       => usesVar v r || usesVar (v + 1) u || usesVar (v + 1) w
    | .in_ _ r          => usesVar v r
    | .out r            => usesVar v r
    | .map _ _ arg bs   => usesVar v arg || usesVarList (v + 1) bs
    | .norm r           => usesVar v r
    | .add a b          => usesVar v a || usesVar v b
    | .mul a b          => usesVar v a || usesVar v b
    | .iter _ _ u t b   => usesVar v u || usesVar (v + 1) t || usesVar v b

  def usesVarList (v : Nat) : List KTm → Bool
    | []      => false
    | b :: bs => usesVar v b || usesVarList v bs
end

mutual
  def inferKType (G : Ctx) : KTm → Option Ty
    | .var x => G[x]?
    | .absurd s r =>
        if isClosed s then
          match inferKType G r with
          | some .zero => some s
          | _ => none
        else none
    | .unit => some .one
    | .pair s1 t1 =>
        match inferKType G s1, inferKType G t1 with
        | some sig, some tau => some (.prod sig tau)
        | _, _ => none
    | .fst r =>
        match inferKType G r with
        | some (.prod sig _) => some sig
        | _ => none
    | .snd r =>
        match inferKType G r with
        | some (.prod _ tau) => some tau
        | _ => none
    | .inl sig tau s0 =>
        if isClosed tau then
          match inferKType G s0 with
          | some sig' => if sig == sig' then some (.sum sig tau) else none
          | none => none
        else none
    | .inr sig tau t0 =>
        if isClosed sig then
          match inferKType G t0 with
          | some tau' => if tau == tau' then some (.sum sig tau) else none
          | none => none
        else none
    | .case r u v =>
        match inferKType G r with
        | some (.sum sig tau) =>
            match inferKType (sig :: G) u, inferKType (tau :: G) v with
            | some rho1, some rho2 => if rho1 == rho2 then some rho1 else none
            | _, _ => none
        | _ => none
    | .in_ f t0 =>
        if isClosed (.mu f) then
          match inferKType G t0 with
          | some s0 => if s0 == unfoldMu f then some (.mu f) else none
          | none => none
        else none
    | .out u =>
        match inferKType G u with
        | some (.mu f) => some (unfoldMu f)
        | _ => none
    | .map gTy alphas v bs =>
        if wfTy alphas.length gTy && alphas.all isClosed then
          match inferKType G v, inferKBranches G alphas bs with
          | some vTy, some betas =>
              if vTy == tyInst alphas gTy then some (tyInst betas gTy) else none
          | _, _ => none
        else none
    | .norm t0 =>
        match inferKType G t0 with
        | some _ => some tyN1
        | none => none
    | .add m n =>
        match inferKType G m, inferKType G n with
        | some sm, some sn =>
            if sm == tyN1 && sn == tyN1 then some tyN1 else none
        | _, _ => none
    | .mul m n =>
        match inferKType G m, inferKType G n with
        | some sm, some sn =>
            if sm == tyN1 && sn == tyN1 then some tyN1 else none
        | _, _ => none
    | .iter f sig u t0 b =>
        if isClosed sig then
          match inferKType G u with
          | some (.mu f') =>
              if f == f' then
                match inferKType (tySubst0 sig f :: G) t0, inferKType G b with
                | some sig', some _ => if sig == sig' then some sig else none
                | _, _ => none
              else none
          | _ => none
        else none

  def inferKBranches (G : Ctx) : List Ty → List KTm → Option (List Ty)
    | [], [] => some []
    | a :: al', b :: bs' =>
        match inferKType (a :: G) b, inferKBranches G al' bs' with
        | some beta, some betas => some (beta :: betas)
        | _, _ => none
    | _, _ => none
end

def iterStepCand (fBody sig : Ty) (v t b : KTm) : KTm :=
  let iterBranch := KTm.iter fBody sig (.var 0) (ktmRen (upRen Nat.succ) t) (ktmShift b)
  let mapped := KTm.map fBody [.mu fBody] v [iterBranch]
  ktmSubst0 mapped t

-- ============================================================================
-- Part 3: Kernel Formulas (KFm), Footprint Lattice, and PH Classifiers
-- ============================================================================

inductive Mode : Type where
  | intuitionistic : Mode
  | classical      : Mode
  deriving DecidableEq, Repr

inductive IndTier : Type where
  | delta0 : IndTier
  | si2    : Nat → IndTier
  deriving DecidableEq, Repr

structure Footprint : Type where
  mode : Mode
  tier : IndTier
  deriving DecidableEq, Repr

def tierRank : IndTier → Nat
  | .delta0 => 0
  | .si2 k  => k

def tierOfNat : Nat → IndTier
  | 0     => .delta0
  | k + 1 => .si2 (k + 1)

def modeLe : Mode → Mode → Bool
  | .intuitionistic, _          => true
  | .classical, .classical      => true
  | .classical, .intuitionistic => false

def modeJoin : Mode → Mode → Mode
  | .intuitionistic, .intuitionistic => .intuitionistic
  | _, _                             => .classical

def tierJoin (t1 t2 : IndTier) : IndTier :=
  tierOfNat (Nat.max (tierRank t1) (tierRank t2))

def fpBase : Footprint := ⟨.intuitionistic, .delta0⟩
def Footprint.muIPV : Footprint := ⟨.intuitionistic, .delta0⟩
def Footprint.muPV : Footprint := ⟨.classical, .delta0⟩
def Footprint.muISi2 (i : Nat) : Footprint := ⟨.intuitionistic, tierOfNat i⟩
def Footprint.muSi2 (i : Nat) : Footprint := ⟨.classical, tierOfNat i⟩

def fpJoin (a b : Footprint) : Footprint :=
  ⟨modeJoin a.mode b.mode, tierJoin a.tier b.tier⟩

def fpLe (a b : Footprint) : Bool :=
  modeLe a.mode b.mode && decide (tierRank a.tier ≤ tierRank b.tier)

inductive KFm : Type where
  | bot     : KFm
  | top     : KFm
  | eq      : Ty → KTm → KTm → KFm
  | sub     : Ty → Ty → KTm → KTm → KFm
  | and     : KFm → KFm → KFm
  | or      : KFm → KFm → KFm
  | imp     : KFm → KFm → KFm
  | forall_ : Ty → KFm → KFm
  | exists_ : Ty → KFm → KFm

inductive Fm : Type where
  | bot     : Fm
  | top     : Fm
  | eq      : Ty → Tm → Tm → Fm
  | sub     : Ty → Ty → Tm → Tm → Fm
  | and     : Fm → Fm → Fm
  | or      : Fm → Fm → Fm
  | imp     : Fm → Fm → Fm
  | forall_ : Ty → Fm → Fm
  | exists_ : Ty → Fm → Fm

def eraseKFm : KFm → Fm
  | .bot            => .bot
  | .top            => .top
  | .eq s a b       => .eq s (eraseKTm a) (eraseKTm b)
  | .sub s t a b    => .sub s t (eraseKTm a) (eraseKTm b)
  | .and a b        => .and (eraseKFm a) (eraseKFm b)
  | .or a b         => .or (eraseKFm a) (eraseKFm b)
  | .imp a b        => .imp (eraseKFm a) (eraseKFm b)
  | .forall_ s a    => .forall_ s (eraseKFm a)
  | .exists_ s a    => .exists_ s (eraseKFm a)

def kfmEqErased : KFm → KFm → Bool
  | .bot, .bot => true
  | .top, .top => true
  | .eq s1 a1 b1, .eq s2 a2 b2 => s1 == s2 && ktmEqErased a1 a2 && ktmEqErased b1 b2
  | .sub s1 t1 a1 b1, .sub s2 t2 a2 b2 =>
      s1 == s2 && t1 == t2 && ktmEqErased a1 a2 && ktmEqErased b1 b2
  | .and a1 b1, .and a2 b2 => kfmEqErased a1 a2 && kfmEqErased b1 b2
  | .or a1 b1, .or a2 b2   => kfmEqErased a1 a2 && kfmEqErased b1 b2
  | .imp a1 b1, .imp a2 b2 => kfmEqErased a1 a2 && kfmEqErased b1 b2
  | .forall_ s1 a1, .forall_ s2 a2 => s1 == s2 && kfmEqErased a1 a2
  | .exists_ s1 a1, .exists_ s2 a2 => s1 == s2 && kfmEqErased a1 a2
  | _, _ => false

def kfmNot (phi : KFm) : KFm :=
  .imp phi .bot

def kfmIff (phi psi : KFm) : KFm :=
  .and (.imp phi psi) (.imp psi phi)

def kfmGuardEq (sig tau : Ty) (phi : KFm) : KFm :=
  if sig == tau then phi else .bot

def kfmStrictSub (sig tau : Ty) (s t : KTm) : KFm :=
  if sig == tau then .and (.sub sig sig s t) (kfmNot (.eq sig s t))
  else .sub sig tau s t

def kfmBForallSub (sig tau : Ty) (t : KTm) (phi : KFm) : KFm :=
  .forall_ sig (.imp (.sub sig tau (.var 0) (ktmShift t)) phi)

def kfmBExistsSub (sig tau : Ty) (t : KTm) (phi : KFm) : KFm :=
  .exists_ sig (.and (.sub sig tau (.var 0) (ktmShift t)) phi)

def kfmBForallStrictSub (sig tau : Ty) (t : KTm) (phi : KFm) : KFm :=
  .forall_ sig (.imp (kfmStrictSub sig tau (.var 0) (ktmShift t)) phi)

def kfmBExistsStrictSub (sig tau : Ty) (t : KTm) (phi : KFm) : KFm :=
  .exists_ sig (.and (kfmStrictSub sig tau (.var 0) (ktmShift t)) phi)

def kfmPrec (s t : KTm) : KFm :=
  .sub tyN1 tyN1 (.norm s) (.norm t)

def kfmBForallPrec (sig : Ty) (t : KTm) (phi : KFm) : KFm :=
  .forall_ sig (.imp (kfmPrec (.var 0) (ktmShift t)) phi)

def kfmBExistsPrec (sig : Ty) (t : KTm) (phi : KFm) : KFm :=
  .exists_ sig (.and (kfmPrec (.var 0) (ktmShift t)) phi)

def kfmRen (xi : Nat → Nat) : KFm → KFm
  | .bot            => .bot
  | .top            => .top
  | .eq s a b       => .eq s (ktmRen xi a) (ktmRen xi b)
  | .sub s t a b    => .sub s t (ktmRen xi a) (ktmRen xi b)
  | .and a b        => .and (kfmRen xi a) (kfmRen xi b)
  | .or a b         => .or (kfmRen xi a) (kfmRen xi b)
  | .imp a b        => .imp (kfmRen xi a) (kfmRen xi b)
  | .forall_ s a    => .forall_ s (kfmRen (upRen xi) a)
  | .exists_ s a    => .exists_ s (kfmRen (upRen xi) a)

def kfmShift (phi : KFm) : KFm :=
  kfmRen Nat.succ phi

def kfmSubst (sigma : Nat → KTm) : KFm → KFm
  | .bot            => .bot
  | .top            => .top
  | .eq s a b       => .eq s (ktmSubst sigma a) (ktmSubst sigma b)
  | .sub s t a b    => .sub s t (ktmSubst sigma a) (ktmSubst sigma b)
  | .and a b        => .and (kfmSubst sigma a) (kfmSubst sigma b)
  | .or a b         => .or (kfmSubst sigma a) (kfmSubst sigma b)
  | .imp a b        => .imp (kfmSubst sigma a) (kfmSubst sigma b)
  | .forall_ s a    => .forall_ s (kfmSubst (upKtm sigma) a)
  | .exists_ s a    => .exists_ s (kfmSubst (upKtm sigma) a)

def kfmSubst0 (arg : KTm) (body : KFm) : KFm :=
  kfmSubst (scons arg KTm.var) body

def kfmInstArgs (args : List KTm) (body : KFm) : KFm :=
  kfmSubst (listKtmSubst args) body

def checkKFm (G : Ctx) : KFm → Bool
  | .bot => true
  | .top => true
  | .eq sig s t =>
      match inferKType G s, inferKType G t with
      | some sig1, some sig2 => sig == sig1 && sig == sig2
      | _, _ => false
  | .sub sig tau s t =>
      match inferKType G s, inferKType G t with
      | some sig1, some tau1 => sig == sig1 && tau == tau1
      | _, _ => false
  | .and a b => checkKFm G a && checkKFm G b
  | .or a b  => checkKFm G a && checkKFm G b
  | .imp a b => checkKFm G a && checkKFm G b
  | .forall_ sig a => isClosed sig && checkKFm (sig :: G) a
  | .exists_ sig a => isClosed sig && checkKFm (sig :: G) a

def indHypAnte (m : Mode) (tau : Ty) (phi : KFm) : KFm :=
  let shiftedPhi := kfmRen (upRen Nat.succ) phi
  match m, tau with
  | .intuitionistic, .mu fBody =>
      kfmBForallSub tau (unfoldMu fBody) (.out (.var 0)) shiftedPhi
  | _, _ =>
      kfmBForallStrictSub tau tau (.var 0) shiftedPhi

def mkSubIndFm (m : Mode) (tau rho : Ty) (u : KTm) (phi : KFm) : KFm :=
  .imp (kfmBForallSub tau rho u (.imp (indHypAnte m tau phi) phi))
       (kfmBForallSub tau rho u phi)

def isDelta0 : KFm → Bool
  | .bot | .top | .eq _ _ _ | .sub _ _ _ _ => true
  | .and a b | .or a b | .imp a b => isDelta0 a && isDelta0 b
  | .forall_ sig body =>
      match body with
      | .imp (.sub sig1 _ (.var 0) u) psi =>
          sig == sig1 && !usesVar 0 u && isDelta0 psi
      | .imp (.and (.sub sig1 sig2 (.var 0) u1) (.imp (.eq sig3 (.var 0) u2) .bot)) psi =>
          sig == sig1 && sig == sig2 && sig == sig3 &&
          ktmEqErased u1 u2 && !usesVar 0 u1 && isDelta0 psi
      | _ => false
  | .exists_ sig body =>
      match body with
      | .and (.sub sig1 _ (.var 0) u) psi =>
          sig == sig1 && !usesVar 0 u && isDelta0 psi
      | .and (.and (.sub sig1 sig2 (.var 0) u1) (.imp (.eq sig3 (.var 0) u2) .bot)) psi =>
          sig == sig1 && sig == sig2 && sig == sig3 &&
          ktmEqErased u1 u2 && !usesVar 0 u1 && isDelta0 psi
      | _ => false

mutual
  def sigStepWith (prevSig prevPi : KFm → Bool) (phi : KFm) : Bool :=
    if prevSig phi || prevPi phi then true
    else match phi with
      | .and a b | .or a b => sigStepWith prevSig prevPi a && sigStepWith prevSig prevPi b
      | .imp a b => piStepWith prevSig prevPi a && sigStepWith prevSig prevPi b
      | .forall_ sig body =>
          match body with
          | .imp (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && sigStepWith prevSig prevPi psi
          | _ => false
      | .exists_ sig body =>
          match body with
          | .and (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && sigStepWith prevSig prevPi psi
          | .and (.sub n1a n1b (.norm (.var 0)) (.norm u)) psi =>
              n1a == tyN1 && n1b == tyN1 && !usesVar 0 u && sigStepWith prevSig prevPi psi
          | _ => false
      | _ => false

  def piStepWith (prevSig prevPi : KFm → Bool) (phi : KFm) : Bool :=
    if prevSig phi || prevPi phi then true
    else match phi with
      | .and a b | .or a b => piStepWith prevSig prevPi a && piStepWith prevSig prevPi b
      | .imp a b => sigStepWith prevSig prevPi a && piStepWith prevSig prevPi b
      | .forall_ sig body =>
          match body with
          | .imp (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && piStepWith prevSig prevPi psi
          | .imp (.sub n1a n1b (.norm (.var 0)) (.norm u)) psi =>
              n1a == tyN1 && n1b == tyN1 && !usesVar 0 u && piStepWith prevSig prevPi psi
          | _ => false
      | .exists_ sig body =>
          match body with
          | .and (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && piStepWith prevSig prevPi psi
          | _ => false
      | _ => false
end

def phLevelB : Nat → (KFm → Bool) × (KFm → Bool)
  | 0     => (isDelta0, isDelta0)
  | i + 1 =>
      let (pS, pP) := phLevelB i
      (sigStepWith pS pP, piStepWith pS pP)

def isSigmaPrec (i : Nat) (phi : KFm) : Bool := (phLevelB i).1 phi
def isPiPrec (i : Nat) (phi : KFm) : Bool := (phLevelB i).2 phi

mutual
  def sigPosStepWith (prevSig prevPi : KFm → Bool) (phi : KFm) : Bool :=
    if prevSig phi || prevPi phi then true
    else match phi with
      | .and a b | .or a b => sigPosStepWith prevSig prevPi a && sigPosStepWith prevSig prevPi b
      | .forall_ sig body =>
          match body with
          | .imp (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && sigPosStepWith prevSig prevPi psi
          | _ => false
      | .exists_ sig body =>
          match body with
          | .and (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && sigPosStepWith prevSig prevPi psi
          | .and (.sub n1a n1b (.norm (.var 0)) (.norm u)) psi =>
              n1a == tyN1 && n1b == tyN1 && !usesVar 0 u && sigPosStepWith prevSig prevPi psi
          | _ => false
      | _ => false

  def piPosStepWith (prevSig prevPi : KFm → Bool) (phi : KFm) : Bool :=
    if prevSig phi || prevPi phi then true
    else match phi with
      | .and a b | .or a b => piPosStepWith prevSig prevPi a && piPosStepWith prevSig prevPi b
      | .forall_ sig body =>
          match body with
          | .imp (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && piPosStepWith prevSig prevPi psi
          | .imp (.sub n1a n1b (.norm (.var 0)) (.norm u)) psi =>
              n1a == tyN1 && n1b == tyN1 && !usesVar 0 u && piPosStepWith prevSig prevPi psi
          | _ => false
      | .exists_ sig body =>
          match body with
          | .and (.sub sig1 _ (.var 0) u) psi =>
              sig == sig1 && !usesVar 0 u && piPosStepWith prevSig prevPi psi
          | _ => false
      | _ => false
end

def phPosLevelB : Nat → (KFm → Bool) × (KFm → Bool)
  | 0     => (isDelta0, isDelta0)
  | i + 1 =>
      let (pS, pP) := phPosLevelB i
      (sigPosStepWith pS pP, piPosStepWith pS pP)

def isSigmaPrecPos (i : Nat) (phi : KFm) : Bool := (phPosLevelB i).1 phi
def isPiPrecPos (i : Nat) (phi : KFm) : Bool := (phPosLevelB i).2 phi

-- ============================================================================
-- Part 4: Axioms (KAxiom) and Proof Certificates (KProof)
-- ============================================================================

inductive KAxiom : Type where
  | d1Zero     : KTm → KAxiom
  | d1One      : KTm → KAxiom
  | d2Fst      : KTm → KTm → KAxiom
  | d2Snd      : KTm → KTm → KAxiom
  | d2Eta      : KTm → KAxiom
  | d3BetaL    : Ty → KTm → KTm → KTm → KAxiom
  | d3BetaR    : Ty → KTm → KTm → KTm → KAxiom
  | d3Disj     : KTm → KTm → KAxiom
  | d3Exhaust  : KTm → KAxiom
  | d4Beta     : Ty → KTm → KAxiom
  | d4Eta      : KTm → KAxiom
  | d5Var      : List Ty → List KTm → Nat → KTm → KAxiom
  | d5One      : List Ty → List KTm → KAxiom
  | d5Prod     : Ty → Ty → List Ty → List KTm → KTm → KTm → KAxiom
  | d5SumL     : Ty → Ty → List Ty → List KTm → KTm → KAxiom
  | d5SumR     : Ty → Ty → List Ty → List KTm → KTm → KAxiom
  | d5Mu       : Ty → List Ty → List KTm → KTm → KAxiom
  | s1         : KTm → KAxiom
  | s2         : KTm → KTm → KTm → KAxiom
  | s3L        : Ty → KTm → KTm → KAxiom
  | s3R        : Ty → KTm → KTm → KAxiom
  | s4         : Ty → KTm → KTm → KAxiom
  | s5Trans    : KTm → KTm → KTm → KAxiom
  | s5NormMono : KTm → KTm → KAxiom
  | n1AddZero  : KTm → KAxiom
  | n1AddSucc  : KTm → KTm → KAxiom
  | n1MulZero  : KTm → KAxiom
  | n1MulSucc  : KTm → KTm → KAxiom
  | n2Unit     : KAxiom
  | n2Pair     : KTm → KTm → KAxiom
  | n2Inl      : Ty → KTm → KAxiom
  | n2Inr      : Ty → KTm → KAxiom
  | n2In       : Ty → KTm → KAxiom
  | i1         : Ty → Ty → KTm → KTm → KTm → KAxiom
  | subInd     : Mode → Ty → KTm → KFm → KAxiom
  | si2Ind     : Nat → Ty → KTm → KFm → KAxiom
  | isi2Ind    : Nat → Ty → KTm → KFm → KAxiom

def checkKAxiom (G : Ctx) : KAxiom → Option (KFm × Footprint)
  | .d1Zero r =>
      match inferKType G r with
      | some .zero => some (.bot, fpBase)
      | _          => none
  | .d1One r =>
      match inferKType G r with
      | some .one => some (.eq .one r .unit, fpBase)
      | _         => none
  | .d2Fst s t =>
      match inferKType G s, inferKType G t with
      | some sig, some _ => some (.eq sig (.fst (.pair s t)) s, fpBase)
      | _, _             => none
  | .d2Snd s t =>
      match inferKType G s, inferKType G t with
      | some _, some tau => some (.eq tau (.snd (.pair s t)) t, fpBase)
      | _, _             => none
  | .d2Eta z =>
      match inferKType G z with
      | some (.prod sig tau) =>
          some (.eq (.prod sig tau) z (.pair (.fst z) (.snd z)), fpBase)
      | _ => none
  | .d3BetaL tau s u v =>
      if isClosed tau then
        match inferKType G s with
        | some sig =>
            match inferKType (sig :: G) u, inferKType (tau :: G) v with
            | some rho1, some rho2 =>
                if rho1 == rho2 then
                  some (.eq rho1 (.case (.inl sig tau s) u v) (ktmSubst0 s u), fpBase)
                else none
            | _, _ => none
        | none => none
      else none
  | .d3BetaR sig t u v =>
      if isClosed sig then
        match inferKType G t with
        | some tau =>
            match inferKType (sig :: G) u, inferKType (tau :: G) v with
            | some rho1, some rho2 =>
                if rho1 == rho2 then
                  some (.eq rho1 (.case (.inr sig tau t) u v) (ktmSubst0 t v), fpBase)
                else none
            | _, _ => none
        | none => none
      else none
  | .d3Disj x y =>
      match inferKType G x, inferKType G y with
      | some sig, some tau =>
          some (kfmNot (.eq (.sum sig tau) (.inl sig tau x) (.inr sig tau y)), fpBase)
      | _, _ => none
  | .d3Exhaust z =>
      match inferKType G z with
      | some (.sum sig tau) =>
          some (.or
            (kfmBExistsSub sig (.sum sig tau) z
              (.eq (.sum sig tau) (ktmShift z) (.inl sig tau (.var 0))))
            (kfmBExistsSub tau (.sum sig tau) z
              (.eq (.sum sig tau) (ktmShift z) (.inr sig tau (.var 0)))), fpBase)
      | _ => none
  | .d4Beta f v =>
      if isClosed (.mu f) then
        match inferKType G v with
        | some vt =>
            if vt == unfoldMu f then
              some (.eq (unfoldMu f) (.out (.in_ f v)) v, fpBase)
            else none
        | none => none
      else none
  | .d4Eta u =>
      match inferKType G u with
      | some (.mu f) => some (.eq (.mu f) (.in_ f (.out u)) u, fpBase)
      | _            => none
  | .d5Var alphas bs i v =>
      if alphas.all isClosed then
        match inferKBranches G alphas bs with
        | some betas =>
            match alphas[i]?, betas[i]?, bs[i]?, inferKType G v with
            | some ai, some bi, some si, some vt =>
                if vt == ai then
                  some (.eq bi (.map (.var i) alphas v bs) (ktmSubst0 v si), fpBase)
                else none
            | _, _, _, _ => none
        | none => none
      else none
  | .d5One alphas bs =>
      if alphas.all isClosed then
        match inferKBranches G alphas bs with
        | some _ => some (.eq .one (.map .one alphas .unit bs) .unit, fpBase)
        | none   => none
      else none
  | .d5Prod g1 g2 alphas bs v1 v2 =>
      if wfTy alphas.length g1 && wfTy alphas.length g2 && alphas.all isClosed then
        match inferKBranches G alphas bs, inferKType G v1, inferKType G v2 with
        | some betas, some vt1, some vt2 =>
            if vt1 == tyInst alphas g1 && vt2 == tyInst alphas g2 then
              some (.eq (.prod (tyInst betas g1) (tyInst betas g2))
                        (.map (.prod g1 g2) alphas (.pair v1 v2) bs)
                        (.pair (.map g1 alphas v1 bs) (.map g2 alphas v2 bs)), fpBase)
            else none
        | _, _, _ => none
      else none
  | .d5SumL g1 g2 alphas bs v1 =>
      if wfTy alphas.length g1 && wfTy alphas.length g2 && alphas.all isClosed then
        match inferKBranches G alphas bs, inferKType G v1 with
        | some betas, some vt1 =>
            if vt1 == tyInst alphas g1 then
              let a1 := tyInst alphas g1
              let a2 := tyInst alphas g2
              let b1 := tyInst betas g1
              let b2 := tyInst betas g2
              some (.eq (.sum b1 b2)
                        (.map (.sum g1 g2) alphas (.inl a1 a2 v1) bs)
                        (.inl b1 b2 (.map g1 alphas v1 bs)), fpBase)
            else none
        | _, _ => none
      else none
  | .d5SumR g1 g2 alphas bs v2 =>
      if wfTy alphas.length g1 && wfTy alphas.length g2 && alphas.all isClosed then
        match inferKBranches G alphas bs, inferKType G v2 with
        | some betas, some vt2 =>
            if vt2 == tyInst alphas g2 then
              let a1 := tyInst alphas g1
              let a2 := tyInst alphas g2
              let b1 := tyInst betas g1
              let b2 := tyInst betas g2
              some (.eq (.sum b1 b2)
                        (.map (.sum g1 g2) alphas (.inr a1 a2 v2) bs)
                        (.inr b1 b2 (.map g2 alphas v2 bs)), fpBase)
            else none
        | _, _ => none
      else none
  | .d5Mu h alphas bs v =>
      if wfTy (alphas.length + 1) h && alphas.all isClosed then
        match inferKBranches G alphas bs, inferKType G v with
        | some betas, some vt =>
            let hAlpha := tySubst (upTyList alphas) h
            let hBeta := tySubst (upTyList betas) h
            if vt == unfoldMu hAlpha then
              let muH := Ty.mu h
              let liftedBs := ktmRenList (upRen Nat.succ) bs
              let recMap := KTm.map muH alphas (.var 0) liftedBs
              let outerAlphas := tyInst alphas muH :: alphas
              let outerBs := recMap :: bs
              some (.eq (tyInst betas muH)
                        (.map muH alphas (.in_ hAlpha v) bs)
                        (.in_ hBeta (.map h outerAlphas v outerBs)), fpBase)
            else none
        | _, _ => none
      else none
  | .s1 x =>
      match inferKType G x with
      | some sig =>
          some (kfmIff (.sub sig .one x .unit) (kfmGuardEq sig .one (.eq sig x .unit)), fpBase)
      | none => none
  | .s2 x y1 y2 =>
      match inferKType G x, inferKType G y1, inferKType G y2 with
      | some sig, some tau1, some tau2 =>
          some (kfmIff (.sub sig (.prod tau1 tau2) x (.pair y1 y2))
                       (.or (.or (kfmGuardEq sig (.prod tau1 tau2) (.eq sig x (.pair y1 y2)))
                                 (.sub sig tau1 x y1))
                            (.sub sig tau2 x y2)), fpBase)
      | _, _, _ => none
  | .s3L tau2 x y1 =>
      if isClosed tau2 then
        match inferKType G x, inferKType G y1 with
        | some sig, some tau1 =>
            some (kfmIff (.sub sig (.sum tau1 tau2) x (.inl tau1 tau2 y1))
                         (.or (kfmGuardEq sig (.sum tau1 tau2) (.eq sig x (.inl tau1 tau2 y1)))
                              (.sub sig tau1 x y1)), fpBase)
        | _, _ => none
      else none
  | .s3R tau1 x y2 =>
      if isClosed tau1 then
        match inferKType G x, inferKType G y2 with
        | some sig, some tau2 =>
            some (kfmIff (.sub sig (.sum tau1 tau2) x (.inr tau1 tau2 y2))
                         (.or (kfmGuardEq sig (.sum tau1 tau2) (.eq sig x (.inr tau1 tau2 y2)))
                              (.sub sig tau2 x y2)), fpBase)
        | _, _ => none
      else none
  | .s4 f x z =>
      if isClosed (.mu f) then
        match inferKType G x, inferKType G z with
        | some sig, some zt =>
            if zt == unfoldMu f then
              some (kfmIff (.sub sig (.mu f) x (.in_ f z))
                           (.or (kfmGuardEq sig (.mu f) (.eq sig x (.in_ f z)))
                                (.sub sig (unfoldMu f) x z)), fpBase)
            else none
        | _, _ => none
      else none
  | .s5Trans x y z =>
      match inferKType G x, inferKType G y, inferKType G z with
      | some sig, some rho, some tau =>
          some (.imp (.and (.sub sig rho x y) (.sub rho tau y z)) (.sub sig tau x z), fpBase)
      | _, _, _ => none
  | .s5NormMono x y =>
      match inferKType G x, inferKType G y with
      | some sig, some tau =>
          some (.imp (.sub sig tau x y) (.sub tyN1 tyN1 (.norm x) (.norm y)), fpBase)
      | _, _ => none
  | .n1AddZero n =>
      match inferKType G n with
      | some sn =>
          if sn == tyN1 then
            let z := KTm.in_ fN1 (.inl .one tyN1 .unit)
            some (.eq tyN1 (.add z n) n, fpBase)
          else none
      | none => none
  | .n1AddSucc m0 n =>
      match inferKType G m0, inferKType G n with
      | some sm, some sn =>
          if sm == tyN1 && sn == tyN1 then
            let succM := KTm.in_ fN1 (.inr .one tyN1 m0)
            let succSum := KTm.in_ fN1 (.inr .one tyN1 (.add m0 n))
            some (.eq tyN1 (.add succM n) succSum, fpBase)
          else none
      | _, _ => none
  | .n1MulZero n =>
      match inferKType G n with
      | some sn =>
          if sn == tyN1 then
            let z := KTm.in_ fN1 (.inl .one tyN1 .unit)
            some (.eq tyN1 (.mul z n) z, fpBase)
          else none
      | none => none
  | .n1MulSucc m0 n =>
      match inferKType G m0, inferKType G n with
      | some sm, some sn =>
          if sm == tyN1 && sn == tyN1 then
            let succM := KTm.in_ fN1 (.inr .one tyN1 m0)
            some (.eq tyN1 (.mul succM n) (.add n (.mul m0 n)), fpBase)
          else none
      | _, _ => none
  | .n2Unit =>
      let z := KTm.in_ fN1 (.inl .one tyN1 .unit)
      let oneN1 := KTm.in_ fN1 (.inr .one tyN1 z)
      some (.eq tyN1 (.norm .unit) oneN1, fpBase)
  | .n2Pair x y =>
      match inferKType G x, inferKType G y with
      | some _, some _ =>
          let s := KTm.in_ fN1 (.inr .one tyN1 (.add (.norm x) (.norm y)))
          some (.eq tyN1 (.norm (.pair x y)) s, fpBase)
      | _, _ => none
  | .n2Inl sig2 x =>
      if isClosed sig2 then
        match inferKType G x with
        | some sig1 =>
            let s := KTm.in_ fN1 (.inr .one tyN1 (.norm x))
            some (.eq tyN1 (.norm (.inl sig1 sig2 x)) s, fpBase)
        | none => none
      else none
  | .n2Inr sig1 x =>
      if isClosed sig1 then
        match inferKType G x with
        | some sig2 =>
            let s := KTm.in_ fN1 (.inr .one tyN1 (.norm x))
            some (.eq tyN1 (.norm (.inr sig1 sig2 x)) s, fpBase)
        | none => none
      else none
  | .n2In f z =>
      if isClosed (.mu f) then
        match inferKType G z with
        | some zt =>
            if zt == unfoldMu f then
              let s := KTm.in_ fN1 (.inr .one tyN1 (.norm z))
              some (.eq tyN1 (.norm (.in_ f z)) s, fpBase)
            else none
        | none => none
      else none
  | .i1 f sig v t b =>
      if isClosed (.mu f) && isClosed sig then
        match inferKType G v with
        | some vt =>
            if vt == unfoldMu f then
              match inferKType (tySubst0 sig f :: G) t, inferKType G b with
              | some ts, some _ =>
                  if ts == sig then
                    let cand := iterStepCand f sig v t b
                    some (.imp (.sub tyN1 tyN1 (.norm cand) (.norm b))
                               (.eq sig (.iter f sig (.in_ f v) t b) cand), fpBase)
                  else none
              | _, _ => none
            else none
        | none => none
      else none
  | .subInd indMode tau u phi =>
      if isClosed tau then
        match inferKType G u with
        | some rho =>
            if checkKFm (tau :: G) phi && isDelta0 phi then
              some (mkSubIndFm indMode tau rho u phi, fpBase)
            else none
        | none => none
      else none
  | .si2Ind i tau u phi =>
      if isClosed tau then
        match inferKType G u with
        | some rho =>
            if checkKFm (tau :: G) phi && isSigmaPrec i phi then
              some (mkSubIndFm .classical tau rho u phi, Footprint.muSi2 i)
            else none
        | none => none
      else none
  | .isi2Ind i tau u phi =>
      if isClosed tau then
        match inferKType G u with
        | some rho =>
            if checkKFm (tau :: G) phi && isSigmaPrecPos i phi then
              some (mkSubIndFm .intuitionistic tau rho u phi, Footprint.muISi2 i)
            else none
        | none => none
      else none

structure EnvEntry : Type where
  ctx  : Ctx
  goal : KFm
  fp   : Footprint

inductive KProof : Type where
  | ax      : KAxiom → KProof
  | hyp     : Nat → KProof
  | lemma   : Nat → List KTm → KProof
  | topI    : KProof
  | botE    : KFm → KProof → KProof
  | andI    : KProof → KProof → KProof
  | andE1   : KProof → KProof
  | andE2   : KProof → KProof
  | orI1    : KProof → KFm → KProof
  | orI2    : KFm → KProof → KProof
  | orE     : KProof → KProof → KProof → KProof
  | impI    : KFm → KProof → KProof
  | impE    : KProof → KProof → KProof
  | forallI : Ty → KProof → KProof
  | forallE : KProof → KTm → KProof
  | existsI : Ty → KFm → KTm → KProof → KProof
  | existsE : KFm → KProof → KProof → KProof
  | eqI     : KTm → KProof
  | eqE     : KFm → KProof → KProof → KProof
  | lem     : KFm → KProof

def checkKArgs (G : Ctx) : List KTm → Ctx → Bool
  | [], [] => true
  | arg :: args', sig :: gLem' =>
      match inferKType G arg with
      | some sig' => (sig == sig') && checkKArgs G args' gLem'
      | none      => false
  | _, _ => false

def synthProof (env : List EnvEntry) (G : Ctx) (Delta : List KFm) : KProof → Option (KFm × Footprint)
  | .ax a => checkKAxiom G a
  | .hyp idx =>
      match Delta[idx]? with
      | some phi => some (phi, fpBase)
      | none     => none
  | .lemma lid args =>
      match env[lid]? with
      | some e =>
          if checkKArgs G args e.ctx then
            some (kfmInstArgs args e.goal, e.fp)
          else none
      | none => none
  | .topI => some (.top, fpBase)
  | .botE phi p0 =>
      if checkKFm G phi then
        match synthProof env G Delta p0 with
        | some (.bot, fp) => some (phi, fp)
        | _               => none
      else none
  | .andI p1 p2 =>
      match synthProof env G Delta p1, synthProof env G Delta p2 with
      | some (phi1, fp1), some (phi2, fp2) => some (.and phi1 phi2, fpJoin fp1 fp2)
      | _, _ => none
  | .andE1 p0 =>
      match synthProof env G Delta p0 with
      | some (.and a _, fp) => some (a, fp)
      | _                   => none
  | .andE2 p0 =>
      match synthProof env G Delta p0 with
      | some (.and _ b, fp) => some (b, fp)
      | _                   => none
  | .orI1 p0 psi =>
      if checkKFm G psi then
        match synthProof env G Delta p0 with
        | some (phi, fp) => some (.or phi psi, fp)
        | none           => none
      else none
  | .orI2 phi p0 =>
      if checkKFm G phi then
        match synthProof env G Delta p0 with
        | some (psi, fp) => some (.or phi psi, fp)
        | none           => none
      else none
  | .orE pOr pL pR =>
      match synthProof env G Delta pOr with
      | some (.or phi psi, fp0) =>
          match synthProof env G (phi :: Delta) pL, synthProof env G (psi :: Delta) pR with
          | some (chi1, fp1), some (chi2, fp2) =>
              if kfmEqErased chi1 chi2 then
                some (chi1, fpJoin fp0 (fpJoin fp1 fp2))
              else none
          | _, _ => none
      | _ => none
  | .impI phi p0 =>
      if checkKFm G phi then
        match synthProof env G (phi :: Delta) p0 with
        | some (psi, fp) => some (.imp phi psi, fp)
        | none           => none
      else none
  | .impE pImp pArg =>
      match synthProof env G Delta pImp, synthProof env G Delta pArg with
      | some (.imp a b, fp1), some (a', fp2) =>
          if kfmEqErased a a' then some (b, fpJoin fp1 fp2) else none
      | _, _ => none
  | .forallI sig p0 =>
      if isClosed sig then
        match synthProof env (sig :: G) (Delta.map kfmShift) p0 with
        | some (phi, fp) => some (.forall_ sig phi, fp)
        | none           => none
      else none
  | .forallE p0 t =>
      match synthProof env G Delta p0, inferKType G t with
      | some (.forall_ sig phi, fp), some sig' =>
          if sig == sig' then some (kfmSubst0 t phi, fp) else none
      | _, _ => none
  | .existsI sig phi t p0 =>
      if isClosed sig && checkKFm (sig :: G) phi then
        match inferKType G t, synthProof env G Delta p0 with
        | some sig', some (bodyRes, fp) =>
            if sig == sig' && kfmEqErased bodyRes (kfmSubst0 t phi) then
              some (.exists_ sig phi, fp)
            else none
        | _, _ => none
      else none
  | .existsE psi pEx pBody =>
      if checkKFm G psi then
        match synthProof env G Delta pEx with
        | some (.exists_ sig phi, fp1) =>
            if isClosed sig then
              match synthProof env (sig :: G) (phi :: Delta.map kfmShift) pBody with
              | some (bodyRes, fp2) =>
                  if kfmEqErased bodyRes (kfmShift psi) then
                    some (psi, fpJoin fp1 fp2)
                  else none
              | none => none
            else none
        | _ => none
      else none
  | .eqI t =>
      match inferKType G t with
      | some sig => some (.eq sig t t, fpBase)
      | none     => none
  | .eqE phi pEq pSub =>
      match synthProof env G Delta pEq with
      | some (.eq sig s t, fp1) =>
          if checkKFm (sig :: G) phi then
            match synthProof env G Delta pSub with
            | some (subRes, fp2) =>
                if kfmEqErased subRes (kfmSubst0 s phi) then
                  some (kfmSubst0 t phi, fpJoin fp1 fp2)
                else none
            | none => none
          else none
      | _ => none
  | .lem phi =>
      if checkKFm G phi then
        some (.or phi (kfmNot phi), Footprint.muPV)
      else none

-- ============================================================================
-- Part 5: Natural Deduction Judgment (NDPrv) and Soundness Proofs
-- ============================================================================

inductive NDPrv : Footprint → Ctx → List KFm → KFm → Prop where
  | ax {G Delta a phi fp} :
      wfCtx G = true →
      checkKAxiom G a = some (phi, fp) →
      NDPrv fp G Delta phi
  | hyp {G Delta} {idx : Nat} {phi} :
      wfCtx G = true →
      Delta[idx]? = some phi →
      NDPrv Footprint.muIPV G Delta phi
  | topI {G Delta} :
      wfCtx G = true →
      NDPrv Footprint.muIPV G Delta .top
  | botE {G Delta fp phi} :
      checkKFm G phi = true →
      NDPrv fp G Delta .bot →
      NDPrv fp G Delta phi
  | andI {G Delta fp1 fp2 phi psi} :
      NDPrv fp1 G Delta phi →
      NDPrv fp2 G Delta psi →
      NDPrv (fpJoin fp1 fp2) G Delta (.and phi psi)
  | andE1 {G Delta fp phi psi} :
      NDPrv fp G Delta (.and phi psi) →
      NDPrv fp G Delta phi
  | andE2 {G Delta fp phi psi} :
      NDPrv fp G Delta (.and phi psi) →
      NDPrv fp G Delta psi
  | orI1 {G Delta fp phi psi} :
      checkKFm G psi = true →
      NDPrv fp G Delta phi →
      NDPrv fp G Delta (.or phi psi)
  | orI2 {G Delta fp phi psi} :
      checkKFm G phi = true →
      NDPrv fp G Delta psi →
      NDPrv fp G Delta (.or phi psi)
  | orE {G Delta fp0 fp1 fp2 phi psi chi1 chi2} :
      NDPrv fp0 G Delta (.or phi psi) →
      NDPrv fp1 G (phi :: Delta) chi1 →
      NDPrv fp2 G (psi :: Delta) chi2 →
      kfmEqErased chi1 chi2 = true →
      NDPrv (fpJoin fp0 (fpJoin fp1 fp2)) G Delta chi1
  | impI {G Delta fp phi psi} :
      checkKFm G phi = true →
      NDPrv fp G (phi :: Delta) psi →
      NDPrv fp G Delta (.imp phi psi)
  | impE {G Delta fp1 fp2 a a' b} :
      NDPrv fp1 G Delta (.imp a b) →
      NDPrv fp2 G Delta a' →
      kfmEqErased a a' = true →
      NDPrv (fpJoin fp1 fp2) G Delta b
  | forallI {G Delta fp sig phi} :
      isClosed sig = true →
      NDPrv fp (sig :: G) (Delta.map kfmShift) phi →
      NDPrv fp G Delta (.forall_ sig phi)
  | forallE {G Delta fp sig phi t} :
      inferKType G t = some sig →
      NDPrv fp G Delta (.forall_ sig phi) →
      NDPrv fp G Delta (kfmSubst0 t phi)
  | existsI {G Delta fp sig phi t bodyRes} :
      isClosed sig = true →
      checkKFm (sig :: G) phi = true →
      inferKType G t = some sig →
      NDPrv fp G Delta bodyRes →
      kfmEqErased bodyRes (kfmSubst0 t phi) = true →
      NDPrv fp G Delta (.exists_ sig phi)
  | existsE {G Delta fp1 fp2 sig phi psi bodyRes} :
      isClosed sig = true →
      checkKFm G psi = true →
      NDPrv fp1 G Delta (.exists_ sig phi) →
      NDPrv fp2 (sig :: G) (phi :: Delta.map kfmShift) bodyRes →
      kfmEqErased bodyRes (kfmShift psi) = true →
      NDPrv (fpJoin fp1 fp2) G Delta psi
  | eqI {G Delta sig t} :
      wfCtx G = true →
      inferKType G t = some sig →
      NDPrv Footprint.muIPV G Delta (.eq sig t t)
  | eqE {G Delta fp1 fp2 sig s t phi subRes} :
      checkKFm (sig :: G) phi = true →
      NDPrv fp1 G Delta (.eq sig s t) →
      NDPrv fp2 G Delta subRes →
      kfmEqErased subRes (kfmSubst0 s phi) = true →
      NDPrv (fpJoin fp1 fp2) G Delta (kfmSubst0 t phi)
  | lem {G Delta phi} :
      wfCtx G = true →
      checkKFm G phi = true →
      NDPrv Footprint.muPV G Delta (.or phi (kfmNot phi))
  | weak {G Delta rho fp phi} :
      isClosed rho = true →
      NDPrv fp G Delta phi →
      NDPrv fp (rho :: G) (Delta.map kfmShift) (kfmShift phi)
  | weakHyp {G Delta1 Delta2 fp phi} :
      (∀ d, d ∈ Delta1 → d ∈ Delta2) →
      NDPrv fp G Delta1 phi →
      NDPrv fp G Delta2 phi
  | fpMono {fp1 fp2 G Delta phi} :
      fpLe fp1 fp2 = true →
      NDPrv fp1 G Delta phi →
      NDPrv fp2 G Delta phi
  | erasedEq {fp G Delta phi psi} :
      kfmEqErased phi psi = true →
      NDPrv fp G Delta phi →
      NDPrv fp G Delta psi

-- ---- Footprint lattice lemmas ----

theorem fpLe_refl (fp : Footprint) : fpLe fp fp = true := by
  cases fp with
  | mk m t =>
    cases m <;> simp [fpLe, modeLe]

theorem modeLe_trans {a b c : Mode} :
    modeLe a b = true → modeLe b c = true → modeLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [modeLe]

theorem fpLe_trans {a b c : Footprint} :
    fpLe a b = true → fpLe b c = true → fpLe a c = true := by
  cases a with | mk m1 t1 =>
  cases b with | mk m2 t2 =>
  cases c with | mk m3 t3 =>
  simp only [fpLe, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨hm1, ht1⟩ ⟨hm2, ht2⟩
  exact ⟨modeLe_trans hm1 hm2, Nat.le_trans ht1 ht2⟩

theorem tierRank_tierOfNat (n : Nat) : tierRank (tierOfNat n) = n := by
  cases n <;> simp [tierOfNat, tierRank]

theorem fpJoin_le_l (a b : Footprint) : fpLe a (fpJoin a b) = true := by
  cases a with | mk m1 t1 =>
  cases b with | mk m2 t2 =>
  simp only [fpLe, fpJoin, tierJoin, tierRank_tierOfNat, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · cases m1 <;> cases m2 <;> simp [modeJoin, modeLe]
  · exact Nat.le_max_left _ _

theorem fpJoin_le_r (a b : Footprint) : fpLe b (fpJoin a b) = true := by
  cases a with | mk m1 t1 =>
  cases b with | mk m2 t2 =>
  simp only [fpLe, fpJoin, tierJoin, tierRank_tierOfNat, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · cases m1 <;> cases m2 <;> simp [modeJoin, modeLe]
  · exact Nat.le_max_right _ _

-- ---- Structural induction for KTm + List KTm ----

mutual
  private theorem ktmIndGo
      (P : KTm → Prop)
      (hVar : ∀ x, P (.var x))
      (hAbsurd : ∀ s r, P r → P (.absurd s r))
      (hUnit : P .unit)
      (hPair : ∀ a b, P a → P b → P (.pair a b))
      (hFst : ∀ r, P r → P (.fst r))
      (hSnd : ∀ r, P r → P (.snd r))
      (hInl : ∀ s t r, P r → P (.inl s t r))
      (hInr : ∀ s t r, P r → P (.inr s t r))
      (hCase : ∀ r u v, P r → P u → P v → P (.case r u v))
      (hIn : ∀ f r, P r → P (.in_ f r))
      (hOut : ∀ r, P r → P (.out r))
      (hMap : ∀ g al v bs, P v → (∀ b, b ∈ bs → P b) → P (.map g al v bs))
      (hNorm : ∀ r, P r → P (.norm r))
      (hAdd : ∀ a b, P a → P b → P (.add a b))
      (hMul : ∀ a b, P a → P b → P (.mul a b))
      (hIter : ∀ f s u t b, P u → P t → P b → P (.iter f s u t b))
      (t : KTm) : P t :=
    match t with
    | .var x => hVar x
    | .absurd s r => hAbsurd s r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .unit => hUnit
    | .pair a b => hPair a b
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter a)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter b)
    | .fst r => hFst r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .snd r => hSnd r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .inl s t r => hInl s t r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .inr s t r => hInr s t r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .case r u v => hCase r u v
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter u)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter v)
    | .in_ f r => hIn f r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .out r => hOut r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .map g al v bs => hMap g al v bs
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter v)
        (ktmIndGoList P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter bs)
    | .norm r => hNorm r (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter r)
    | .add a b => hAdd a b
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter a)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter b)
    | .mul a b => hMul a b
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter a)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter b)
    | .iter f s u t b => hIter f s u t b
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter u)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter t)
        (ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter b)

  private theorem ktmIndGoList
      (P : KTm → Prop)
      (hVar : ∀ x, P (.var x))
      (hAbsurd : ∀ s r, P r → P (.absurd s r))
      (hUnit : P .unit)
      (hPair : ∀ a b, P a → P b → P (.pair a b))
      (hFst : ∀ r, P r → P (.fst r))
      (hSnd : ∀ r, P r → P (.snd r))
      (hInl : ∀ s t r, P r → P (.inl s t r))
      (hInr : ∀ s t r, P r → P (.inr s t r))
      (hCase : ∀ r u v, P r → P u → P v → P (.case r u v))
      (hIn : ∀ f r, P r → P (.in_ f r))
      (hOut : ∀ r, P r → P (.out r))
      (hMap : ∀ g al v bs, P v → (∀ b, b ∈ bs → P b) → P (.map g al v bs))
      (hNorm : ∀ r, P r → P (.norm r))
      (hAdd : ∀ a b, P a → P b → P (.add a b))
      (hMul : ∀ a b, P a → P b → P (.mul a b))
      (hIter : ∀ f s u t b, P u → P t → P b → P (.iter f s u t b)) :
      (bs : List KTm) → ∀ b, b ∈ bs → P b
    | [], _, h => False.elim (List.not_mem_nil h)
    | b :: bs, x, h => by
        cases h with
        | head => exact ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter b
        | tail _ hmem => exact ktmIndGoList P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter bs x hmem
end

theorem ktmIndFull
    (P : KTm → Prop)
    (hVar : ∀ x, P (.var x))
    (hAbsurd : ∀ s r, P r → P (.absurd s r))
    (hUnit : P .unit)
    (hPair : ∀ a b, P a → P b → P (.pair a b))
    (hFst : ∀ r, P r → P (.fst r))
    (hSnd : ∀ r, P r → P (.snd r))
    (hInl : ∀ s t r, P r → P (.inl s t r))
    (hInr : ∀ s t r, P r → P (.inr s t r))
    (hCase : ∀ r u v, P r → P u → P v → P (.case r u v))
    (hIn : ∀ f r, P r → P (.in_ f r))
    (hOut : ∀ r, P r → P (.out r))
    (hMap : ∀ g al v bs, P v → (∀ b, b ∈ bs → P b) → P (.map g al v bs))
    (hNorm : ∀ r, P r → P (.norm r))
    (hAdd : ∀ a b, P a → P b → P (.add a b))
    (hMul : ∀ a b, P a → P b → P (.mul a b))
    (hIter : ∀ f s u t b, P u → P t → P b → P (.iter f s u t b))
    (t : KTm) : P t :=
  ktmIndGo P hVar hAbsurd hUnit hPair hFst hSnd hInl hInr hCase hIn hOut hMap hNorm hAdd hMul hIter t

-- ---- Substitution algebra for KTm and KFm ----

theorem upRen_ext {xi1 xi2 : Nat → Nat} (h : ∀ i, xi1 i = xi2 i) :
    ∀ i, upRen xi1 i = upRen xi2 i
  | 0     => rfl
  | i + 1 => by simp [upRen, scons, h i]

theorem upKtm_ext {s1 s2 : Nat → KTm} (h : ∀ i, s1 i = s2 i) :
    ∀ i, upKtm s1 i = upKtm s2 i
  | 0     => rfl
  | i + 1 => by simp [upKtm, scons, h i]

theorem ktmRen_ext (t : KTm) :
    ∀ xi1 xi2, (∀ i, xi1 i = xi2 i) → ktmRen xi1 t = ktmRen xi2 t := by
  refine ktmIndFull (fun t => ∀ xi1 xi2, (∀ i, xi1 i = xi2 i) → ktmRen xi1 t = ktmRen xi2 t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x xi1 xi2 h; simp [ktmRen, h x]
  · intro s r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro xi1 xi2 _; rfl
  · intro a b iha ihb xi1 xi2 h; simp [ktmRen, iha _ _ h, ihb _ _ h]
  · intro r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro s t r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro s t r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro r u v ihr ihu ihv xi1 xi2 h
    simp [ktmRen, ihr _ _ h, ihu _ _ (upRen_ext h), ihv _ _ (upRen_ext h)]
  · intro f r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro g al v bs ihv ihbs xi1 xi2 h
    simp only [ktmRen, ihv _ _ h]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmRenList]
        congr 1
        · exact ihbs b (List.Mem.head _) _ _ (upRen_ext h)
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih xi1 xi2 h; simp [ktmRen, ih _ _ h]
  · intro a b iha ihb xi1 xi2 h; simp [ktmRen, iha _ _ h, ihb _ _ h]
  · intro a b iha ihb xi1 xi2 h; simp [ktmRen, iha _ _ h, ihb _ _ h]
  · intro f s u t b ihu iht ihb xi1 xi2 h
    simp [ktmRen, ihu _ _ h, iht _ _ (upRen_ext h), ihb _ _ h]

theorem ktmRen_comp (t : KTm) :
    ∀ xi1 xi2, ktmRen xi2 (ktmRen xi1 t) = ktmRen (fun i => xi2 (xi1 i)) t := by
  refine ktmIndFull (fun t => ∀ xi1 xi2, ktmRen xi2 (ktmRen xi1 t) = ktmRen (fun i => xi2 (xi1 i)) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x xi1 xi2; rfl
  · intro s r ih xi1 xi2; simp [ktmRen, ih]
  · intro xi1 xi2; rfl
  · intro a b iha ihb xi1 xi2; simp [ktmRen, iha, ihb]
  · intro r ih xi1 xi2; simp [ktmRen, ih]
  · intro r ih xi1 xi2; simp [ktmRen, ih]
  · intro s t r ih xi1 xi2; simp [ktmRen, ih]
  · intro s t r ih xi1 xi2; simp [ktmRen, ih]
  · intro r u v ihr ihu ihv xi1 xi2
    simp only [ktmRen, ihr]
    congr 1
    · rw [ihu]; apply ktmRen_ext; intro i; cases i <;> rfl
    · rw [ihv]; apply ktmRen_ext; intro i; cases i <;> rfl
  · intro f r ih xi1 xi2; simp [ktmRen, ih]
  · intro r ih xi1 xi2; simp [ktmRen, ih]
  · intro g al v bs ihv ihbs xi1 xi2
    simp only [ktmRen, ihv]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmRenList]
        congr 1
        · rw [ihbs b (List.Mem.head _)]; apply ktmRen_ext; intro i; cases i <;> rfl
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih xi1 xi2; simp [ktmRen, ih]
  · intro a b iha ihb xi1 xi2; simp [ktmRen, iha, ihb]
  · intro a b iha ihb xi1 xi2; simp [ktmRen, iha, ihb]
  · intro f s u t b ihu iht ihb xi1 xi2
    simp only [ktmRen, ihu, ihb]
    congr 1
    rw [iht]; apply ktmRen_ext; intro i; cases i <;> rfl

theorem ktmSubst_ext (t : KTm) :
    ∀ s1 s2, (∀ i, s1 i = s2 i) → ktmSubst s1 t = ktmSubst s2 t := by
  refine ktmIndFull (fun t => ∀ s1 s2, (∀ i, s1 i = s2 i) → ktmSubst s1 t = ktmSubst s2 t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x s1 s2 h; simp [ktmSubst, h x]
  · intro s r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro s1 s2 _; rfl
  · intro a b iha ihb s1 s2 h; simp [ktmSubst, iha _ _ h, ihb _ _ h]
  · intro r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro s t r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro s t r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro r u v ihr ihu ihv s1 s2 h
    simp [ktmSubst, ihr _ _ h, ihu _ _ (upKtm_ext h), ihv _ _ (upKtm_ext h)]
  · intro f r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro g al v bs ihv ihbs s1 s2 h
    simp only [ktmSubst, ihv _ _ h]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmSubstList]
        congr 1
        · exact ihbs b (List.Mem.head _) _ _ (upKtm_ext h)
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih s1 s2 h; simp [ktmSubst, ih _ _ h]
  · intro a b iha ihb s1 s2 h; simp [ktmSubst, iha _ _ h, ihb _ _ h]
  · intro a b iha ihb s1 s2 h; simp [ktmSubst, iha _ _ h, ihb _ _ h]
  · intro f s u t b ihu iht ihb s1 s2 h
    simp [ktmSubst, ihu _ _ h, iht _ _ (upKtm_ext h), ihb _ _ h]

theorem ktmSubst_id (t : KTm) : ktmSubst KTm.var t = t := by
  refine ktmIndFull (fun t => ktmSubst KTm.var t = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rfl
  · intro s r ih; simp [ktmSubst, ih]
  · rfl
  · intro a b iha ihb; simp [ktmSubst, iha, ihb]
  · intro r ih; simp [ktmSubst, ih]
  · intro r ih; simp [ktmSubst, ih]
  · intro s t r ih; simp [ktmSubst, ih]
  · intro s t r ih; simp [ktmSubst, ih]
  · intro r u v ihr ihu ihv
    simp only [ktmSubst, ihr]
    congr 1
    · rw [ktmSubst_ext u (upKtm KTm.var) KTm.var (fun i => by cases i <;> rfl), ihu]
    · rw [ktmSubst_ext v (upKtm KTm.var) KTm.var (fun i => by cases i <;> rfl), ihv]
  · intro f r ih; simp [ktmSubst, ih]
  · intro r ih; simp [ktmSubst, ih]
  · intro g al v bs ihv ihbs
    simp only [ktmSubst, ihv]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmSubstList]
        congr 1
        · rw [ktmSubst_ext b (upKtm KTm.var) KTm.var (fun i => by cases i <;> rfl), ihbs b (List.Mem.head _)]
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih; simp [ktmSubst, ih]
  · intro a b iha ihb; simp [ktmSubst, iha, ihb]
  · intro a b iha ihb; simp [ktmSubst, iha, ihb]
  · intro f s u t b ihu iht ihb
    simp only [ktmSubst, ihu, ihb]
    congr 1
    rw [ktmSubst_ext t (upKtm KTm.var) KTm.var (fun i => by cases i <;> rfl), iht]

theorem ktmRen_as_subst (t : KTm) :
    ∀ xi, ktmRen xi t = ktmSubst (fun i => .var (xi i)) t := by
  refine ktmIndFull (fun t => ∀ xi, ktmRen xi t = ktmSubst (fun i => .var (xi i)) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x xi; rfl
  · intro s r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro xi; rfl
  · intro a b iha ihb xi; simp [ktmRen, ktmSubst, iha, ihb]
  · intro r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro s t r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro s t r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro r u v ihr ihu ihv xi
    simp only [ktmRen, ktmSubst, ihr]
    congr 1
    · rw [ihu]; apply ktmSubst_ext; intro i; cases i <;> rfl
    · rw [ihv]; apply ktmSubst_ext; intro i; cases i <;> rfl
  · intro f r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro g al v bs ihv ihbs xi
    simp only [ktmRen, ktmSubst, ihv]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmRenList, ktmSubstList]
        congr 1
        · rw [ihbs b (List.Mem.head _)]; apply ktmSubst_ext; intro i; cases i <;> rfl
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih xi; simp [ktmRen, ktmSubst, ih]
  · intro a b iha ihb xi; simp [ktmRen, ktmSubst, iha, ihb]
  · intro a b iha ihb xi; simp [ktmRen, ktmSubst, iha, ihb]
  · intro f s u t b ihu iht ihb xi
    simp only [ktmRen, ktmSubst, ihu, ihb]
    congr 1
    rw [iht]; apply ktmSubst_ext; intro i; cases i <;> rfl

theorem ktmSubst_ren (t : KTm) :
    ∀ xi sigma, ktmSubst sigma (ktmRen xi t) = ktmSubst (fun i => sigma (xi i)) t := by
  refine ktmIndFull (fun t => ∀ xi sigma, ktmSubst sigma (ktmRen xi t) = ktmSubst (fun i => sigma (xi i)) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x xi sigma; rfl
  · intro s r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro xi sigma; rfl
  · intro a b iha ihb xi sigma; simp [ktmRen, ktmSubst, iha, ihb]
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro s t r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro s t r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro r u v ihr ihu ihv xi sigma
    simp only [ktmRen, ktmSubst, ihr]
    congr 1
    · rw [ihu]; apply ktmSubst_ext; intro i; cases i <;> rfl
    · rw [ihv]; apply ktmSubst_ext; intro i; cases i <;> rfl
  · intro f r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro g al v bs ihv ihbs xi sigma
    simp only [ktmRen, ktmSubst, ihv]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmRenList, ktmSubstList]
        congr 1
        · rw [ihbs b (List.Mem.head _)]; apply ktmSubst_ext; intro i; cases i <;> rfl
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro a b iha ihb xi sigma; simp [ktmRen, ktmSubst, iha, ihb]
  · intro a b iha ihb xi sigma; simp [ktmRen, ktmSubst, iha, ihb]
  · intro f s u t b ihu iht ihb xi sigma
    simp only [ktmRen, ktmSubst, ihu, ihb]
    congr 1
    rw [iht]; apply ktmSubst_ext; intro i; cases i <;> rfl

theorem ktmRen_subst (t : KTm) :
    ∀ xi sigma, ktmRen xi (ktmSubst sigma t) = ktmSubst (fun i => ktmRen xi (sigma i)) t := by
  refine ktmIndFull (fun t => ∀ xi sigma, ktmRen xi (ktmSubst sigma t) = ktmSubst (fun i => ktmRen xi (sigma i)) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x xi sigma; rfl
  · intro s r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro xi sigma; rfl
  · intro a b iha ihb xi sigma; simp [ktmRen, ktmSubst, iha, ihb]
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro s t r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro s t r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro r u v ihr ihu ihv xi sigma
    simp only [ktmRen, ktmSubst, ihr]
    congr 1
    · rw [ihu]; apply ktmSubst_ext; intro i; cases i with
      | zero => rfl
      | succ j => simp only [upKtm, scons, ktmShift, ktmRen_comp]; apply ktmRen_ext; intro _; rfl
    · rw [ihv]; apply ktmSubst_ext; intro i; cases i with
      | zero => rfl
      | succ j => simp only [upKtm, scons, ktmShift, ktmRen_comp]; apply ktmRen_ext; intro _; rfl
  · intro f r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro g al v bs ihv ihbs xi sigma
    simp only [ktmRen, ktmSubst, ihv]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmRenList, ktmSubstList]
        congr 1
        · rw [ihbs b (List.Mem.head _)]; apply ktmSubst_ext; intro i; cases i with
          | zero => rfl
          | succ j => simp only [upKtm, scons, ktmShift, ktmRen_comp]; apply ktmRen_ext; intro _; rfl
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih xi sigma; simp [ktmRen, ktmSubst, ih]
  · intro a b iha ihb xi sigma; simp [ktmRen, ktmSubst, iha, ihb]
  · intro a b iha ihb xi sigma; simp [ktmRen, ktmSubst, iha, ihb]
  · intro f s u t b ihu iht ihb xi sigma
    simp only [ktmRen, ktmSubst, ihu, ihb]
    congr 1
    rw [iht]; apply ktmSubst_ext; intro i; cases i with
    | zero => rfl
    | succ j => simp only [upKtm, scons, ktmShift, ktmRen_comp]; apply ktmRen_ext; intro _; rfl

theorem ktmSubst_comp (t : KTm) :
    ∀ s1 s2, ktmSubst s2 (ktmSubst s1 t) = ktmSubst (fun i => ktmSubst s2 (s1 i)) t := by
  refine ktmIndFull (fun t => ∀ s1 s2, ktmSubst s2 (ktmSubst s1 t) = ktmSubst (fun i => ktmSubst s2 (s1 i)) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x s1 s2; rfl
  · intro s r ih s1 s2; simp [ktmSubst, ih]
  · intro s1 s2; rfl
  · intro a b iha ihb s1 s2; simp [ktmSubst, iha, ihb]
  · intro r ih s1 s2; simp [ktmSubst, ih]
  · intro r ih s1 s2; simp [ktmSubst, ih]
  · intro s t r ih s1 s2; simp [ktmSubst, ih]
  · intro s t r ih s1 s2; simp [ktmSubst, ih]
  · intro r u v ihr ihu ihv s1 s2
    simp only [ktmSubst, ihr]
    congr 1
    · rw [ihu]; apply ktmSubst_ext; intro i; cases i with
      | zero => rfl
      | succ j => simp [upKtm, scons, ktmShift, ktmSubst_ren, ktmRen_subst]
    · rw [ihv]; apply ktmSubst_ext; intro i; cases i with
      | zero => rfl
      | succ j => simp [upKtm, scons, ktmShift, ktmSubst_ren, ktmRen_subst]
  · intro f r ih s1 s2; simp [ktmSubst, ih]
  · intro r ih s1 s2; simp [ktmSubst, ih]
  · intro g al v bs ihv ihbs s1 s2
    simp only [ktmSubst, ihv]
    congr 1
    induction bs with
    | nil => rfl
    | cons b bs' ih =>
        simp only [ktmSubstList]
        congr 1
        · rw [ihbs b (List.Mem.head _)]; apply ktmSubst_ext; intro i; cases i with
          | zero => rfl
          | succ j => simp [upKtm, scons, ktmShift, ktmSubst_ren, ktmRen_subst]
        · exact ih (fun x hx => ihbs x (List.Mem.tail _ hx))
  · intro r ih s1 s2; simp [ktmSubst, ih]
  · intro a b iha ihb s1 s2; simp [ktmSubst, iha, ihb]
  · intro a b iha ihb s1 s2; simp [ktmSubst, iha, ihb]
  · intro f s u t b ihu iht ihb s1 s2
    simp only [ktmSubst, ihu, ihb]
    congr 1
    rw [iht]; apply ktmSubst_ext; intro i; cases i with
    | zero => rfl
    | succ j => simp [upKtm, scons, ktmShift, ktmSubst_ren, ktmRen_subst]

theorem ktmSubst0_ktmShift (a t : KTm) : ktmSubst0 a (ktmShift t) = t := by
  unfold ktmSubst0 ktmShift
  rw [ktmSubst_ren]
  exact ktmSubst_id t

theorem ktmSubst_ext_infer (t : KTm) :
    ∀ G s s1 s2,
      inferKType G t = some s →
      (∀ i, i < G.length → s1 i = s2 i) →
      ktmSubst s1 t = ktmSubst s2 t := by
  refine ktmIndFull
    (fun t => ∀ G s s1 s2, inferKType G t = some s →
      (∀ i, i < G.length → s1 i = s2 i) → ktmSubst s1 t = ktmSubst s2 t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x G s s1 s2 hinf hext
    simp only [inferKType] at hinf
    have hlt : x < G.length := List.getElem?_eq_some_iff.mp hinf |>.1
    simp [ktmSubst, hext x hlt]
  · intro s r ih G s0 s1 s2 hinf hext
    simp only [inferKType] at hinf
    split at hinf
    · cases hr : inferKType G r with
      | none => simp [hr] at hinf
      | some sr =>
          cases sr with
          | zero => simp [ktmSubst]; exact ih G .zero s1 s2 hr hext
          | _ => simp [hr] at hinf
    · simp at hinf
  · intro G s s1 s2 _ _; rfl
  · intro a b iha ihb G s0 s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases ha : inferKType G a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G b with
        | none => simp [ha, hb] at hinf
        | some sb =>
            simp [ktmSubst]
            exact ⟨iha G sa s1 s2 ha hext, ihb G sb s1 s2 hb hext⟩
  · intro r ih G s0 s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases hr : inferKType G r with
    | none => simp [hr] at hinf
    | some sr =>
        cases sr with
        | prod sa sb => simp [ktmSubst]; exact ih G (.prod sa sb) s1 s2 hr hext
        | _ => simp [hr] at hinf
  · intro r ih G s0 s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases hr : inferKType G r with
    | none => simp [hr] at hinf
    | some sr =>
        cases sr with
        | prod sa sb => simp [ktmSubst]; exact ih G (.prod sa sb) s1 s2 hr hext
        | _ => simp [hr] at hinf
  · intro s t r ih G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    split at hinf
    · cases hr : inferKType G r with
      | none => simp [hr] at hinf
      | some sr => simp [ktmSubst]; exact ih G sr s1 s2 hr hext
    · simp at hinf
  · intro s t r ih G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    split at hinf
    · cases hr : inferKType G r with
      | none => simp [hr] at hinf
      | some sr => simp [ktmSubst]; exact ih G sr s1 s2 hr hext
    · simp at hinf
  · intro r u v ihr ihu ihv G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases hr : inferKType G r with
    | none => simp [hr] at hinf
    | some sr =>
        cases sr with
        | sum sig tau =>
            simp only [hr] at hinf
            cases hu : inferKType (sig :: G) u with
            | none => simp [hu] at hinf
            | some r1 =>
                cases hv : inferKType (tau :: G) v with
                | none => simp [hu, hv] at hinf
                | some r2 =>
                    simp only [ktmSubst]
                    congr 1
                    · exact ihr G (.sum sig tau) s1 s2 hr hext
                    · apply ihu (sig :: G) r1 _ _ hu
                      intro i hi; cases i with
                      | zero => rfl
                      | succ j => simp [upKtm, scons, hext j (Nat.lt_of_succ_lt_succ hi)]
                    · apply ihv (tau :: G) r2 _ _ hv
                      intro i hi; cases i with
                      | zero => rfl
                      | succ j => simp [upKtm, scons, hext j (Nat.lt_of_succ_lt_succ hi)]
        | _ => simp [hr] at hinf
  · intro f r ih G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    split at hinf
    · cases hr : inferKType G r with
      | none => simp [hr] at hinf
      | some sr => simp [ktmSubst]; exact ih G sr s1 s2 hr hext
    · simp at hinf
  · intro r ih G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases hr : inferKType G r with
    | none => simp [hr] at hinf
    | some sr =>
        cases sr with
        | mu f => simp [ktmSubst]; exact ih G (.mu f) s1 s2 hr hext
        | _ => simp [hr] at hinf
  · intro g al v bs ihv ihbs G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    split at hinf
    · next hpre =>
      clear hpre
      cases hv : inferKType G v with
      | none => simp [hv] at hinf
      | some vt =>
          cases hbs : inferKBranches G al bs with
          | none => simp [hv, hbs] at hinf
          | some betas =>
              simp only [ktmSubst]
              congr 1
              · exact ihv G vt s1 s2 hv hext
              · have hmap : ∀ (bs0 : List KTm) (al0 betas0 : List Ty),
                    inferKBranches G al0 bs0 = some betas0 →
                    (∀ b ∈ bs0, ∀ (G : Ctx) (s : Ty) (s1 s2 : Nat → KTm),
                      inferKType G b = some s →
                      (∀ i, i < G.length → s1 i = s2 i) →
                      ktmSubst s1 b = ktmSubst s2 b) →
                    ktmSubstList (upKtm s1) bs0 = ktmSubstList (upKtm s2) bs0 := by
                  intro bs0
                  induction bs0 with
                  | nil => intros; rfl
                  | cons b bt ih =>
                      intro al0 betas0 hbs0 ihbs0
                      cases al0 with
                      | nil => simp [inferKBranches] at hbs0
                      | cons a at0 =>
                          simp only [inferKBranches] at hbs0
                          cases hb : inferKType (a :: G) b with
                          | none => simp [hb] at hbs0
                          | some beta =>
                              cases hbt : inferKBranches G at0 bt with
                              | none => simp [hb, hbt] at hbs0
                              | some betast =>
                                  simp only [ktmSubstList]
                                  congr 1
                                  · apply ihbs0 b (List.Mem.head _) (a :: G) beta _ _ hb
                                    intro i hi; cases i with
                                    | zero => rfl
                                    | succ j => simp [upKtm, scons, hext j (Nat.lt_of_succ_lt_succ hi)]
                                  · exact ih at0 betast hbt (fun x hx => ihbs0 x (List.Mem.tail _ hx))
                exact hmap bs al betas hbs ihbs
    · simp at hinf
  · intro r ih G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases hr : inferKType G r with
    | none => simp [hr] at hinf
    | some sr => simp [ktmSubst]; exact ih G sr s1 s2 hr hext
  · intro a b iha ihb G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases ha : inferKType G a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G b with
        | none => simp [ha, hb] at hinf
        | some sb => simp [ktmSubst]; exact ⟨iha G sa s1 s2 ha hext, ihb G sb s1 s2 hb hext⟩
  · intro a b iha ihb G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    cases ha : inferKType G a with
    | none => simp [ha] at hinf
    | some sa =>
        cases hb : inferKType G b with
        | none => simp [ha, hb] at hinf
        | some sb => simp [ktmSubst]; exact ⟨iha G sa s1 s2 ha hext, ihb G sb s1 s2 hb hext⟩
  · intro f s u t b ihu iht ihb G rho s1 s2 hinf hext
    simp only [inferKType] at hinf
    split at hinf
    · cases hu : inferKType G u with
      | none => simp [hu] at hinf
      | some su =>
          cases su with
          | mu f' =>
              simp only [hu] at hinf
              split at hinf
              · cases ht : inferKType (tySubst0 s f :: G) t with
                | none => simp [ht] at hinf
                | some st =>
                    cases hb : inferKType G b with
                    | none => simp [ht, hb] at hinf
                    | some sb =>
                        simp only [ktmSubst]
                        congr 1
                        · exact ihu G (.mu f') s1 s2 hu hext
                        · apply iht (tySubst0 s f :: G) st _ _ ht
                          intro i hi; cases i with
                          | zero => rfl
                          | succ j => simp [upKtm, scons, hext j (Nat.lt_of_succ_lt_succ hi)]
                        · exact ihb G sb s1 s2 hb hext
              · simp at hinf
          | _ => simp [hu] at hinf
    · simp at hinf

theorem kfmRen_ext (phi : KFm) :
    ∀ xi1 xi2, (∀ i, xi1 i = xi2 i) → kfmRen xi1 phi = kfmRen xi2 phi := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq s a b => intro xi1 xi2 h; simp [kfmRen, ktmRen_ext a _ _ h, ktmRen_ext b _ _ h]
  | sub s t a b => intro xi1 xi2 h; simp [kfmRen, ktmRen_ext a _ _ h, ktmRen_ext b _ _ h]
  | and a b iha ihb => intro xi1 xi2 h; simp [kfmRen, iha _ _ h, ihb _ _ h]
  | or a b iha ihb => intro xi1 xi2 h; simp [kfmRen, iha _ _ h, ihb _ _ h]
  | imp a b iha ihb => intro xi1 xi2 h; simp [kfmRen, iha _ _ h, ihb _ _ h]
  | forall_ s a ih => intro xi1 xi2 h; simp [kfmRen, ih _ _ (upRen_ext h)]
  | exists_ s a ih => intro xi1 xi2 h; simp [kfmRen, ih _ _ (upRen_ext h)]

theorem kfmRen_comp (phi : KFm) :
    ∀ xi1 xi2, kfmRen xi2 (kfmRen xi1 phi) = kfmRen (fun i => xi2 (xi1 i)) phi := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq s a b => intro xi1 xi2; simp [kfmRen, ktmRen_comp]
  | sub s t a b => intro xi1 xi2; simp [kfmRen, ktmRen_comp]
  | and a b iha ihb => intro xi1 xi2; simp [kfmRen, iha, ihb]
  | or a b iha ihb => intro xi1 xi2; simp [kfmRen, iha, ihb]
  | imp a b iha ihb => intro xi1 xi2; simp [kfmRen, iha, ihb]
  | forall_ s a ih =>
      intro xi1 xi2; simp only [kfmRen]; congr 1
      rw [ih]; apply kfmRen_ext; intro i; cases i <;> rfl
  | exists_ s a ih =>
      intro xi1 xi2; simp only [kfmRen]; congr 1
      rw [ih]; apply kfmRen_ext; intro i; cases i <;> rfl

theorem kfmSubst_ext (phi : KFm) :
    ∀ s1 s2, (∀ i, s1 i = s2 i) → kfmSubst s1 phi = kfmSubst s2 phi := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq s a b => intro s1 s2 h; simp [kfmSubst, ktmSubst_ext a _ _ h, ktmSubst_ext b _ _ h]
  | sub s t a b => intro s1 s2 h; simp [kfmSubst, ktmSubst_ext a _ _ h, ktmSubst_ext b _ _ h]
  | and a b iha ihb => intro s1 s2 h; simp [kfmSubst, iha _ _ h, ihb _ _ h]
  | or a b iha ihb => intro s1 s2 h; simp [kfmSubst, iha _ _ h, ihb _ _ h]
  | imp a b iha ihb => intro s1 s2 h; simp [kfmSubst, iha _ _ h, ihb _ _ h]
  | forall_ s a ih => intro s1 s2 h; simp [kfmSubst, ih _ _ (upKtm_ext h)]
  | exists_ s a ih => intro s1 s2 h; simp [kfmSubst, ih _ _ (upKtm_ext h)]

theorem kfmRen_as_subst (phi : KFm) :
    ∀ xi, kfmRen xi phi = kfmSubst (fun i => .var (xi i)) phi := by
  induction phi with
  | bot => intro _; rfl
  | top => intro _; rfl
  | eq s a b => intro xi; simp [kfmRen, kfmSubst, ktmRen_as_subst]
  | sub s t a b => intro xi; simp [kfmRen, kfmSubst, ktmRen_as_subst]
  | and a b iha ihb => intro xi; simp [kfmRen, kfmSubst, iha, ihb]
  | or a b iha ihb => intro xi; simp [kfmRen, kfmSubst, iha, ihb]
  | imp a b iha ihb => intro xi; simp [kfmRen, kfmSubst, iha, ihb]
  | forall_ s a ih =>
      intro xi; simp only [kfmRen, kfmSubst]; congr 1
      rw [ih]; apply kfmSubst_ext; intro i; cases i <;> rfl
  | exists_ s a ih =>
      intro xi; simp only [kfmRen, kfmSubst]; congr 1
      rw [ih]; apply kfmSubst_ext; intro i; cases i <;> rfl

theorem kfmSubst_comp (phi : KFm) :
    ∀ s1 s2, kfmSubst s2 (kfmSubst s1 phi) = kfmSubst (fun i => ktmSubst s2 (s1 i)) phi := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq s a b => intro s1 s2; simp [kfmSubst, ktmSubst_comp]
  | sub s t a b => intro s1 s2; simp [kfmSubst, ktmSubst_comp]
  | and a b iha ihb => intro s1 s2; simp [kfmSubst, iha, ihb]
  | or a b iha ihb => intro s1 s2; simp [kfmSubst, iha, ihb]
  | imp a b iha ihb => intro s1 s2; simp [kfmSubst, iha, ihb]
  | forall_ s a ih =>
      intro s1 s2; simp only [kfmSubst]; congr 1
      rw [ih]; apply kfmSubst_ext; intro i; cases i with
      | zero => rfl
      | succ j => simp [upKtm, scons, ktmShift, ktmSubst_ren, ktmRen_subst]
  | exists_ s a ih =>
      intro s1 s2; simp only [kfmSubst]; congr 1
      rw [ih]; apply kfmSubst_ext; intro i; cases i with
      | zero => rfl
      | succ j => simp [upKtm, scons, ktmShift, ktmSubst_ren, ktmRen_subst]

theorem kfmSubst_ext_check (phi : KFm) :
    ∀ G s1 s2,
      checkKFm G phi = true →
      (∀ i, i < G.length → s1 i = s2 i) →
      kfmSubst s1 phi = kfmSubst s2 phi := by
  induction phi with
  | bot => intros; rfl
  | top => intros; rfl
  | eq sig a b =>
      intro G s1 s2 hchk hext
      simp only [checkKFm] at hchk
      cases ha : inferKType G a with
      | none => simp [ha] at hchk
      | some sa =>
          cases hb : inferKType G b with
          | none => simp [ha, hb] at hchk
          | some sb =>
              simp [kfmSubst, ktmSubst_ext_infer a G sa s1 s2 ha hext,
                    ktmSubst_ext_infer b G sb s1 s2 hb hext]
  | sub sig tau a b =>
      intro G s1 s2 hchk hext
      simp only [checkKFm] at hchk
      cases ha : inferKType G a with
      | none => simp [ha] at hchk
      | some sa =>
          cases hb : inferKType G b with
          | none => simp [ha, hb] at hchk
          | some sb =>
              simp [kfmSubst, ktmSubst_ext_infer a G sa s1 s2 ha hext,
                    ktmSubst_ext_infer b G sb s1 s2 hb hext]
  | and a b iha ihb =>
      intro G s1 s2 hchk hext
      simp only [checkKFm, Bool.and_eq_true] at hchk
      simp [kfmSubst, iha G s1 s2 hchk.1 hext, ihb G s1 s2 hchk.2 hext]
  | or a b iha ihb =>
      intro G s1 s2 hchk hext
      simp only [checkKFm, Bool.and_eq_true] at hchk
      simp [kfmSubst, iha G s1 s2 hchk.1 hext, ihb G s1 s2 hchk.2 hext]
  | imp a b iha ihb =>
      intro G s1 s2 hchk hext
      simp only [checkKFm, Bool.and_eq_true] at hchk
      simp [kfmSubst, iha G s1 s2 hchk.1 hext, ihb G s1 s2 hchk.2 hext]
  | forall_ sig a ih =>
      intro G s1 s2 hchk hext
      simp only [checkKFm, Bool.and_eq_true] at hchk
      simp only [kfmSubst]; congr 1
      apply ih (sig :: G) _ _ hchk.2
      intro i hi; cases i with
      | zero => rfl
      | succ j => simp [upKtm, scons, hext j (Nat.lt_of_succ_lt_succ hi)]
  | exists_ sig a ih =>
      intro G s1 s2 hchk hext
      simp only [checkKFm, Bool.and_eq_true] at hchk
      simp only [kfmSubst]; congr 1
      apply ih (sig :: G) _ _ hchk.2
      intro i hi; cases i with
      | zero => rfl
      | succ j => simp [upKtm, scons, hext j (Nat.lt_of_succ_lt_succ hi)]

-- ---- Context weakening and Lemma instantiation ----

theorem ndWeakCtx {fp : Footprint} {phi : KFm} (G2 : Ctx) :
    wfCtx G2 = true →
    NDPrv fp [] [] phi →
    NDPrv fp G2 [] (kfmRen (· + G2.length) phi) := by
  induction G2 with
  | nil =>
      intro _ h
      have hid : kfmRen (· + 0) phi = phi := by
        rw [kfmRen_as_subst]
        calc kfmSubst (fun i => .var (i + 0)) phi
            = kfmSubst KTm.var phi := kfmSubst_ext phi _ _ (fun i => rfl)
          _ = phi := by
              clear h
              induction phi with
              | bot => rfl
              | top => rfl
              | eq s a b => simp [kfmSubst, ktmSubst_id]
              | sub s t a b => simp [kfmSubst, ktmSubst_id]
              | and a b iha ihb => simp [kfmSubst, iha, ihb]
              | or a b iha ihb => simp [kfmSubst, iha, ihb]
              | imp a b iha ihb => simp [kfmSubst, iha, ihb]
              | forall_ s a ih =>
                  simp only [kfmSubst]; congr 1
                  conv => rhs; rw [← ih]
                  apply kfmSubst_ext; intro i; cases i <;> rfl
              | exists_ s a ih =>
                  simp only [kfmSubst]; congr 1
                  conv => rhs; rw [← ih]
                  apply kfmSubst_ext; intro i; cases i <;> rfl
      dsimp only [List.length]; rw [hid]; exact h
  | cons rho G2' ih =>
      intro hctx h
      simp only [wfCtx, List.all_cons, Bool.and_eq_true] at hctx
      have h1 := ih hctx.2 h
      have h2 : NDPrv fp (rho :: G2') ([].map kfmShift) (kfmShift (kfmRen (· + G2'.length) phi)) :=
        NDPrv.weak hctx.1 h1
      have hren : kfmShift (kfmRen (· + G2'.length) phi) = kfmRen (· + (rho :: G2').length) phi := by
        unfold kfmShift
        rw [kfmRen_comp]
        apply kfmRen_ext
        intro i; simp [List.length_cons]; omega
      dsimp only [List.map] at h2; rw [hren] at h2; exact h2

theorem ndSubstGen {fp : Footprint} :
    ∀ G1 G2 (sub : Nat → KTm) (phi : KFm),
      wfCtx G1 = true →
      checkKFm G1 phi = true →
      NDPrv fp G1 [] phi →
      wfCtx G2 = true →
      (∀ x a, G1[x]? = some a → inferKType G2 (sub x) = some a) →
      NDPrv fp G2 [] (kfmSubst sub phi) := by
  intro G1
  induction G1 with
  | nil =>
      intro G2 sub phi _ hwf hprv hctx2 _
      have hw := ndWeakCtx G2 hctx2 hprv
      have heq : kfmRen (· + G2.length) phi = kfmSubst sub phi := by
        rw [kfmRen_as_subst]
        exact kfmSubst_ext_check phi [] _ _ hwf (fun i hi => by simp at hi)
      rwa [heq] at hw
  | cons sig G1' ih =>
      intro G2 sub phi hctx1 hwf hprv hctx2 hsub
      simp only [wfCtx, List.all_cons, Bool.and_eq_true] at hctx1
      have hfa : NDPrv fp G1' [] (.forall_ sig phi) := NDPrv.forallI hctx1.1 hprv
      have hwfa : checkKFm G1' (.forall_ sig phi) = true := by
        simp [checkKFm, hctx1.1, hwf]
      have hfaSub := ih G2 (fun x => sub (x + 1)) (.forall_ sig phi) hctx1.2 hwfa hfa hctx2
        (fun x a hnth => hsub (x + 1) a hnth)
      simp only [kfmSubst] at hfaSub
      have h0 : inferKType G2 (sub 0) = some sig := hsub 0 sig rfl
      have hinst := NDPrv.forallE h0 hfaSub
      have hcomp : kfmSubst0 (sub 0) (kfmSubst (upKtm (fun x => sub (x + 1))) phi) = kfmSubst sub phi := by
        unfold kfmSubst0
        rw [kfmSubst_comp]
        apply kfmSubst_ext
        intro i; cases i with
        | zero => rfl
        | succ j => exact ktmSubst0_ktmShift (sub 0) (sub (j + 1))
      rwa [hcomp] at hinst

theorem checkKArgs_sound (G : Ctx) :
    ∀ args gLem,
      checkKArgs G args gLem = true →
      ∀ x a, gLem[x]? = some a → inferKType G (listKtmSubst args x) = some a
  | [], [], _, x, a, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp [checkKArgs] at h
  | [], _ :: _, h, _, _, _ => by simp [checkKArgs] at h
  | arg :: args', sig :: gLem', hchk, x, a, hnth => by
      simp only [checkKArgs] at hchk
      cases hinf : inferKType G arg with
      | none => simp [hinf] at hchk
      | some sig' =>
          simp only [hinf, Bool.and_eq_true, beq_iff_eq] at hchk
          cases x with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hnth
              rcases hchk with ⟨rfl, _⟩
              subst hnth
              simpa [listKtmSubst] using hinf
          | succ x' =>
              simp only [List.getElem?_cons_succ] at hnth
              have hrest := checkKArgs_sound G args' gLem' hchk.2 x' a hnth
              simpa [listKtmSubst] using hrest

-- ---- Main Soundness Theorems ----

def EnvValid (env : List EnvEntry) : Prop :=
  ∀ e, e ∈ env → wfCtx e.ctx = true ∧ checkKFm e.ctx e.goal = true ∧ NDPrv e.fp e.ctx [] e.goal

theorem synthProof_sound (env : List EnvEntry) (henv : EnvValid env) :
    ∀ p G Delta phi fp,
      wfCtx G = true →
      synthProof env G Delta p = some (phi, fp) →
      NDPrv fp G Delta phi := by
  intro p
  induction p with
  | ax a =>
      intro G Delta phi fp hctx hsyn
      exact NDPrv.ax hctx hsyn
  | hyp idx =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hget : Delta[idx]? with
      | none => simp [hget] at hsyn
      | some psi =>
          simp only [hget, Option.some.injEq, Prod.mk.injEq] at hsyn
          rcases hsyn with ⟨rfl, rfl⟩
          exact NDPrv.hyp hctx hget
  | lemma lid args =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hget : env[lid]? with
      | none => simp [hget] at hsyn
      | some e =>
          simp only [hget] at hsyn
          split at hsyn
          · next hargs =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              have he := henv e (by have ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp hget; cases hv; exact List.getElem_mem hlt)
              have hsub := ndSubstGen e.ctx G (listKtmSubst args) e.goal
                he.1 he.2.1 he.2.2 hctx (checkKArgs_sound G args e.ctx hargs)
              exact NDPrv.weakHyp (fun _ h => False.elim (List.not_mem_nil h)) hsub
          · simp at hsyn
  | topI =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof, Option.some.injEq, Prod.mk.injEq] at hsyn
      rcases hsyn with ⟨rfl, rfl⟩
      exact NDPrv.topI hctx
  | botE k p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hk =>
          cases hp0 : synthProof env G Delta p0 with
          | none => simp [hp0] at hsyn
          | some res =>
              rcases res with ⟨p0f, fp0⟩
              cases p0f with
              | bot =>
                  simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
                  rcases hsyn with ⟨rfl, rfl⟩
                  exact NDPrv.botE hk (ih G Delta .bot fp0 hctx hp0)
              | _ => simp [hp0] at hsyn
      · simp at hsyn
  | andI p1 p2 ih1 ih2 =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hp1 : synthProof env G Delta p1 with
      | none => simp [hp1] at hsyn
      | some r1 =>
          cases hp2 : synthProof env G Delta p2 with
          | none => simp [hp1, hp2] at hsyn
          | some r2 =>
              rcases r1 with ⟨phi1, fp1⟩
              rcases r2 with ⟨phi2, fp2⟩
              simp only [hp1, hp2, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.andI (ih1 G Delta phi1 fp1 hctx hp1) (ih2 G Delta phi2 fp2 hctx hp2)
  | andE1 p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hp0 : synthProof env G Delta p0 with
      | none => simp [hp0] at hsyn
      | some res =>
          rcases res with ⟨p0f, fp0⟩
          cases p0f with
          | and a b =>
              simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.andE1 (ih G Delta (.and a b) fp0 hctx hp0)
          | _ => simp [hp0] at hsyn
  | andE2 p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hp0 : synthProof env G Delta p0 with
      | none => simp [hp0] at hsyn
      | some res =>
          rcases res with ⟨p0f, fp0⟩
          cases p0f with
          | and a b =>
              simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.andE2 (ih G Delta (.and a b) fp0 hctx hp0)
          | _ => simp [hp0] at hsyn
  | orI1 p0 psi ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hpsi =>
          cases hp0 : synthProof env G Delta p0 with
          | none => simp [hp0] at hsyn
          | some res =>
              rcases res with ⟨p0f, fp0⟩
              simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.orI1 hpsi (ih G Delta p0f fp0 hctx hp0)
      · simp at hsyn
  | orI2 phi0 p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hphi0 =>
          cases hp0 : synthProof env G Delta p0 with
          | none => simp [hp0] at hsyn
          | some res =>
              rcases res with ⟨p0f, fp0⟩
              simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.orI2 hphi0 (ih G Delta p0f fp0 hctx hp0)
      · simp at hsyn
  | orE pOr pL pR ihOr ihL ihR =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hpOr : synthProof env G Delta pOr with
      | none => simp [hpOr] at hsyn
      | some rOr =>
          rcases rOr with ⟨fOr, fp0⟩
          cases fOr with
          | or a b =>
              simp only [hpOr] at hsyn
              cases hpL : synthProof env G (a :: Delta) pL with
              | none => simp [hpL] at hsyn
              | some rL =>
                  cases hpR : synthProof env G (b :: Delta) pR with
                  | none => simp [hpL, hpR] at hsyn
                  | some rR =>
                      rcases rL with ⟨chi1, fp1⟩
                      rcases rR with ⟨chi2, fp2⟩
                      simp only [hpL, hpR] at hsyn
                      split at hsyn
                      · next heq =>
                          simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
                          rcases hsyn with ⟨rfl, rfl⟩
                          exact NDPrv.orE
                            (ihOr G Delta (.or a b) fp0 hctx hpOr)
                            (ihL G (a :: Delta) chi1 fp1 hctx hpL)
                            (ihR G (b :: Delta) chi2 fp2 hctx hpR)
                            heq
                      · simp at hsyn
          | _ => simp [hpOr] at hsyn
  | impI phi0 p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hphi0 =>
          cases hp0 : synthProof env G (phi0 :: Delta) p0 with
          | none => simp [hp0] at hsyn
          | some res =>
              rcases res with ⟨psi, fp0⟩
              simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.impI hphi0 (ih G (phi0 :: Delta) psi fp0 hctx hp0)
      · simp at hsyn
  | impE pImp pArg ihImp ihArg =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hpImp : synthProof env G Delta pImp with
      | none => simp [hpImp] at hsyn
      | some rImp =>
          cases hpArg : synthProof env G Delta pArg with
          | none => simp [hpImp, hpArg] at hsyn
          | some rArg =>
              rcases rImp with ⟨fImp, fp1⟩
              rcases rArg with ⟨a', fp2⟩
              cases fImp with
              | imp a b =>
                  simp only [hpImp, hpArg] at hsyn
                  split at hsyn
                  · next heq =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
                      rcases hsyn with ⟨rfl, rfl⟩
                      exact NDPrv.impE
                        (ihImp G Delta (.imp a b) fp1 hctx hpImp)
                        (ihArg G Delta a' fp2 hctx hpArg)
                        heq
                  · simp at hsyn
              | _ => simp [hpImp, hpArg] at hsyn
  | forallI sig p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hsig =>
          have hctx' : wfCtx (sig :: G) = true := by simp only [wfCtx] at hctx ⊢; simp only [List.all_cons, hsig, hctx, Bool.and_self]
          cases hp0 : synthProof env (sig :: G) (Delta.map kfmShift) p0 with
          | none => simp [hp0] at hsyn
          | some res =>
              rcases res with ⟨psi, fp0⟩
              simp only [hp0, Option.some.injEq, Prod.mk.injEq] at hsyn
              rcases hsyn with ⟨rfl, rfl⟩
              exact NDPrv.forallI hsig (ih (sig :: G) (Delta.map kfmShift) psi fp0 hctx' hp0)
      · simp at hsyn
  | forallE p0 t ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hp0 : synthProof env G Delta p0 with
      | none => simp [hp0] at hsyn
      | some r0 =>
          rcases r0 with ⟨f0, fp0⟩
          cases f0 with
          | forall_ sig body =>
              cases ht : inferKType G t with
              | none => simp [hp0, ht] at hsyn
              | some sig' =>
                  simp only [hp0, ht] at hsyn
                  split at hsyn
                  · next heq =>
                      simp only [beq_iff_eq] at heq; subst heq
                      simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
                      rcases hsyn with ⟨rfl, rfl⟩
                      exact NDPrv.forallE ht (ih G Delta (.forall_ sig body) fp0 hctx hp0)
                  · simp at hsyn
          | _ => simp [hp0] at hsyn
  | existsI sig body t p0 ih =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hpre =>
          simp only [Bool.and_eq_true] at hpre
          cases ht : inferKType G t with
          | none => simp [ht] at hsyn
          | some sig' =>
              cases hp0 : synthProof env G Delta p0 with
              | none => simp [ht, hp0] at hsyn
              | some r0 =>
                  rcases r0 with ⟨bodyRes, fp0⟩
                  simp only [ht, hp0] at hsyn
                  split at hsyn
                  · next heq =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at heq
                      rcases heq with ⟨rfl, heqFm⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
                      rcases hsyn with ⟨rfl, rfl⟩
                      exact NDPrv.existsI hpre.1 hpre.2 ht
                        (ih G Delta bodyRes fp0 hctx hp0) heqFm
                  · simp at hsyn
      · simp at hsyn
  | existsE psi pEx pBody ihEx ihBody =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hpsi =>
          cases hpEx : synthProof env G Delta pEx with
          | none => simp [hpEx] at hsyn
          | some rEx =>
              rcases rEx with ⟨fEx, fp1⟩
              cases fEx with
              | exists_ sig body =>
                  simp only [hpEx] at hsyn
                  split at hsyn
                  · next hsig =>
                      have hctx' : wfCtx (sig :: G) = true := by simp only [wfCtx] at hctx ⊢; simp only [List.all_cons, hsig, hctx, Bool.and_self]
                      cases hpB : synthProof env (sig :: G) (body :: Delta.map kfmShift) pBody with
                      | none => simp [hpB] at hsyn
                      | some rB =>
                          rcases rB with ⟨bodyRes, fp2⟩
                          simp only [hpB] at hsyn
                          split at hsyn
                          · next heq =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
                              rcases hsyn with ⟨rfl, rfl⟩
                              exact NDPrv.existsE hsig hpsi
                                (ihEx G Delta (.exists_ sig body) fp1 hctx hpEx)
                                (ihBody (sig :: G) (body :: Delta.map kfmShift) bodyRes fp2 hctx' hpB)
                                heq
                          · simp at hsyn
                  · simp at hsyn
              | _ => simp [hpEx] at hsyn
      · simp at hsyn
  | eqI t =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases ht : inferKType G t with
      | none => simp [ht] at hsyn
      | some sig =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at hsyn
          rcases hsyn with ⟨rfl, rfl⟩
          exact NDPrv.eqI hctx ht
  | eqE kphi pEq pSub ihEq ihSub =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      cases hpEq : synthProof env G Delta pEq with
      | none => simp [hpEq] at hsyn
      | some rEq =>
          rcases rEq with ⟨fEq, fp1⟩
          cases fEq with
          | eq sig s t =>
              simp only [hpEq] at hsyn
              split at hsyn
              · next hk =>
                  cases hpSub : synthProof env G Delta pSub with
                  | none => simp [hpSub] at hsyn
                  | some rSub =>
                      rcases rSub with ⟨subRes, fp2⟩
                      simp only [hpSub] at hsyn
                      split at hsyn
                      · next heq =>
                          simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
                          rcases hsyn with ⟨rfl, rfl⟩
                          exact NDPrv.eqE hk
                            (ihEq G Delta (.eq sig s t) fp1 hctx hpEq)
                            (ihSub G Delta subRes fp2 hctx hpSub)
                            heq
                      · simp at hsyn
              · simp at hsyn
          | _ => simp [hpEq] at hsyn
  | lem kphi =>
      intro G Delta phi fp hctx hsyn
      simp only [synthProof] at hsyn
      split at hsyn
      · next hk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hsyn
          rcases hsyn with ⟨rfl, rfl⟩
          exact NDPrv.lem hctx hk
      · simp at hsyn

-- ============================================================================
-- Part 6: Module Checking and Top-Level Soundness Bridge
-- ============================================================================

structure KThmEntry : Type where
  ctx    : Ctx
  goal   : KFm
  budget : Option Footprint
  proof  : KProof

def checkEntry (env : List EnvEntry) (e : KThmEntry) : Option EnvEntry :=
  if wfCtx e.ctx && checkKFm e.ctx e.goal then
    match synthProof env e.ctx [] e.proof with
    | some (resPhi, fpActual) =>
        if kfmEqErased resPhi e.goal then
          match e.budget with
          | none => some ⟨e.ctx, e.goal, fpActual⟩
          | some b =>
              if fpLe fpActual b then some ⟨e.ctx, e.goal, b⟩ else none
        else none
    | none => none
  else none

def checkModuleGo (env : List EnvEntry) : List KThmEntry → Bool
  | []      => true
  | e :: es =>
      match checkEntry env e with
      | some item => checkModuleGo (env ++ [item]) es
      | none      => false

def checkModule (es : List KThmEntry) : Bool :=
  checkModuleGo [] es

def EntryValid (e : KThmEntry) (fp : Footprint) : Prop :=
  wfCtx e.ctx = true ∧ checkKFm e.ctx e.goal = true ∧ NDPrv fp e.ctx [] e.goal

def ModuleValid : List KThmEntry → Prop
  | []      => True
  | e :: es =>
      (match e.budget with
       | some b => EntryValid e b
       | none   => ∃ fp, EntryValid e fp) ∧ ModuleValid es

theorem envValid_append_one {env : List EnvEntry} {item : EnvEntry}
    (henv : EnvValid env)
    (hitem : wfCtx item.ctx = true ∧ checkKFm item.ctx item.goal = true ∧ NDPrv item.fp item.ctx [] item.goal) :
    EnvValid (env ++ [item]) := by
  intro e he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with h1 | h2
  · exact henv e h1
  · subst h2; exact hitem

theorem checkEntry_sound {env : List EnvEntry} {e : KThmEntry} {item : EnvEntry}
    (henv : EnvValid env)
    (hchk : checkEntry env e = some item) :
    (wfCtx item.ctx = true ∧ checkKFm item.ctx item.goal = true ∧ NDPrv item.fp item.ctx [] item.goal) ∧
    (match e.budget with
     | some b => EntryValid e b
     | none   => ∃ fp, EntryValid e fp) := by
  unfold checkEntry at hchk
  split at hchk
  · next hpre =>
      simp only [Bool.and_eq_true] at hpre
      cases hsyn : synthProof env e.ctx [] e.proof with
      | none => simp [hsyn] at hchk
      | some res =>
          rcases res with ⟨resPhi, fpActual⟩
          simp only [hsyn] at hchk
          split at hchk
          · next heq =>
              have hnd : NDPrv fpActual e.ctx [] e.goal :=
                NDPrv.erasedEq heq (synthProof_sound env henv e.proof e.ctx [] resPhi fpActual hpre.1 hsyn)
              cases hb : e.budget with
              | none =>
                  simp only [hb, Option.some.injEq] at hchk
                  subst item
                  exact ⟨⟨hpre.1, hpre.2, hnd⟩, ⟨fpActual, ⟨hpre.1, hpre.2, hnd⟩⟩⟩
              | some b =>
                  simp only [hb] at hchk
                  split at hchk
                  · next hle =>
                      simp only [Option.some.injEq] at hchk
                      subst item
                      have hndB := NDPrv.fpMono hle hnd
                      exact ⟨⟨hpre.1, hpre.2, hndB⟩, ⟨hpre.1, hpre.2, hndB⟩⟩
                  · simp at hchk
          · simp at hchk
  · simp at hchk

theorem checkModuleGo_sound :
    ∀ es env, EnvValid env → checkModuleGo env es = true → ModuleValid es
  | [], _, _, _ => trivial
  | e :: es, env, henv, hchk => by
      simp only [checkModuleGo] at hchk
      cases he : checkEntry env e with
      | none => simp [he] at hchk
      | some item =>
          simp only [he] at hchk
          have ⟨hitem, hval⟩ := checkEntry_sound henv he
          exact ⟨hval, checkModuleGo_sound es (env ++ [item]) (envValid_append_one henv hitem) hchk⟩

theorem checkModule_sound (es : List KThmEntry) (hchk : checkModule es = true) :
    ModuleValid es :=
  checkModuleGo_sound es [] (fun _ h => False.elim (List.not_mem_nil h)) hchk

end MuPVLean
