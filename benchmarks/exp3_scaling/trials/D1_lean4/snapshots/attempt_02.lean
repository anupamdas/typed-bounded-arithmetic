import MuPVLean
open MuPVLean

def nbStep : KTm :=
  .case (.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0)))

def neg_bits (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w nbStep (.norm w)

def neg_bits_val (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w nbStep w

def _probeM : Unit := ModuleValid
def _probeInst : Unit := ndInstArgs
def _probeNil : Unit := ndFromNil
def _probeSubRefl : Unit := mkSubReflOfTy
def _probeN1a : Unit := n1_le_zero
def _probeN1b : Unit := n1_le_succ
def _probeN1c : Unit := n1_le_trans
def _probeN1d : Unit := n1_succ_le_mono
def _probePrec : Unit := kfmPrec

theorem _unfold_defs : (fList tyTwo, tyTwo, tyW2, fN1, tyN1) = (Ty.zero, Ty.zero, Ty.zero, Ty.zero, Ty.zero) := by
  dsimp [fList, tyTwo, tyW2, fN1, tyN1]

theorem _unfold_tms : (ktmFF, ktmTT, ktmNil tyTwo, ktmCons tyTwo (.var 0) (.var 1)) = (KTm.unit, KTm.unit, KTm.unit, KTm.unit) := by
  dsimp [ktmFF, ktmTT, ktmNil, ktmCons, tyTwo, tyW2, fList]

theorem _unfold_prec : kfmPrec (.var 0) (.var 1) = KFm.bot := by
  dsimp [kfmPrec]

theorem _test_norm_bound :
    checkModule [⟨[tyW2], .eq tyW2 (neg_bits (.var 0)) (neg_bits (.var 0)), some .muIPV, .eqI (neg_bits (.var 0))⟩] = true := rfl

theorem _test_val_bound :
    checkModule [⟨[tyW2], .eq tyW2 (neg_bits_val (.var 0)) (neg_bits_val (.var 0)), some .muIPV, .eqI (neg_bits_val (.var 0))⟩] = true := rfl

def nilArg : KTm := .inl .one (.prod tyTwo tyW2) .unit
def nilBnd : KTm := .norm (.in_ (fList tyTwo) nilArg)
def nilMapped1 : KTm := .map (fList tyTwo) [tyW2] nilArg [.iter (fList tyTwo) tyW2 (.var 0) nbStep (ktmShift 1 nilBnd)]
def nilRhs1 : KTm := ktmSubst (scons nilMapped1 KTm.var) nbStep

theorem _test_i1_A :
    checkModule [⟨[], .eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep nilBnd) nilRhs1, some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep nilBnd)⟩] = true := rfl

theorem _test_i1_B :
    checkModule [⟨[], .imp (kfmPrec nilRhs1 nilBnd) (.eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep nilBnd) nilRhs1), some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep nilBnd)⟩] = true := rfl

theorem _test_i1_C :
    checkModule [⟨[], .imp (.sub tyN1 tyN1 (.norm nilRhs1) nilBnd) (.eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep nilBnd) nilRhs1), some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep nilBnd)⟩] = true := rfl

theorem _test_i1_D :
    checkModule [⟨[], .imp (.sub tyN1 tyN1 (.norm nilRhs1) (.norm nilBnd)) (.eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep nilBnd) nilRhs1), some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep nilBnd)⟩] = true := rfl
