import MuPVLean
open MuPVLean

def nbStep : KTm :=
  .case (.var 0)
    (ktmNil tyTwo)
    (ktmCons tyTwo (.case (.fst (.var 0)) ktmTT ktmFF) (.snd (.var 0)))

def neg_bits_n1 (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w nbStep (.norm w)

def neg_bits_val (w : KTm) : KTm :=
  .iter (fList tyTwo) tyW2 w nbStep w

def _p_ktmShift : Unit := ktmShift
def _p_tyShift : Unit := tyShift
def _p_checkKTm : Unit := checkKTm

theorem _test_n1_bound :
    checkModule [⟨[tyW2], .eq tyW2 (neg_bits_n1 (.var 0)) (neg_bits_n1 (.var 0)), some .muIPV, .eqI (neg_bits_n1 (.var 0))⟩] = true := rfl

theorem _test_val_bound :
    checkModule [⟨[tyW2], .eq tyW2 (neg_bits_val (.var 0)) (neg_bits_val (.var 0)), some .muIPV, .eqI (neg_bits_val (.var 0))⟩] = true := rfl

def nilArg : KTm := .inl .one (.prod tyTwo tyW2) .unit

-- Test i1 with tyN1 bound
def bN1 : KTm := .norm (.in_ (fList tyTwo) nilArg)
def mapN1 : KTm := .map (fList tyTwo) [tyW2] nilArg [.iter (fList tyTwo) tyW2 (.var 0) nbStep bN1]
def rhsN1 : KTm := ktmSubst (scons mapN1 KTm.var) nbStep

theorem _test_i1_n1_uncond :
    checkModule [⟨[], .eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep bN1) rhsN1, some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep bN1)⟩] = true := rfl

theorem _test_i1_n1_cond_sub :
    checkModule [⟨[], .imp (.sub tyN1 tyN1 (.norm rhsN1) bN1) (.eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep bN1) rhsN1), some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep bN1)⟩] = true := rfl

-- Test i1 with targetTy bound
def bVal : KTm := .in_ (fList tyTwo) nilArg
def mapVal : KTm := .map (fList tyTwo) [tyW2] nilArg [.iter (fList tyTwo) tyW2 (.var 0) nbStep bVal]
def rhsVal : KTm := ktmSubst (scons mapVal KTm.var) nbStep

theorem _test_i1_val_uncond :
    checkModule [⟨[], .eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep bVal) rhsVal, some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep bVal)⟩] = true := rfl

theorem _test_i1_val_cond_prec :
    checkModule [⟨[], .imp (kfmPrec rhsVal bVal) (.eq tyW2 (.iter (fList tyTwo) tyW2 (.in_ (fList tyTwo) nilArg) nbStep bVal) rhsVal), some .muIPV,
      .ax (.i1 (fList tyTwo) tyW2 nilArg nbStep bVal)⟩] = true := rfl

-- Test d3BetaL, d5SumL, d5One
theorem _test_d3L :
    checkModule [⟨[], .eq tyW2 (.case (.inl .one (.prod tyTwo tyW2) .unit) (ktmNil tyTwo) (ktmNil tyTwo)) (ktmNil tyTwo), some .muIPV,
      .ax (.d3BetaL (.prod tyTwo tyW2) .unit (ktmNil tyTwo) (ktmNil tyTwo))⟩] = true := rfl

theorem _test_d5SumL :
    checkModule [⟨[], .eq (.sum .one (.prod tyTwo tyW2))
      (.map (fList tyTwo) [tyW2] nilArg [.var 0])
      (.inl .one (.prod tyTwo tyW2) (.map .one [tyW2] .unit [.var 0])), some .muIPV,
      .ax (.d5SumL .one (.prod (tyShift tyTwo) (.var 0)) [tyW2] [.var 0] .unit)⟩] = true := rfl
