import MuPVLean
open MuPVLean

#reduce checkKAxiom [tyN1] (.n1AddZero (.var 0))
#reduce checkKAxiom [tyN1, tyN1] (.n1AddSucc (.var 0) (.var 1))
#reduce checkKAxiom [tyN1, tyN1] (.s3L .one (.inl .one tyN1 .unit) .unit)
#reduce checkKAxiom [tyN1, tyN1] (.s3R .one (.inr .one tyN1 (.var 0)) (.var 1))
#reduce checkKAxiom [tyN1, tyN1] (.s4 fN1 (.var 0) (.inr .one tyN1 (.var 1)))
#reduce checkKAxiom [tyN1] (.n2Unit)
#reduce checkKAxiom [tyN1] (.n2Inl tyN1 .unit)
#reduce checkKAxiom [tyN1] (.n2Inr .one (.var 0))
#check @n1_succ_le_inv
#check @n1_le_succ_inv
#check @n1_succ_inj
#check @n1_add_le_mono_l
#check @n1_add_le_mono_r
#check @n1_add_le_mono
#check @n1_le_refl

def zero_sq_le_imp_entry : KThmEntry :=
  { ctx := [tyN1]
  , goal := (KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0)).imp (KFm.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0))
  , budget := some Footprint.muIPV
  , proof := KProof.impI (KFm.sub tyN1 tyN1 ktmZeroN1 (.var 0))
      (KProof.eqE (KFm.sub tyN1 tyN1 (.var 0) (.var 1))
        (mkEqSym tyN1 (.mul ktmZeroN1 ktmZeroN1) (KProof.ax (.n1MulZero ktmZeroN1)))
        (KProof.hyp 0)) }

def zero_sq_le : NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0)) :=
  NDPrv.impE (checkSingle_sound zero_sq_le_imp_entry Footprint.muIPV rfl (by rfl)) n1_le_zero rfl

def _probe_err : Nat := "probe"
