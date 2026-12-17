import MuPVLean
open MuPVLean

def _probe_mkN1Ind : Unit := mkN1Ind

theorem _chk_s1 : checkKAxiom [.one] (.s1 (.var 0)) = none := by dsimp [checkKAxiom]
theorem _chk_s1_w : checkKAxiom [tyW2] (.s1 (.var 0)) = none := by dsimp [checkKAxiom]
theorem _chk_s2 : checkKAxiom [tyTwo, tyW2] (.s2 (.var 1) (.var 0) (.var 1)) = none := by dsimp [checkKAxiom]
theorem _chk_s2_p : checkKAxiom [.prod tyTwo tyW2, tyTwo, tyW2] (.s2 (.var 0) (.var 1) (.var 2)) = none := by dsimp [checkKAxiom]
theorem _chk_s3R : checkKAxiom [tyW2, .prod tyTwo tyW2] (.s3R .one (.var 0) (.var 1)) = none := by dsimp [checkKAxiom]
theorem _chk_s3R_sum : checkKAxiom [.sum .one (.prod tyTwo tyW2), .prod tyTwo tyW2] (.s3R .one (.var 0) (.var 1)) = none := by dsimp [checkKAxiom]
theorem _chk_subInd : checkKAxiom [tyW2] (.subInd .intuitionistic tyW2 (.var 0) (.eq tyW2 (.var 0) (.var 0))) = none := by dsimp [checkKAxiom]
