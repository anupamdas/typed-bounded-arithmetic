import MuPVLean
open MuPVLean

private def _dbg_d5v (G : Ctx) (al : List Ty) (vs : List KTm) (n : Nat) (r : KTm) (h : checkKAxiom G (.d5Var al vs n r) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_s2 (G : Ctx) (a b c : KTm) (h : checkKAxiom G (.s2 a b c) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_s3L (G : Ctx) (t : Ty) (a b : KTm) (h : checkKAxiom G (.s3L t a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_s4 (G : Ctx) (f : Ty) (a b : KTm) (h : checkKAxiom G (.s4 f a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_s5t (G : Ctx) (a b c : KTm) (h : checkKAxiom G (.s5Trans a b c) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_s5nm (G : Ctx) (a b : KTm) (h : checkKAxiom G (.s5NormMono a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2u (G : Ctx) (h : checkKAxiom G .n2Unit = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2p (G : Ctx) (a b : KTm) (h : checkKAxiom G (.n2Pair a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2il (G : Ctx) (t : Ty) (a : KTm) (h : checkKAxiom G (.n2Inl t a) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2ir (G : Ctx) (t : Ty) (b : KTm) (h : checkKAxiom G (.n2Inr t b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n2in (G : Ctx) (f : Ty) (w : KTm) (h : checkKAxiom G (.n2In f w) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n1az (G : Ctx) (a : KTm) (h : checkKAxiom G (.n1AddZero a) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_n1as (G : Ctx) (a b : KTm) (h : checkKAxiom G (.n1AddSucc a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _ndImpE : Unit := @NDPrv.impE
private def _ndForallI : Unit := @NDPrv.forallI
private def _ndForallE : Unit := @NDPrv.forallE
private def _ndAndI : Unit := @NDPrv.andI
private def _ndEqI : Unit := @NDPrv.eqI
