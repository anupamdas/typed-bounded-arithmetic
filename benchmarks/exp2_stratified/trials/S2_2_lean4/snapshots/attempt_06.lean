import MuPVLean
open MuPVLean

private def _dbg_isc (f sig : Ty) (v t b : KTm) (h : iterStepCand f sig v t b = .unit) : Unit := by
  unfold iterStepCand at h; dsimp only at h; exact h

private def _dbg_d4 (G : Ctx) (f : Ty) (w : KTm) (h : checkKAxiom G (.d4Beta f w) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_d5p (G : Ctx) (s1 s2 : Ty) (al : List Ty) (vs : List KTm) (a b : KTm) (h : checkKAxiom G (.d5Prod s1 s2 al vs a b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_d5sr (G : Ctx) (s1 s2 : Ty) (al : List Ty) (vs : List KTm) (b : KTm) (h : checkKAxiom G (.d5SumR s1 s2 al vs b) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_d5m (G : Ctx) (f : Ty) (al : List Ty) (vs : List KTm) (w : KTm) (h : checkKAxiom G (.d5Mu f al vs w) = none) : Unit := by
  unfold checkKAxiom at h; dsimp only at h; exact h

private def _dbg_s1 (G : Ctx) (x : KTm) (h : checkKAxiom G (.s1 x) = none) : Unit := by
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

private def _dbg_pti (u : KTm) (phi : KFm) (pL pN : KProof) (h : mkPureTreeInd u phi pL pN = none) : Unit := by
  unfold mkPureTreeInd at h; dsimp only at h; exact h

private def _dbg_cong (r : Ty) (tmpl s : KTm) (p : KProof) (h : mkCong r tmpl s p = .topI) : Unit := by
  unfold mkCong at h; dsimp only at h; exact h

private def _dbg_sym (s : Ty) (tm : KTm) (p : KProof) (h : mkEqSym s tm p = .topI) : Unit := by
  unfold mkEqSym at h; dsimp only at h; exact h

private def _dbg_tr (s : Ty) (tm : KTm) (p1 p2 : KProof) (h : mkEqTrans s tm p1 p2 = .topI) : Unit := by
  unfold mkEqTrans at h; dsimp only at h; exact h
