import MuPVLean
open MuPVLean

def prune_right (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    (.norm t)

def prune_right_alt (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    t

def left_depth (t : KTm) : KTm :=
  .iter fPureTree tyN1 t
    (.case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0))))
    (.norm t)

private def _dbg_fpt (h : fPureTree = .zero) : Unit := by unfold fPureTree at h; exact h
private def _dbg_klf (h : ktmLeaf = .unit) : Unit := by unfold ktmLeaf at h; exact h
private def _dbg_knd (a b : KTm) (h : ktmNode a b = .unit) : Unit := by unfold ktmNode at h; exact h

private def _dbg_i1 (G : Ctx) (f t : Ty) (w s b : KTm) (h : checkKAxiom G (.i1 f t w s b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_d3L (G : Ctx) (sig : Ty) (s u v : KTm) (h : checkKAxiom G (.d3BetaL sig s u v) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_d4 (G : Ctx) (f : Ty) (w : KTm) (h : checkKAxiom G (.d4Beta f w) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_d5p (G : Ctx) (s1 s2 : Ty) (al : List Ty) (vs : List KTm) (a b : KTm) (h : checkKAxiom G (.d5Prod s1 s2 al vs a b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_d5sr (G : Ctx) (s1 s2 : Ty) (al : List Ty) (vs : List KTm) (b : KTm) (h : checkKAxiom G (.d5SumR s1 s2 al vs b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_d5m (G : Ctx) (f : Ty) (al : List Ty) (vs : List KTm) (w : KTm) (h : checkKAxiom G (.d5Mu f al vs w) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_s1 (G : Ctx) (x : KTm) (h : checkKAxiom G (.s1 x) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_s2 (G : Ctx) (a b c : KTm) (h : checkKAxiom G (.s2 a b c) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_s3L (G : Ctx) (t : Ty) (a b : KTm) (h : checkKAxiom G (.s3L t a b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_s4 (G : Ctx) (f : Ty) (a b : KTm) (h : checkKAxiom G (.s4 f a b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_s5nm (G : Ctx) (a b : KTm) (h : checkKAxiom G (.s5NormMono a b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n2u (G : Ctx) (h : checkKAxiom G .n2Unit = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n2p (G : Ctx) (a b : KTm) (h : checkKAxiom G (.n2Pair a b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n2il (G : Ctx) (t : Ty) (a : KTm) (h : checkKAxiom G (.n2Inl t a) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n2ir (G : Ctx) (t : Ty) (b : KTm) (h : checkKAxiom G (.n2Inr t b) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n2in (G : Ctx) (f : Ty) (w : KTm) (h : checkKAxiom G (.n2In f w) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n1az (G : Ctx) (a : KTm) (h : checkKAxiom G (.n1AddZero a) = none) : Unit := by unfold checkKAxiom at h; exact h
private def _dbg_n1as (G : Ctx) (a b : KTm) (h : checkKAxiom G (.n1AddSucc a b) = none) : Unit := by unfold checkKAxiom at h; exact h

private example : checkModule [{
  ctx := [tyPureTree],
  goal := .eq tyPureTree (prune_right (.var 0)) (prune_right (.var 0)),
  budget := some Footprint.muIPV,
  proof := .eqI (prune_right (.var 0))
}] = false := rfl

private example : checkModule [{
  ctx := [tyPureTree],
  goal := .eq tyPureTree (prune_right_alt (.var 0)) (prune_right_alt (.var 0)),
  budget := some Footprint.muIPV,
  proof := .eqI (prune_right_alt (.var 0))
}] = false := rfl
