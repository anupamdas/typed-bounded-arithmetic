import MuPVLean
open MuPVLean

def prune_right (t : KTm) : KTm :=
  .iter fPureTree tyPureTree t
    (.case (.var 0) ktmLeaf (ktmNode (.fst (.var 0)) ktmLeaf))
    (.norm t)

def left_depth (t : KTm) : KTm :=
  .iter fPureTree tyN1 t
    (.case (.var 0) ktmZeroN1 (ktmSucc (.fst (.var 0))))
    (.norm t)

private def _pEntry : KThmEntry := {}
private def _pAx (a : KAxiom) : Nat := match a with
private def _pPr (p : KProof) : Nat := match p with
private def _pIter : Unit := KTm.iter
private def _pMap : Unit := KTm.map
private def _pI1 : Unit := KAxiom.i1
private def _pCSS : Unit := checkSingle_sound
private def _pCMS : Unit := checkModule_sound
private def _pMV : Unit := ModuleValid
private def _pPTI : Unit := mkPureTreeInd
private def _pES : Unit := mkEqSym
private def _pET : Unit := mkEqTrans
private def _pCong : Unit := mkCong
private def _pSC : Unit := mkSumCases
private def _pSR : Unit := mkSubReflOfTy
private def _pN1I : Unit := mkN1Ind
private def _pNIA : Unit := ndInstArgs
private def _pNFN : Unit := ndFromNil
private def _pLZ : Unit := n1_le_zero
private def _pLS : Unit := n1_le_succ
private def _pLT : Unit := n1_le_trans
private def _pSLM : Unit := n1_succ_le_mono
private def _pAZ : Unit := n1_add_zero_r
private def _pAS : Unit := n1_add_succ_r
private def _pSubst : Unit := ktmSubst
private def _pScons : Unit := scons
