# Direct Lean 4 (`MuPVLean`) Formalization Reference

You are working directly in Lean 4 (`v4.37.0`) over `MuPVLean` (a verified, zero-axiom Lean 4 port of `KernelChecker.v` and Section 3.3 `BasicTheory`):
```lean
import MuPVLean
open MuPVLean
```
Put all required definitions and theorems in root namespace of `<trial_dir>/Solution.lean` (do **NOT** wrap them inside `namespace Solution`).
You **MUST NOT** use `sorry`, `admit`, `axiom`, `constant`, `opaque`, `unsafe`, `partial`, `@[extern]`, `implemented_by`, `native_decide`, or `Lean.ofReduceBool`.

## 1. De Bruijn Contexts, Sorts, and Canonical Terms (`MuPVLean.Kernel` & `MuPVLean.Basic`)
- `Ctx := List Ty`. Top-level context `[S0, S1, ...]` binds `.var 0` to `S0`, `.var 1` to `S1`, etc. Entering any inner binder (`.case`, `.map` branch, `.iter` step, `.forall_`, `.exists_`, `kfmBExistsPrec`) pushes `.var 0` and shifts outer variables up by `+1` (`ktmShift`, `kfmShift`).
- **Types (`Ty`)**: `.zero`, `.one`, `.var n`, `.sum a b`, `.prod a b`, `.mu body`, and closed aliases `tyTwo`, `fN1`, `tyN1`, `fList α`, `tyList α`, `tyW2`, `fPureTree`, `tyPureTree`.
- **Terms (`KTm`)**: `.var n`, `.absurd s r`, `.unit`, `.pair a b`, `.fst r`, `.snd r`, `.inl s t r`, `.inr s t r`, `.case r u v`, `.in_ f r`, `.out r`, `.map g alphas v bs`, `.norm r`, `.add m n`, `.mul m n`, `.iter fBody targetTy scrut step bound`.
- **Canonical `KTm` constructors (`MuPVLean.Basic`)**:
  - `ktmFF`, `ktmTT`, `ktmZeroN1`, `ktmSucc n`, `ktmNat k`, `ktmNil α`, `ktmCons α h t`, `ktmLeaf`, `ktmNode l r`.
- **Macro requirement**: Every exported function `fn : KTm -> KTm` MUST act as a genuine object-level `KTm` macro (never pattern-match on `KTm` constructors!), so `ktmSubst (scons c0 ...) (fn (.var 0) ...) = fn c0 ...` reduces by `rfl`.
  - When building a `KTm` macro taking parameters `a, b`, remember that inside `.case r u v` (both branches) and `.iter ... scrut step bound` (`step`), free outer variables shift by `+1` (`ktmShift`!).

## 2. Formulas, Footprints & Kernel Judgments
- **`KFm`**: `.bot`, `.top`, `.eq sig s t`, `.sub sig tau s t`, `.and a b`, `.or a b`, `.imp a b`, `.forall_ sig body`, `.exists_ sig body`, plus `kfmNot`, `kfmIff`, `kfmBForallSub`, `kfmBExistsSub`, `kfmPrec s t`, `kfmBForallPrec sig t phi`, `kfmBExistsPrec sig t phi`.
- **Footprints**:
  - `Footprint.muIPV` = `⟨.intuitionistic, .delta0⟩`
  - `Footprint.muPV` = `⟨.classical, .delta0⟩`
  - `Footprint.muISi2 1` = `⟨.intuitionistic, .si2 1⟩` (constructive $\Sigma^{\prec,+}_1$ induction via `.isi2Ind 1 tau u phi`; `.lem` disallowed!)
  - `Footprint.muSi2 1` = `⟨.classical, .si2 1⟩` (classical $\Sigma^{\prec}_1$ induction via `.si2Ind 1 tau u phi`; `.lem` allowed!)
- **Judgment (`NDPrv`)**:
  `NDPrv fp ctx [] goal` (closed under hypotheses `[]`). Wait: `NDPrv` rules include `.ax`, `.hyp`, `.topI`, `.botE`, `.andI`, `.andE1`, `.andE2`, `.orI1`, `.orI2`, `.orE`, `.impI`, `.impE`, `.forallI`, `.forallE`, `.existsI`, `.existsE`, `.eqI`, `.eqE`, `.lem` (`Footprint.muPV`), `.weak`, `.weakHyp`, `.fpMono`, `.erasedEq`.

## 3. Fastest Proof Engineering in `MuPVLean` (`KProof` + `checkModule_sound` / `checkSingle_sound`)
Instead of manually constructing `NDPrv` derivation trees with explicit `wfCtx`/`checkKFm` side-proofs, you can construct computable **`KProof`** terms (or build a `List KThmEntry`) and close goals in one line by computation (`rfl`) via:
- `checkSingle_sound (e : KThmEntry) (b : Footprint) (hb : e.budget = some b) (hchk : checkModule [e] = true) : NDPrv b e.ctx [] e.goal`
- `checkModule_sound (es : List KThmEntry) (hchk : checkModule es = true) : ModuleValid es` (allows chaining `.lemma lid args` across entries!)
- `ndInstArgs` & `ndFromNil` (`MuPVLean.Basic`) for instantiating existing `NDPrv` lemmas (e.g., `n1_add_zero_r`, `n1_add_succ_r`, `n1_add_comm`, `n1_le_succ`, `n1_le_zero`, `n1_le_trans`, `n1_succ_le_mono`) at concrete `KTm` arguments!
- **`Basic.lean` `KProof` combinators**:
  - `mkEqSym sig s pEq`, `mkEqTrans sig s p1 p2`, `mkCong rho template s pEq`
  - `mkSumCases sig tau scrut motive pL pR`, `mkTwoCases scrut motive pFF pTT` (proves `motive[scrut]` from `pFF : motive[ktmFF]` and `pTT : motive[ktmTT]` in same `G, Delta`!)
  - `mkSubReflOfTy sig tm` (returns `Option KProof` proving `tm <= tm`)
  - `mkN1Ind u phi pBase pSucc` (`pSucc` has `Hyp 0 = phi[k]`, `Var 0 = k`)
  - `mkListInd elemTy u phi pNil pCons` (`Var 1 = h`, `Var 0 = t`, `Hyp 0 = phi[t]`)
  - `mkPureTreeInd u phi pLeaf pNode` (`Var 1 = l`, `Var 0 = r`, `Hyp 1 = phi[l]`, `Hyp 0 = phi[r]`)
  - `(KAxiom` constructors include `.d1One`, `.d2Fst`, `.d2Snd`, `.d3BetaL`, `.d3BetaR`, `.d4Beta`, `.s3L`, `.s3R`, `.s4`, `.s5Trans`, `.s5NormMono`, `.n2Unit`, `.n2Pair`, `.n2Inl`, `.n2Inr`, `.n2In`, `.i1`, `.subInd`, `.isi2Ind 1 tau u phi`, `.si2Ind 1 tau u phi`.)
- Keep theorem budgets minimal (`Footprint.muIPV` / `Footprint.muPV` / `Footprint.muISi2 1` / `Footprint.muSi2 1`).

## 4. Verification
Run:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py <trial_dir>
```
