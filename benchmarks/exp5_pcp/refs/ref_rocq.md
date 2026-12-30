# Direct Rocq (`MuPV`) Formalization Reference

You are working directly in Rocq (`Coq 8.18.0`) over the deep embedding in `MuPV`:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
You **MUST NOT** import `ExamplesFP`, `SerializationFP`, `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `CookLevin`, `KarpLipton`, or `PKFrege`, and must use **zero axioms** (`Admitted`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden).

## 1. De Bruijn Contexts, Sorts, and Canonical Terms
- Context `G : ctx := list ty`. Parameters `(p0 : S0) (p1 : S1)` correspond to `[S0; S1]` with `TmVar 0 = p0`, `TmVar 1 = p1`, etc. Entering any inner binder (`TmCase`, `TmIter` step, `FmForall`, `FmExists`, `FmBForallSub`, `FmBExistsPrec`, etc.) binds `TmVar 0` and shifts outer variables by `+1` (`tm_shift`, `fm_shift`).
- **Canonical Sorts (`Types.v`)**: `TyZero`, `TyOne`, `TyVar n`, `TySum a b`, `TyProd a b`, `TyMu F`, `TyTwo`, `TyN1`, `TyList a`, `TyW2`, `TyPureTree`.
- **Canonical Terms (`Terms.v` / `BasicTheory.v`)**:
  - `TmVar n`, `TmAbsurd s r`, `TmUnit`, `TmPair a b`, `TmFst r`, `TmSnd r`, `TmInl a b r`, `TmInr a b r`, `TmCase r u v`, `TmIn F r`, `TmOut r`, `TmMap G v bs`, `TmNorm r`, `TmAdd m n`, `TmMul m n`, `TmIter F sig u step bound`
  - Helpers already defined:
    - `TmFF := TmInl TyOne TyOne TmUnit`, `TmTT := TmInr TyOne TyOne TmUnit`
    - `FN1`, `TmZeroN1`, `TmSucc n`, `FList a`, `TmNil a`, `TmCons a h t`
    - `FPureTree`, `TmLeaf`, `TmNode l r`
  - **Crucial `TmIter` semantics**: `TmIter F sig u step bound` iterates `step` (typed in `ty_subst0 sig F :: G`, referencing recursive step results via `TmVar 0` and outer context via `>= 1`!) over `u : TyMu F`, guarded by `(I1)`: `FmSub TyN1 TyN1 (TmNorm cand) (TmNorm bound)` where `cand := iter_step_cand F sig v step bound`.
  - **Remember**: Every definable function `f : tm -> tm` MUST act structurally as an object-level `tm` macro (shifting parameters cleanly under binders with `tm_shift` / `tm_ren` so `tm_subst (scons a0 ...) (f (TmVar 0) ...) = f a0 ...` holds by `reflexivity`).

## 2. Formulas & Proof Judgments
- **Formulas (`Formulas.v`)**: `FmBot`, `FmTop`, `FmEq sig s t`, `FmSub sig tau s t`, `FmAnd a b`, `FmOr a b`, `FmImp a b`, `FmForall sig body`, `FmExists sig body`, `FmNot phi`, `FmIff a b`, `FmPrec s t` (`FmSub TyN1 TyN1 (TmNorm s) (TmNorm t)`), `FmBForallPrec sig t phi`, `FmBExistsPrec sig t phi`.
- **Judgments (`ProofSystems.v` / `KernelChecker.v`)**:
  - `[IPV]` (`fp_muIPV`): `muIPV_prv G phi` (`fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |} G phi`). Uses `muPV_axiom Intuitionistic` + `hilbert_prv Intuitionistic`.
  - `[PV]` (`fp_muPV`): `muPV_prv G phi` (`fp_prv {| kfp_mode := Classical; kfp_tier := Tier_Delta0 |} G phi`). Allows `H_LEM` / `ND_LEM`.
  - `[IS12]` (`fp_muIS12`): `hilbert_prv Intuitionistic (muISi2_sub_axiom 1) G phi` (`fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |} G phi`). Uses `Ax_ISi2Sub_Ind` on positive prenex `is_SigmaPrecPos 1 phi` formulas (or `KAx_ISi2_Ind 1 tau u phi` in `KernelChecker.v`; NO `LEM`).
  - `[S12]` (`fp_muS12`): `hilbert_prv Classical (muSi2_sub_axiom 1) G phi` (`fp_prv {| kfp_mode := Classical; kfp_tier := Tier_Si2 1 |} G phi`). Uses `Ax_Si2Sub_Ind` on `is_SigmaPrec 1 phi` (or `KAx_Si2_Ind 1 tau u phi` in `KernelChecker.v`) and allows `H_LEM`/`ND_LEM`/`KP_Lem`.

## 3. Two Valid Proof Routes (Pick Whichever Is Fastest/Smallest!)
- **Route A (`BasicTheory.v` Natural Deduction combinators)**:
  - `prv_to_ipv : Forall (wf_fm G) Delta -> muIPV_prv G phi -> muIPV_nd G Delta phi`
  - `ipv_to_prv : muIPV_nd G [] phi -> muIPV_prv G phi`
  - `nd_to_hilbert` / `prop_A_2_hilbert_nd_nil` (for `[PV]` and `[IS12]`)
  - Combinators in `BasicTheory.v`: `nd_eq_sym`, `ipv_eq_trans`, `nd_cut`, `nd_weaken1`, `nd_from_nil`, `nd_iff_intro`, `nd_iff_l`, `nd_iff_r`, `sub_refl_nd`, `sub_refl_gen_nd`, `n1_ind_prv`, `n1_ind_apply`, `lemma_3_8_b_list_ind`, `gen_list_ind_nd`, `lemma_3_8_c_tree_ind`, plus `N1` arithmetic lemmas (`add_zero_r_prv`, `add_succ_r_prv`, `add_comm_prv`, `add_assoc_prv`, `le_add_l_prv`, `le_add_r_prv`, `add_le_mono_l_prv`, `add_le_mono_r_prv`, `norm_ZeroN1_eq_Nil_nd`, `norm_Succ_eq_nd`, `norm_Cons_eq_nd`).
  - Or Route B (`KernelChecker.v` `check_module_sound`): build `kthm_entry` list (`ktm`/`kfm`/`kproof`/`kaxiom`) and prove `apply check_module_sound; vm_compute; reflexivity.` (`module_valid`), then extract `entry_valid e fp`! (And in Rocq `[IS12]`, note you can also use `hilbert_lift_ax` or `check_module_sound` with `KAx_ISi2_Ind 1 ...` or in `[S12]` with `KAx_Si2_Ind 1 ...`!)

## 4. Verification
Write your solution in `<trial_dir>/Solution.v` with exact required symbol names, then run:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py <trial_dir>
```
