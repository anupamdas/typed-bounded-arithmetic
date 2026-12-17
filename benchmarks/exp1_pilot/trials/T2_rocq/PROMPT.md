# Task T2 (T2_rocq): Binary NOR-Tree Mirroring & Evaluation Invariance (`[IPV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_rocq`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_rocq.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_rocq/Solution.v`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.v` with `From Coq Require Import Bool Arith Lia List. Import ListNotations. From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_rocq
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
With `bnor(x, y) := bnot(bor(x, y))` over binary trees `PureTree = mu X. 1 + X * X` (`leaf`, `node(l, r)`):
1. Define `swap_tree(t : PureTree) : PureTree` recursively reversing left/right subtrees at every `node`.
2. Define `eval_nor(v : Two, t : PureTree) : Two` recursively evaluating a uniform leaf bit `v` with `bnor` at internal nodes.

Prove all 5 theorems inside **intuitionistic `[IPV]`**:
1. `swap_tree_leaf` (`ctx = []`): `swap_tree(leaf) = leaf`.
2. `swap_tree_node` (`ctx = [PureTree, PureTree]` for `(l, r)`): `swap_tree(node(l, r)) = node(swap_tree(r), swap_tree(l))`.
3. `eval_nor_leaf` (`ctx = [Two]` for `(v)`): `eval_nor(v, leaf) = v`.
4. `eval_nor_node` (`ctx = [Two, PureTree, PureTree]` for `(v, l, r)`): `eval_nor(v, node(l, r)) = bnor(eval_nor(v, l), eval_nor(v, r))`.
5. `eval_nor_swap_sound` (`ctx = [Two, PureTree]` for `(v, t)`): `eval_nor(v, swap_tree(t)) = eval_nor(v, t)`.

Notice in the test harness:
- `bnot(x) := TmCase x TmTT TmFF`
- `band(a, b) := TmCase a TmFF (tm_shift b)`
- `bor(a, b) := TmCase a (tm_shift b) TmTT`
(In `SpecCheck.v`, these are inlined as `__spec_bnot`, `__spec_band`, `__spec_bor`, `__spec_bnor`.)

## Exact Required Exported Signatures
- `Definition swap_tree (t : tm) : tm := ...`
- `Definition eval_nor (v t : tm) : tm := ...`
- `Theorem swap_tree_leaf : muIPV_prv [] (FmEq TyPureTree (swap_tree TmLeaf) TmLeaf).`
- `Theorem swap_tree_node : muIPV_prv [TyPureTree; TyPureTree] (FmEq TyPureTree (swap_tree (TmNode (TmVar 0) (TmVar 1))) (TmNode (swap_tree (TmVar 1)) (swap_tree (TmVar 0)))).`
- `Theorem eval_nor_leaf : muIPV_prv [TyTwo] (FmEq TyTwo (eval_nor (TmVar 0) TmLeaf) (TmVar 0)).`
- `Theorem eval_nor_node : muIPV_prv [TyTwo; TyPureTree; TyPureTree] (FmEq TyTwo (eval_nor (TmVar 0) (TmNode (TmVar 1) (TmVar 2))) (bnor (eval_nor (TmVar 0) (TmVar 1)) (eval_nor (TmVar 0) (TmVar 2)))).`
- `Theorem eval_nor_swap_sound : muIPV_prv [TyTwo; TyPureTree] (FmEq TyTwo (eval_nor (TmVar 0) (swap_tree (TmVar 1))) (eval_nor (TmVar 0) (TmVar 1))).`
