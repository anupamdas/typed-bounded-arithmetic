# Task T2 (T2_lean4): Binary NOR-Tree Mirroring & Evaluation Invariance (`[IPV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_lean4`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_lean4.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_lean4/Solution.lean`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.lean` with `import MuPVLean` and `open MuPVLean` (do NOT wrap definitions in a `Solution` namespace).
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_lean4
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
- `bnot(x) := .case x ktmTT ktmFF`
- `band(a, b) := .case a ktmFF (ktmShift b)`
- `bor(a, b) := .case a (ktmShift b) ktmTT`
(In `SpecCheck.lean`, these are inlined as `__specBNot`, `__specBAnd`, `__specBOr`, `__specBNor`.)

## Exact Required Exported Signatures
- `def swap_tree (t : KTm) : KTm := ...`
- `def eval_nor (v t : KTm) : KTm := ...`
- `theorem swap_tree_leaf : NDPrv Footprint.muIPV [] [] (.eq tyPureTree (swap_tree ktmLeaf) ktmLeaf) := ...`
- `theorem swap_tree_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyPureTree (swap_tree (ktmNode (.var 0) (.var 1))) (ktmNode (swap_tree (.var 1)) (swap_tree (.var 0)))) := ...`
- `theorem eval_nor_leaf : NDPrv Footprint.muIPV [tyTwo] [] (.eq tyTwo (eval_nor (.var 0) ktmLeaf) (.var 0)) := ...`
- `theorem eval_nor_node : NDPrv Footprint.muIPV [tyTwo, tyPureTree, tyPureTree] [] (.eq tyTwo (eval_nor (.var 0) (ktmNode (.var 1) (.var 2))) (bnor (eval_nor (.var 0) (.var 1)) (eval_nor (.var 0) (.var 2)))) := ...`
- `theorem eval_nor_swap_sound : NDPrv Footprint.muIPV [tyTwo, tyPureTree] [] (.eq tyTwo (eval_nor (.var 0) (swap_tree (.var 1))) (eval_nor (.var 0) (.var 1))) := ...`
