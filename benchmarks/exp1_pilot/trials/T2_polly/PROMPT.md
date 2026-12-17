# Task T2 (T2_polly): Binary NOR-Tree Mirroring & Evaluation Invariance (`[IPV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_polly`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_polly.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_polly/solution.polly`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- You may inspect `?` holes / evaluate / check Cobham bounds with:
`/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/polly_tool.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_polly <inspect|eval|bounds> ...`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T2_polly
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

Define locally (no imports allowed):
- `bnot(x) := case x { inl u => tt | inr u => ff }`
- `band(a, b) := case a { inl u => ff | inr u => b }`
- `bor(a, b) := case a { inl u => b | inr u => tt }`

## Exact Required Exported Signatures
First define `leaf` and `node` as shown in the reference card (`def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))` and `def node ...`), and `bnor(x, y) := bnot(bor(x, y))`.
- `rec def swap_tree (t : PureTree) : PureTree bounded_by t := ...`
- `rec def eval_nor (v : Two) (t : PureTree) : Two := ...`
- `theorem [IPV] swap_tree_leaf : swap_tree(leaf) = leaf := by { ... }`
- `theorem [IPV] swap_tree_node (l : PureTree) (r : PureTree) : swap_tree(node(l, r)) = node(swap_tree(r), swap_tree(l)) := by { ... }`
- `theorem [IPV] eval_nor_leaf (v : Two) : eval_nor(v, leaf) = v := by { ... }`
- `theorem [IPV] eval_nor_node (v : Two) (l : PureTree) (r : PureTree) : eval_nor(v, node(l, r)) = bnor(eval_nor(v, l), eval_nor(v, r)) := by { ... }`
- `theorem [IPV] eval_nor_swap_sound (v : Two) (t : PureTree) : eval_nor(v, swap_tree(t)) = eval_nor(v, t) := by { ... }`
