#!/usr/bin/env python3
"""
Generate Experiment 2 reference cards and 36 isolated trial workspaces
(S1_1..S4_3 x polly, rocq, lean4) for the Stratified 4-Tier Bounded
Arithmetic & Proof-Complexity Benchmark.
"""

import json
import sys
from pathlib import Path

EXP2_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = EXP2_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
PILOT_DIR = BENCHMARKS_DIR / "exp1_pilot"
EXP3_DIR = BENCHMARKS_DIR / "exp3_scaling"
VENV_PY = Path(sys.executable)
TRIALS_DIR = EXP2_DIR / "trials"
REFS_DIR = EXP2_DIR / "refs"

SYSTEMS = ["polly", "rocq", "lean4"]

TASKS = [
    ("S1_1", 1, "IPV", "2-to-1 Boolean Multiplexer (mux2) Equations"),
    ("S1_2", 1, "IPV", "1-Bit Full Adder (fa_sum, fa_carry) Algebraic Identities"),
    ("S1_3", 1, "IPV", "Conditional Pair Swap (cond_swap) over N1 * N1"),
    ("S2_1", 2, "IPV", "W2 Parity & Bitmasking (word_parity, mask_bits)"),
    ("S2_2", 2, "IPV", "PureTree Right-Pruning & Left-Depth (prune_right, left_depth)"),
    ("S2_3", 2, "IPV", "Repeated Addition Homomorphism (rep_add) over N1"),
    ("S3_1", 3, "PV", "W2 Zero-Count KPT Witnessing (zero_count_hit_kpt)"),
    ("S3_2", 3, "PV", "PureTree Right-Height KPT Witnessing (right_height_hit_kpt)"),
    ("S3_3", 3, "PV", "Quadratic Root Search KPT Protocol (poly_root_kpt)"),
    ("S4_1", 4, "IS12", "Bounded Integer Division by 3 Witness (div3_exists)"),
    ("S4_2", 4, "IS12", "Bounded Spine-Tree Construction Witness (tree_with_spine_exists)"),
    ("S4_3", 4, "S12", "Bounded Classical Integer Square Root Witness (isqrt_exists)"),
]


def build_refs() -> None:
    REFS_DIR.mkdir(parents=True, exist_ok=True)
    src_refs = EXP3_DIR / "refs"

    # --- ref_polly.md ---
    polly_txt = (src_refs / "ref_polly.md").read_text(encoding="utf-8")
    polly_txt = polly_txt.replace(str(EXP3_DIR / "polly_tool_exp3.py"), str(EXP2_DIR / "polly_tool_exp2.py"))
    polly_txt = polly_txt.replace(str(EXP3_DIR / "verify_exp3.py"), str(EXP2_DIR / "verify_exp2.py"))
    polly_txt = polly_txt.replace(
        "(Note: for closed `rec def f (t : ...)`, e.g. `<name>_nil` / `<name>_cons(h, t)` are already in your theorem scope.)",
        "(Note: for closed `rec def f (t : ...)`, `<name>_nil` / `<name>_cons(h, t)` are already in scope; for parameterized `rec def f (p : P) (w : W2)`, Polly auto-emits `<name>_nil(p)` and `<name>_cons(p, h, t)` matching the declared parameter order.)",
    )
    polly_txt = polly_txt.replace(
        "- Budgets: `[IPV]` (intuitionistic $\\Delta^{\\sqsubset}_0$ ind), `[PV]` (classical + $\\Delta^{\\sqsubset}_0$ ind), `[IS12]` (intuitionistic $\\Sigma^{\\prec,+}_1$ ind — NO `by_lem`!).",
        "- Budgets:\n"
        "    - `[IPV]`: intuitionistic + $\\Delta^{\\sqsubset}_0$ induction.\n"
        "    - `[PV]`: classical (`by_lem`) + $\\Delta^{\\sqsubset}_0$ induction.\n"
        "    - `[IS12]`: intuitionistic + positive $\\Sigma^{\\prec,+}_1$ induction (NO `by_lem`!).\n"
        "    - `[S12]`: classical (`by_lem`) + general $\\Sigma^{\\prec}_1$ induction (allows both `by_lem` AND `n1_ind`/`list_ind`/`tree_ind` on $\\Sigma^{\\prec}_1$ goals, including negations/implications inside $\\Delta^{\\sqsubset}_0$ matrices).",
    )
    polly_txt = polly_txt.replace(
        "- **Equality & Automation**: `simp`, `simp_eq`, `rw lem(args)` / `rw <- lem(args)`, `cong (x => template) eq_prf`, `trans mid { ... } { ... }`, `trans_sub mid { ... } { ... }`, `n1_ring`, `n1_linarith`, `sub_auto`, `decide`, `contradiction`.",
        "- **Equality & Automation**: `simp`, `simp_eq`, `rw lem(args)` / `rw <- lem(args)`, `cong (x => template) eq_prf`, `trans mid { ... } { ... }`, `trans_sub mid { ... } { ... }`, `n1_ring`, `n1_linarith`, `sub_auto`, `decide`, `contradiction`, plus built-in kernel axioms `ax_d1_one(u)` (`u = unit` for `u : One`, crucial inside `cases_sum` on `Two`/`One + ...`) and `ax_d2_eta(p)` (`(fst(p), snd(p)) = p` for `p : A * B`).",
    )
    polly_txt = polly_txt.replace(
        "Notice `n1_ind` / `list_ind` / `tree_ind` work automatically in both `[IPV]` (for $\\Delta^{\\sqsubset}_0$ goals) AND `[IS12]` (for positive $\\Sigma^{\\prec,+}_1$ goals like `exists (w : W2 <=_norm b), ...`)!",
        "Notice `n1_ind` / `list_ind` / `tree_ind` work automatically in `[IPV]`/$[PV]$ (for $\\Delta^{\\sqsubset}_0$ goals), `[IS12]` (for positive $\\Sigma^{\\prec,+}_1$ goals like `exists (w : W2 <=_norm b), ...`), and `[S12]` (classical $\\Sigma^{\\prec}_1$ goals like `exists (r : N1 <=_norm n), P(r) /\\ ~Q(r)`)!",
    )
    (REFS_DIR / "ref_polly.md").write_text(polly_txt, encoding="utf-8")

    # --- ref_rocq.md ---
    rocq_txt = (src_refs / "ref_rocq.md").read_text(encoding="utf-8")
    rocq_txt = rocq_txt.replace(str(EXP3_DIR / "verify_exp3.py"), str(EXP2_DIR / "verify_exp2.py"))
    rocq_txt = rocq_txt.replace(
        "You **MUST NOT** import `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, `PKFrege`, and must use **zero axioms** (`Admitted`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden).",
        "You **MUST NOT** import `ExamplesFP`, `SerializationFP`, `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `CookLevin`, `KarpLipton`, or `PKFrege`, and must use **zero axioms** (`Admitted`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden).",
    )
    rocq_txt = rocq_txt.replace(
        "  - `[IS12]` (`fp_muIS12`): `hilbert_prv Intuitionistic (muISi2_sub_axiom 1) G phi` (`fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |} G phi`). Uses `Ax_ISi2Sub_Ind` on positive prenex `is_SigmaPrecPos 1 phi` formulas (NO `LEM`).",
        "  - `[IS12]` (`fp_muIS12`): `hilbert_prv Intuitionistic (muISi2_sub_axiom 1) G phi` (`fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |} G phi`). Uses `Ax_ISi2Sub_Ind` on positive prenex `is_SigmaPrecPos 1 phi` formulas (or `KAx_ISi2_Ind 1 tau u phi` in `KernelChecker.v`; NO `LEM`).\n"
        "  - `[S12]` (`fp_muS12`): `hilbert_prv Classical (muSi2_sub_axiom 1) G phi` (`fp_prv {| kfp_mode := Classical; kfp_tier := Tier_Si2 1 |} G phi`). Uses `Ax_Si2Sub_Ind` on `is_SigmaPrec 1 phi` (or `KAx_Si2_Ind 1 tau u phi` in `KernelChecker.v`) and allows `H_LEM`/`ND_LEM`/`KP_Lem`.",
    )
    rocq_txt = rocq_txt.replace(
        "with `KAx_ISi2_Ind 1 ...`!)",
        "with `KAx_ISi2_Ind 1 ...` or in `[S12]` with `KAx_Si2_Ind 1 ...`!)",
    )
    (REFS_DIR / "ref_rocq.md").write_text(rocq_txt, encoding="utf-8")

    # --- ref_lean4.md ---
    lean_txt = (src_refs / "ref_lean4.md").read_text(encoding="utf-8")
    lean_txt = lean_txt.replace(str(EXP3_DIR / "verify_exp3.py"), str(EXP2_DIR / "verify_exp2.py"))
    lean_txt = lean_txt.replace(
        "  - `Footprint.muISi2 1` = `⟨.intuitionistic, .si2 1⟩` (constructive $\\Sigma^{\\prec,+}_1$ induction; `.lem` disallowed!)",
        "  - `Footprint.muISi2 1` = `⟨.intuitionistic, .si2 1⟩` (constructive $\\Sigma^{\\prec,+}_1$ induction via `.isi2Ind 1 tau u phi`; `.lem` disallowed!)\n"
        "  - `Footprint.muSi2 1` = `⟨.classical, .si2 1⟩` (classical $\\Sigma^{\\prec}_1$ induction via `.si2Ind 1 tau u phi`; `.lem` allowed!)",
    )
    lean_txt = lean_txt.replace(
        "`.i1`, `.subInd`, `.isi2Ind`.)",
        "`.i1`, `.subInd`, `.isi2Ind 1 tau u phi`, `.si2Ind 1 tau u phi`.)",
    )
    lean_txt = lean_txt.replace(
        "`Footprint.muISi2 1`).",
        "`Footprint.muISi2 1` / `Footprint.muSi2 1`).",
    )
    (REFS_DIR / "ref_lean4.md").write_text(lean_txt, encoding="utf-8")


# ---------------------------------------------------------------------------
# Task Specifications Matching verify_exp2.py Verbatim
# ---------------------------------------------------------------------------

POLLY_TASK_SPECS = {
    "S1_1": """
Use helper negation:
```polly
def bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
```
Define:
- `def mux2 (sel : Two) (x : Two) (y : Two) : Two := case sel { inl u => x | inr u => y }`

Prove ALL of the following `[IPV]` theorems:
- `theorem [IPV] mux2_ff (x : Two) (y : Two) : mux2(ff, x, y) = x`
- `theorem [IPV] mux2_tt (x : Two) (y : Two) : mux2(tt, x, y) = y`
- `theorem [IPV] mux2_idempotent (sel : Two) (x : Two) : mux2(sel, x, x) = x`
- `theorem [IPV] mux2_neg_sel (sel : Two) (x : Two) (y : Two) : mux2(bnot(sel), x, y) = mux2(sel, y, x)`
- `theorem [IPV] mux2_distrib_not (sel : Two) (x : Two) (y : Two) : bnot(mux2(sel, x, y)) = mux2(sel, bnot(x), bnot(y))`
""",
    "S1_2": r"""
Boolean helpers matching the specification semantics:
```polly
def bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def bor  (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }
def bxor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => bnot(b) }
```
Define a 1-bit full adder:
- `def fa_sum (a : Two) (b : Two) (cin : Two) : Two := bxor(bxor(a, b), cin)`
- `def fa_carry (a : Two) (b : Two) (cin : Two) : Two := bor(band(a, b), band(cin, bxor(a, b)))`

Prove ALL of the following `[IPV]` theorems:
- `theorem [IPV] fa_zero_cin (a : Two) : fa_sum(a, ff, ff) = a /\ fa_carry(a, ff, ff) = ff`
- `theorem [IPV] fa_all_tt : fa_sum(tt, tt, tt) = tt /\ fa_carry(tt, tt, tt) = tt`
- `theorem [IPV] fa_comm_ab (a : Two) (b : Two) (cin : Two) : fa_sum(a, b, cin) = fa_sum(b, a, cin) /\ fa_carry(a, b, cin) = fa_carry(b, a, cin)`
- `theorem [IPV] fa_self_carry (a : Two) (cin : Two) : fa_sum(a, a, cin) = cin /\ fa_carry(a, a, cin) = a`
- `theorem [IPV] fa_invert_all (a : Two) (b : Two) (cin : Two) : fa_sum(bnot(a), bnot(b), bnot(cin)) = bnot(fa_sum(a, b, cin)) /\ fa_carry(bnot(a), bnot(b), bnot(cin)) = bnot(fa_carry(a, b, cin))`
""",
    "S1_3": """
Define conditional swap on `N1 * N1`:
- `def cond_swap (flag : Two) (p : N1 * N1) : N1 * N1 := case flag { inl u => p | inr u => (snd(p), fst(p)) }`

Prove ALL of the following `[IPV]` theorems *(hint: `ax_d2_eta(p)` equates `(fst(p), snd(p)) = p` for general pairs `p : N1 * N1`)*:
- `theorem [IPV] cond_swap_ff (p : N1 * N1) : cond_swap(ff, p) = p`
- `theorem [IPV] cond_swap_tt (a : N1) (b : N1) : cond_swap(tt, (a, b)) = (b, a)`
- `theorem [IPV] cond_swap_involutive (flag : Two) (p : N1 * N1) : cond_swap(flag, cond_swap(flag, p)) = p`
- `theorem [IPV] cond_swap_fst_sub (flag : Two) (a : N1) (b : N1) : fst(cond_swap(flag, (a, b))) <= (a, b)`
- `theorem [IPV] cond_swap_norm_eq (flag : Two) (a : N1) (b : N1) : |cond_swap(flag, (a, b))| = |(a, b)|`
""",
    "S2_1": """
Boolean helpers matching the specification semantics:
```polly
def bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def bxor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => bnot(b) }
```
Define structural recursions over `W2`:
- `rec def word_parity (w : W2) : Two := match w { nil => ff | cons b rest rec => bxor(b, rec) }` *(auto-emits `[IPV]` `word_parity_nil` and `word_parity_cons(b, rest)`)*
- `rec def mask_bits (m : Two) (w : W2) : W2 bounded_by w := match w { nil => nil[Two] | cons b rest rec => cons(band(m, b), rec) }` *(auto-emits `[IPV]` `mask_bits_nil(m)` and `mask_bits_cons(m, b, rest)` — do not manually redeclare them)*

Verify/ensure ALL of the following `[IPV]` theorems exist:
- `word_parity_nil : word_parity(nil[Two]) = ff` *(auto-emitted)*
- `word_parity_cons (b : Two) (w : W2) : word_parity(cons(b, w)) = bxor(b, word_parity(w))` *(auto-emitted)*
- `mask_bits_nil (m : Two) : mask_bits(m, nil[Two]) = nil[Two]` *(auto-emitted)*
- `mask_bits_cons (m : Two) (b : Two) (w : W2) : mask_bits(m, cons(b, w)) = cons(band(m, b), mask_bits(m, w))` *(auto-emitted)*
- `theorem [IPV] word_parity_mask (m : Two) (w : W2) : word_parity(mask_bits(m, w)) = band(m, word_parity(w))`
""",
    "S2_2": """
Define `PureTree` constructors locally (no `import` allowed):
```polly
def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))
def node (l : PureTree) (r : PureTree) : PureTree :=
  in[PureTree](inr[One, PureTree * PureTree]((l, r)))
```
Define structural recursions over `PureTree`:
- `rec def prune_right (t : PureTree) : PureTree bounded_by (t, t) := match t { leaf => leaf | node l r rec_l rec_r => node(rec_l, leaf) }` *(auto-emits `[IPV]` `prune_right_leaf` and `prune_right_node(l, r)`)*
- `rec def left_depth (t : PureTree) : N1 bounded_by t := match t { leaf => 0 | node l r rec_l rec_r => succ(rec_l) }` *(auto-emits `[IPV]` `left_depth_leaf` and `left_depth_node(l, r)`)*

Prove the additional `[IPV]` theorems:
- `prune_right_leaf`, `prune_right_node`, `left_depth_leaf`, `left_depth_node` *(auto-emitted)*
- `theorem [IPV] prune_right_idem (t : PureTree) : prune_right(prune_right(t)) = prune_right(t)`
- `theorem [IPV] left_depth_prune (t : PureTree) : left_depth(prune_right(t)) = left_depth(t)`
""",
    "S2_3": """
Define structural recursion over `N1` (parameter order `(c : N1) (n : N1)`):
- `rec def rep_add (c : N1) (n : N1) : N1 bounded_by (n * c) + n := match n { zero => 0 | succ k rec => rec + c }` *(auto-emits `[IPV]` `rep_add_zero(c)` and `rep_add_succ(c, k)` — do not manually redeclare them)*

Prove ALL of the following `[IPV]` theorems:
- `rep_add_zero (c : N1) : rep_add(c, 0) = 0` *(auto-emitted)*
- `rep_add_succ (c : N1) (n : N1) : rep_add(c, succ(n)) = rep_add(c, n) + c` *(auto-emitted)*
- `theorem [IPV] rep_add_eq_mul (c : N1) (n : N1) : rep_add(c, n) = n * c`
- `theorem [IPV] rep_add_hom (c : N1) (m : N1) (n : N1) : rep_add(c, m + n) = rep_add(c, m) + rep_add(c, n)`
""",
    "S3_1": """
Define structural recursion over `W2`:
- `rec def zero_count (w : W2) : N1 bounded_by w := match w { nil => 0 | cons b rest rec => case b { inl u => succ(rec) | inr v => rec } }` *(auto-emits `[IPV]` `zero_count_nil` and `zero_count_cons(b, rest)`)*

Ensure `[IPV]` equations exist and prove the classical `[PV]` KPT theorem:
- `zero_count_nil : zero_count(nil[Two]) = 0` *(auto-emitted)*
- `zero_count_cons (b : Two) (w : W2) : zero_count(cons(b, w)) = case b { inl u => succ(zero_count(w)) | inr v => zero_count(w) }` *(auto-emitted)*
- `theorem [PV] zero_count_hit_kpt (target : N1) (fallback : W2) : exists (y : W2), forall (z : W2), zero_count(z) = target -> zero_count(y) = target`
  *(Note: classical `[PV]` allows `by_lem` / `exfalso`.)*
""",
    "S3_2": """
Define `PureTree` constructors locally:
```polly
def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))
def node (l : PureTree) (r : PureTree) : PureTree :=
  in[PureTree](inr[One, PureTree * PureTree]((l, r)))
```
Define structural recursion over `PureTree`:
- `rec def right_height (t : PureTree) : N1 bounded_by t := match t { leaf => 0 | node l r rec_l rec_r => succ(rec_r) }` *(auto-emits `[IPV]` `right_height_leaf` and `right_height_node(l, r)`)*

Ensure `[IPV]` equations exist and prove the classical `[PV]` KPT theorem:
- `right_height_leaf : right_height(leaf) = 0` *(auto-emitted)*
- `right_height_node (l : PureTree) (r : PureTree) : right_height(node(l, r)) = succ(right_height(r))` *(auto-emitted)*
- `theorem [PV] right_height_hit_kpt (target : N1) (fallback : PureTree) : exists (y : PureTree), forall (z : PureTree), right_height(z) = succ(target) -> right_height(y) = succ(target)`
""",
    "S3_3": """
Define quadratic function:
- `def poly_f (x : N1) : N1 := (x * x) + x`

Prove ALL of the following theorems:
- `theorem [IPV] poly_f_zero : poly_f(0) = 0`
- `theorem [IPV] poly_f_one : poly_f(succ(0)) = succ(succ(0))`
- `theorem [PV] poly_root_kpt (c : N1) (guess : N1) : exists (y : N1), forall (z : N1), poly_f(z) = c -> poly_f(y) = c`
""",
    "S4_1": r"""
Define `triple`:
- `def triple (q : N1) : N1 := (q + q) + q`

Prove ALL of the following theorems (strictly constructive `[IS12]` / `[IPV]`, NO `by_lem`):
- `theorem [IPV] triple_succ (q : N1) : triple(succ(q)) = succ(succ(succ(triple(q))))`
- `theorem [IS12] div3_exists (n : N1) : exists (q : N1 <=_norm n), n = triple(q) \/ (n = succ(triple(q)) \/ n = succ(succ(triple(q))))`
""",
    "S4_2": """
Define `PureTree` constructors locally:
```polly
def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))
def node (l : PureTree) (r : PureTree) : PureTree :=
  in[PureTree](inr[One, PureTree * PureTree]((l, r)))
```
Define structural recursion `spine_len`:
- `rec def spine_len (t : PureTree) : N1 bounded_by t := match t { leaf => 0 | node l r rec_l rec_r => succ(rec_r) }` *(auto-emits `[IPV]` `spine_len_leaf` and `spine_len_node(l, r)`)*

Prove the constructive `[IS12]` bounded existence theorem (NO `by_lem`):
- `spine_len_leaf : spine_len(leaf) = 0` *(auto-emitted)*
- `spine_len_node (l : PureTree) (r : PureTree) : spine_len(node(l, r)) = succ(spine_len(r))` *(auto-emitted)*
- `theorem [IS12] tree_with_spine_exists (n : N1) : exists (t : PureTree <=_norm (n + n) + n), spine_len(t) = n`
""",
    "S4_3": r"""
Prove ALL of the following theorems (`[IPV]` + classical `[S12]` $\Sigma^{\prec}_1$ induction):
- `theorem [IPV] zero_sq_le (n : N1) : 0 * 0 <= n`
- `theorem [S12] isqrt_exists (n : N1) : exists (r : N1 <=_norm n), r * r <= n /\ ~(succ(r) * succ(r) <= n)`
""",
}

ROCQ_FP_DECLS = """```coq
Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.
```
(Boolean object-level macros matching the specification checker:
```coq
Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).
```
)"""

ROCQ_TASK_SPECS = {
    "S1_1": """
- `Definition mux2 (sel x y : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`: `tm_subst (scons TmTT (scons TmFF (scons TmTT TmVar))) (mux2 (TmVar 0) (TmVar 1) (TmVar 2)) = mux2 TmTT TmFF TmTT`)
- `mux2_ff : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmFF (TmVar 0) (TmVar 1)) (TmVar 0))`
- `mux2_tt : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 TmTT (TmVar 0) (TmVar 1)) (TmVar 1))`
- `mux2_idempotent : fp_prv __fp_ipv [TyTwo; TyTwo] (FmEq TyTwo (mux2 (TmVar 0) (TmVar 1) (TmVar 1)) (TmVar 1))`
- `mux2_neg_sel : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmEq TyTwo (mux2 (__bnot (TmVar 0)) (TmVar 1) (TmVar 2)) (mux2 (TmVar 0) (TmVar 2) (TmVar 1)))`
- `mux2_distrib_not : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmEq TyTwo (__bnot (mux2 (TmVar 0) (TmVar 1) (TmVar 2))) (mux2 (TmVar 0) (__bnot (TmVar 1)) (__bnot (TmVar 2))))`
""",
    "S1_2": """
- `Definition fa_sum (a b cin : tm) : tm := ...` (1-bit full adder sum: `(a ^ b) ^ cin`, reducing under `tm_subst` by `reflexivity`)
- `Definition fa_carry (a b cin : tm) : tm := ...` (1-bit full adder carry: `(a & b) | (cin & (a ^ b))` or majority, reducing under `tm_subst` by `reflexivity`)
- `fa_zero_cin : fp_prv __fp_ipv [TyTwo] (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) TmFF TmFF) (TmVar 0)) (FmEq TyTwo (fa_carry (TmVar 0) TmFF TmFF) TmFF))`
- `fa_all_tt : fp_prv __fp_ipv [] (FmAnd (FmEq TyTwo (fa_sum TmTT TmTT TmTT) TmTT) (FmEq TyTwo (fa_carry TmTT TmTT TmTT) TmTT))`
- `fa_comm_ab : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)) (fa_sum (TmVar 1) (TmVar 0) (TmVar 2))) (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)) (fa_carry (TmVar 1) (TmVar 0) (TmVar 2))))`
- `fa_self_carry : fp_prv __fp_ipv [TyTwo; TyTwo] (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 1)) (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 0)))`
- `fa_invert_all : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmAnd (FmEq TyTwo (fa_sum (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)))) (FmEq TyTwo (fa_carry (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)))))`
""",
    "S1_3": """
- `Definition cond_swap (flag p : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`)
- `cond_swap_ff : fp_prv __fp_ipv [TyProd TyN1 TyN1] (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0))`
- `cond_swap_tt : fp_prv __fp_ipv [TyN1; TyN1] (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT (TmPair (TmVar 0) (TmVar 1))) (TmPair (TmVar 1) (TmVar 0)))`
- `cond_swap_involutive : fp_prv __fp_ipv [TyTwo; TyProd TyN1 TyN1] (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 1))) (TmVar 1))`
- `cond_swap_fst_sub : fp_prv __fp_ipv [TyTwo; TyN1; TyN1] (FmSub TyN1 (TyProd TyN1 TyN1) (TmFst (cond_swap (TmVar 0) (TmPair (TmVar 1) (TmVar 2)))) (TmPair (TmVar 1) (TmVar 2)))`
- `cond_swap_norm_eq : fp_prv __fp_ipv [TyTwo; TyN1; TyN1] (FmEq TyN1 (TmNorm (cond_swap (TmVar 0) (TmPair (TmVar 1) (TmVar 2)))) (TmNorm (TmPair (TmVar 1) (TmVar 2))))`
""",
    "S2_1": """
- `Definition word_parity (w : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`)
- `Definition mask_bits (m w : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`)
- `word_parity_nil : fp_prv __fp_ipv [] (FmEq TyTwo (word_parity (TmNil TyTwo)) TmFF)`
- `word_parity_cons : fp_prv __fp_ipv [TyTwo; TyW2] (FmEq TyTwo (word_parity (TmCons TyTwo (TmVar 0) (TmVar 1))) (__bxor (TmVar 0) (word_parity (TmVar 1))))`
- `mask_bits_nil : fp_prv __fp_ipv [TyTwo] (FmEq TyW2 (mask_bits (TmVar 0) (TmNil TyTwo)) (TmNil TyTwo))`
- `mask_bits_cons : fp_prv __fp_ipv [TyTwo; TyTwo; TyW2] (FmEq TyW2 (mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2))) (TmCons TyTwo (__band (TmVar 0) (TmVar 1)) (mask_bits (TmVar 0) (TmVar 2))))`
- `word_parity_mask : fp_prv __fp_ipv [TyTwo; TyW2] (FmEq TyTwo (word_parity (mask_bits (TmVar 0) (TmVar 1))) (__band (TmVar 0) (word_parity (TmVar 1))))`
""",
    "S2_2": """
- `Definition prune_right (t : tm) : tm := ...` (object-level macro over `TyPureTree`, reducing under `tm_subst` by `reflexivity`)
- `Definition left_depth (t : tm) : tm := ...` (object-level macro over `TyPureTree`, reducing under `tm_subst` by `reflexivity`)
- `prune_right_leaf : fp_prv __fp_ipv [] (FmEq TyPureTree (prune_right TmLeaf) TmLeaf)`
- `prune_right_node : fp_prv __fp_ipv [TyPureTree; TyPureTree] (FmEq TyPureTree (prune_right (TmNode (TmVar 0) (TmVar 1))) (TmNode (prune_right (TmVar 0)) TmLeaf))`
- `left_depth_leaf : fp_prv __fp_ipv [] (FmEq TyN1 (left_depth TmLeaf) TmZeroN1)`
- `left_depth_node : fp_prv __fp_ipv [TyPureTree; TyPureTree] (FmEq TyN1 (left_depth (TmNode (TmVar 0) (TmVar 1))) (TmSucc (left_depth (TmVar 0))))`
- `prune_right_idem : fp_prv __fp_ipv [TyPureTree] (FmEq TyPureTree (prune_right (prune_right (TmVar 0))) (prune_right (TmVar 0)))`
- `left_depth_prune : fp_prv __fp_ipv [TyPureTree] (FmEq TyN1 (left_depth (prune_right (TmVar 0))) (left_depth (TmVar 0)))`
""",
    "S2_3": """
- `Definition rep_add (c n : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`)
- `rep_add_zero : fp_prv __fp_ipv [TyN1] (FmEq TyN1 (rep_add (TmVar 0) TmZeroN1) TmZeroN1)`
- `rep_add_succ : fp_prv __fp_ipv [TyN1; TyN1] (FmEq TyN1 (rep_add (TmVar 0) (TmSucc (TmVar 1))) (TmAdd (rep_add (TmVar 0) (TmVar 1)) (TmVar 0)))`
- `rep_add_eq_mul : fp_prv __fp_ipv [TyN1; TyN1] (FmEq TyN1 (rep_add (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))`
- `rep_add_hom : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmEq TyN1 (rep_add (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))) (TmAdd (rep_add (TmVar 0) (TmVar 1)) (rep_add (TmVar 0) (TmVar 2))))`
""",
    "S3_1": """
- `Definition zero_count (w : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`)
- `zero_count_nil : fp_prv __fp_ipv [] (FmEq TyN1 (zero_count (TmNil TyTwo)) TmZeroN1)`
- `zero_count_cons : fp_prv __fp_ipv [TyTwo; TyW2] (FmEq TyN1 (zero_count (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (TmSucc (tm_shift (zero_count (TmVar 1)))) (tm_shift (zero_count (TmVar 1)))))`
- `zero_count_hit_kpt : fp_prv __fp_pv [TyN1; TyW2] (FmExists TyW2 (FmForall TyW2 (FmImp (FmEq TyN1 (zero_count (TmVar 0)) (TmVar 2)) (FmEq TyN1 (zero_count (TmVar 1)) (TmVar 2)))))`
""",
    "S3_2": """
- `Definition right_height (t : tm) : tm := ...` (object-level macro reducing under `tm_subst` by `reflexivity`)
- `right_height_leaf : fp_prv __fp_ipv [] (FmEq TyN1 (right_height TmLeaf) TmZeroN1)`
- `right_height_node : fp_prv __fp_ipv [TyPureTree; TyPureTree] (FmEq TyN1 (right_height (TmNode (TmVar 0) (TmVar 1))) (TmSucc (right_height (TmVar 1))))`
- `right_height_hit_kpt : fp_prv __fp_pv [TyN1; TyPureTree] (FmExists TyPureTree (FmForall TyPureTree (FmImp (FmEq TyN1 (right_height (TmVar 0)) (TmSucc (TmVar 2))) (FmEq TyN1 (right_height (TmVar 1)) (TmSucc (TmVar 2))))))`
""",
    "S3_3": """
- `Definition poly_f (x : tm) : tm := ...` (object-level macro `(x * x) + x`, reducing under `tm_subst` by `reflexivity`)
- `poly_f_zero : fp_prv __fp_ipv [] (FmEq TyN1 (poly_f TmZeroN1) TmZeroN1)`
- `poly_f_one : fp_prv __fp_ipv [] (FmEq TyN1 (poly_f (TmSucc TmZeroN1)) (TmSucc (TmSucc TmZeroN1)))`
- `poly_root_kpt : fp_prv __fp_pv [TyN1; TyN1] (FmExists TyN1 (FmForall TyN1 (FmImp (FmEq TyN1 (poly_f (TmVar 0)) (TmVar 2)) (FmEq TyN1 (poly_f (TmVar 1)) (TmVar 2)))))`
""",
    "S4_1": """
- `Definition triple (q : tm) : tm := ...` (object-level macro `(q + q) + q`, reducing under `tm_subst` by `reflexivity`)
- `triple_succ : fp_prv __fp_ipv [TyN1] (FmEq TyN1 (triple (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmSucc (triple (TmVar 0))))))`
- `div3_exists : fp_prv __fp_is12 [TyN1] (FmBExistsPrec TyN1 (TmVar 0) (FmOr (FmEq TyN1 (TmVar 1) (triple (TmVar 0))) (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (triple (TmVar 0)))) (FmEq TyN1 (TmVar 1) (TmSucc (TmSucc (triple (TmVar 0))))))))`
""",
    "S4_2": """
- `Definition spine_len (t : tm) : tm := ...` (object-level macro over `TyPureTree`, reducing under `tm_subst` by `reflexivity`)
- `spine_len_leaf : fp_prv __fp_ipv [] (FmEq TyN1 (spine_len TmLeaf) TmZeroN1)`
- `spine_len_node : fp_prv __fp_ipv [TyPureTree; TyPureTree] (FmEq TyN1 (spine_len (TmNode (TmVar 0) (TmVar 1))) (TmSucc (spine_len (TmVar 1))))`
- `tree_with_spine_exists : fp_prv __fp_is12 [TyN1] (FmBExistsPrec TyPureTree (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)) (FmEq TyN1 (spine_len (TmVar 0)) (TmVar 1)))`
""",
    "S4_3": """
- `zero_sq_le : fp_prv __fp_ipv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0))`
- `isqrt_exists : fp_prv __fp_s12 [TyN1] (FmBExistsPrec TyN1 (TmVar 0) (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 1)) (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1)))))`
""",
}

LEAN_HELPERS = """```lean
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
```"""

LEAN_TASK_SPECS = {
    "S1_1": """
- `def mux2 (sel x y : KTm) : KTm := ...` (object-level macro reducing under `ktmSubst` by `rfl`: `ktmSubst (scons ktmTT (scons ktmFF (scons ktmTT KTm.var))) (mux2 (.var 0) (.var 1) (.var 2)) = mux2 ktmTT ktmFF ktmTT`)
- `mux2_ff : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (mux2 ktmFF (.var 0) (.var 1)) (.var 0))`
- `mux2_tt : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (mux2 ktmTT (.var 0) (.var 1)) (.var 1))`
- `mux2_idempotent : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (mux2 (.var 0) (.var 1) (.var 1)) (.var 1))`
- `mux2_neg_sel : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.eq tyTwo (mux2 (_bnot (.var 0)) (.var 1) (.var 2)) (mux2 (.var 0) (.var 2) (.var 1)))`
- `mux2_distrib_not : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.eq tyTwo (_bnot (mux2 (.var 0) (.var 1) (.var 2))) (mux2 (.var 0) (_bnot (.var 1)) (_bnot (.var 2))))`
""",
    "S1_2": """
- `def fa_sum (a b cin : KTm) : KTm := ...` (1-bit full adder sum: `(a ^ b) ^ cin`, object-level macro)
- `def fa_carry (a b cin : KTm) : KTm := ...` (1-bit full adder carry: `(a & b) | (cin & (a ^ b))` or majority, object-level macro)
- `fa_zero_cin : NDPrv Footprint.muIPV [tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) ktmFF ktmFF) (.var 0)) (.eq tyTwo (fa_carry (.var 0) ktmFF ktmFF) ktmFF))`
- `fa_all_tt : NDPrv Footprint.muIPV [] [] (.and (.eq tyTwo (fa_sum ktmTT ktmTT ktmTT) ktmTT) (.eq tyTwo (fa_carry ktmTT ktmTT ktmTT) ktmTT))`
- `fa_comm_ab : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) (.var 1) (.var 2)) (fa_sum (.var 1) (.var 0) (.var 2))) (.eq tyTwo (fa_carry (.var 0) (.var 1) (.var 2)) (fa_carry (.var 1) (.var 0) (.var 2))))`
- `fa_self_carry : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) (.var 0) (.var 1)) (.var 1)) (.eq tyTwo (fa_carry (.var 0) (.var 0) (.var 1)) (.var 0)))`
- `fa_invert_all : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_sum (.var 0) (.var 1) (.var 2)))) (.eq tyTwo (fa_carry (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_carry (.var 0) (.var 1) (.var 2)))))`
""",
    "S1_3": """
- `def cond_swap (flag p : KTm) : KTm := ...` (object-level macro over `tyTwo` and `tyProd tyN1 tyN1`, reducing under `ktmSubst` by `rfl`)
- `cond_swap_ff : NDPrv Footprint.muIPV [.prod tyN1 tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap ktmFF (.var 0)) (.var 0))`
- `cond_swap_tt : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap ktmTT (.pair (.var 0) (.var 1))) (.pair (.var 1) (.var 0)))`
- `cond_swap_involutive : NDPrv Footprint.muIPV [tyTwo, .prod tyN1 tyN1] [] (.eq (.prod tyN1 tyN1) (cond_swap (.var 0) (cond_swap (.var 0) (.var 1))) (.var 1))`
- `cond_swap_fst_sub : NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] [] (.sub tyN1 (.prod tyN1 tyN1) (.fst (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.pair (.var 1) (.var 2)))`
- `cond_swap_norm_eq : NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] [] (.eq tyN1 (.norm (cond_swap (.var 0) (.pair (.var 1) (.var 2)))) (.norm (.pair (.var 1) (.var 2))))`
""",
    "S2_1": """
- `def word_parity (w : KTm) : KTm := ...` (object-level macro reducing under `ktmSubst` by `rfl`)
- `def mask_bits (m w : KTm) : KTm := ...` (object-level macro reducing under `ktmSubst` by `rfl`)
- `word_parity_nil : NDPrv Footprint.muIPV [] [] (.eq tyTwo (word_parity (ktmNil tyTwo)) ktmFF)`
- `word_parity_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (word_parity (ktmCons tyTwo (.var 0) (.var 1))) (_bxor (.var 0) (word_parity (.var 1))))`
- `mask_bits_nil : NDPrv Footprint.muIPV [tyTwo] [] (.eq tyW2 (mask_bits (.var 0) (ktmNil tyTwo)) (ktmNil tyTwo))`
- `mask_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyW2] [] (.eq tyW2 (mask_bits (.var 0) (ktmCons tyTwo (.var 1) (.var 2))) (ktmCons tyTwo (_band (.var 0) (.var 1)) (mask_bits (.var 0) (.var 2))))`
- `word_parity_mask : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (word_parity (mask_bits (.var 0) (.var 1))) (_band (.var 0) (word_parity (.var 1))))`
""",
    "S2_2": """
- `def prune_right (t : KTm) : KTm := ...` (object-level macro over `tyPureTree`, reducing under `ktmSubst` by `rfl`)
- `def left_depth (t : KTm) : KTm := ...` (object-level macro over `tyPureTree`, reducing under `ktmSubst` by `rfl`)
- `prune_right_leaf : NDPrv Footprint.muIPV [] [] (.eq tyPureTree (prune_right ktmLeaf) ktmLeaf)`
- `prune_right_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyPureTree (prune_right (ktmNode (.var 0) (.var 1))) (ktmNode (prune_right (.var 0)) ktmLeaf))`
- `left_depth_leaf : NDPrv Footprint.muIPV [] [] (.eq tyN1 (left_depth ktmLeaf) ktmZeroN1)`
- `left_depth_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyN1 (left_depth (ktmNode (.var 0) (.var 1))) (ktmSucc (left_depth (.var 0))))`
- `prune_right_idem : NDPrv Footprint.muIPV [tyPureTree] [] (.eq tyPureTree (prune_right (prune_right (.var 0))) (prune_right (.var 0)))`
- `left_depth_prune : NDPrv Footprint.muIPV [tyPureTree] [] (.eq tyN1 (left_depth (prune_right (.var 0))) (left_depth (.var 0)))`
""",
    "S2_3": """
- `def rep_add (c n : KTm) : KTm := ...` (object-level macro reducing under `ktmSubst` by `rfl`)
- `rep_add_zero : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (rep_add (.var 0) ktmZeroN1) ktmZeroN1)`
- `rep_add_succ : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq tyN1 (rep_add (.var 0) (ktmSucc (.var 1))) (.add (rep_add (.var 0) (.var 1)) (.var 0)))`
- `rep_add_eq_mul : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq tyN1 (rep_add (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))`
- `rep_add_hom : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.eq tyN1 (rep_add (.var 0) (.add (.var 1) (.var 2))) (.add (rep_add (.var 0) (.var 1)) (rep_add (.var 0) (.var 2))))`
""",
    "S3_1": """
- `def zero_count (w : KTm) : KTm := ...` (object-level macro reducing under `ktmSubst` by `rfl`)
- `zero_count_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (zero_count (ktmNil tyTwo)) ktmZeroN1)`
- `zero_count_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (zero_count (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmSucc (ktmShift (zero_count (.var 1)))) (ktmShift (zero_count (.var 1)))))`
- `zero_count_hit_kpt : NDPrv Footprint.muPV [tyN1, tyW2] [] (.exists_ tyW2 (.forall_ tyW2 (.imp (.eq tyN1 (zero_count (.var 0)) (.var 2)) (.eq tyN1 (zero_count (.var 1)) (.var 2)))))`
""",
    "S3_2": """
- `def right_height (t : KTm) : KTm := ...` (object-level macro reducing under `ktmSubst` by `rfl`)
- `right_height_leaf : NDPrv Footprint.muIPV [] [] (.eq tyN1 (right_height ktmLeaf) ktmZeroN1)`
- `right_height_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyN1 (right_height (ktmNode (.var 0) (.var 1))) (ktmSucc (right_height (.var 1))))`
- `right_height_hit_kpt : NDPrv Footprint.muPV [tyN1, tyPureTree] [] (.exists_ tyPureTree (.forall_ tyPureTree (.imp (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2))) (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 2))))))`
""",
    "S3_3": """
- `def poly_f (x : KTm) : KTm := ...` (object-level macro `(x * x) + x`, reducing under `ktmSubst` by `rfl`)
- `poly_f_zero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f ktmZeroN1) ktmZeroN1)`
- `poly_f_one : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f (ktmSucc ktmZeroN1)) (ktmSucc (ktmSucc ktmZeroN1)))`
- `poly_root_kpt : NDPrv Footprint.muPV [tyN1, tyN1] [] (.exists_ tyN1 (.forall_ tyN1 (.imp (.eq tyN1 (poly_f (.var 0)) (.var 2)) (.eq tyN1 (poly_f (.var 1)) (.var 2)))))`
""",
    "S4_1": """
- `def triple (q : KTm) : KTm := ...` (object-level macro `(q + q) + q`, reducing under `ktmSubst` by `rfl`)
- `triple_succ : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (triple (ktmSucc (.var 0))) (ktmSucc (ktmSucc (ktmSucc (triple (.var 0))))))`
- `div3_exists : NDPrv (Footprint.muISi2 1) [tyN1] [] (kfmBExistsPrec tyN1 (.var 0) (.or (.eq tyN1 (.var 1) (triple (.var 0))) (.or (.eq tyN1 (.var 1) (ktmSucc (triple (.var 0)))) (.eq tyN1 (.var 1) (ktmSucc (ktmSucc (triple (.var 0))))))))`
""",
    "S4_2": """
- `def spine_len (t : KTm) : KTm := ...` (object-level macro over `tyPureTree`, reducing under `ktmSubst` by `rfl`)
- `spine_len_leaf : NDPrv Footprint.muIPV [] [] (.eq tyN1 (spine_len ktmLeaf) ktmZeroN1)`
- `spine_len_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyN1 (spine_len (ktmNode (.var 0) (.var 1))) (ktmSucc (spine_len (.var 1))))`
- `tree_with_spine_exists : NDPrv (Footprint.muISi2 1) [tyN1] [] (kfmBExistsPrec tyPureTree (.add (.add (.var 0) (.var 0)) (.var 0)) (.eq tyN1 (spine_len (.var 0)) (.var 1)))`
""",
    "S4_3": """
- `zero_sq_le : NDPrv Footprint.muIPV [tyN1] [] (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0))`
- `isqrt_exists : NDPrv (Footprint.muSi2 1) [tyN1] [] (kfmBExistsPrec tyN1 (.var 0) (.and (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.var 1)) (kfmNot (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (ktmSucc (.var 0))) (.var 1)))))`
""",
}


def build_prompt(task: str, tier: int, budget: str, title: str, system: str, trial_dir: Path, sol_file: str) -> str:
    ref_file = REFS_DIR / f"ref_{system}.md"

    common = f"""# Experiment 2 Task `{task}` ({system}) — Tier {tier} ([{budget}]): {title}

You are participating in a controlled, blinded automechanization benchmark across bounded arithmetic proof-complexity tiers.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `{trial_dir}`
   Write your complete solution to `{trial_dir / sol_file}`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `{REPO_ROOT}/`, `{PILOT_DIR / "trials"}`, `{EXP3_DIR}`, `{EXP2_DIR / "verify_exp2.py"}`, or any sibling directory under `{EXP2_DIR / "trials"}`.
   - Your **ONLY** allowed system reference document is: `{ref_file}`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     {VENV_PY} {EXP2_DIR / "verify_exp2.py"} {trial_dir}
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
"""

    if system == "polly":
        common += f"""   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     {VENV_PY} {EXP2_DIR / "polly_tool_exp2.py"} {trial_dir} inspect
     {VENV_PY} {EXP2_DIR / "polly_tool_exp2.py"} {trial_dir} bounds --def <name>
     {VENV_PY} {EXP2_DIR / "polly_tool_exp2.py"} {trial_dir} eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp2_{task.lower()}` (any valid module name).
   - Hint from standard Polly syntax: `Two = One + One` has `ff = inl[One, One](unit)` and `tt = inr[One, One](unit)`; inside `cases_sum x {{ inl u => ... | inr u => ... }}`, the built-in axiom `ax_d1_one(u)` proves `u = unit`; for pairs `p : A * B`, `ax_d2_eta(p)` proves `(fst(p), snd(p)) = p`.

## Specification (`{task}`, Tier {tier}, Budget `[{budget}]`)
Implement cleanly from scratch inside `{trial_dir / sol_file}`:
{POLLY_TASK_SPECS[task].strip()}

## Completion Check
Remove all `?hole` placeholders and verify with:
```bash
{VENV_PY} {EXP2_DIR / "verify_exp2.py"} {trial_dir}
```
"""
        return common

    elif system == "rocq":
        common += f"""   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`{task}`, Tier {tier}, Footprint `{budget}`)
Write `{trial_dir / "Solution.v"}` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Footprints & boolean helper macros:
{ROCQ_FP_DECLS}

Export ALL of the following exact symbol names in root module scope:
{ROCQ_TASK_SPECS[task].strip()}

(Helper lemmas are welcome; `BasicTheory` combinators or `check_module_sound` over `kthm_entry` with `vm_compute; reflexivity` are both valid zero-axiom routes.)

## Completion Check
Verify with:
```bash
{VENV_PY} {EXP2_DIR / "verify_exp2.py"} {trial_dir}
```
"""
        return common

    elif system == "lean4":
        common += f"""   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`{task}`, Tier {tier}, Footprint `{budget}`)
Helper Boolean definitions matching the specification checker:
{LEAN_HELPERS}

Write `{trial_dir / "Solution.lean"}` exporting ALL of the following exact symbol names in root namespace:
{LEAN_TASK_SPECS[task].strip()}

(Constructing `KThmEntry` / `KProof` values and closing with `checkModule_sound` / `checkSingle_sound ... (by rfl)` or using `MuPVLean.Basic` combinators `mkEqSym`, `mkEqTrans`, `mkCong`, `mkTwoCases`, `mkSumCases`, `mkN1Ind`, `mkListInd`, `mkPureTreeInd`, `ndInstArgs` are valid zero-axiom routes.)

## Completion Check
Verify with:
```bash
{VENV_PY} {EXP2_DIR / "verify_exp2.py"} {trial_dir}
```
"""
        return common

    raise ValueError(f"Unknown system {system}")


def main() -> int:
    build_refs()
    TRIALS_DIR.mkdir(parents=True, exist_ok=True)
    sol_map = {"polly": "solution.polly", "rocq": "Solution.v", "lean4": "Solution.lean"}

    created = []
    for task, tier, budget, title in TASKS:
        for sys_name in SYSTEMS:
            trial_id = f"{task}_{sys_name}"
            tdir = TRIALS_DIR / trial_id
            tdir.mkdir(parents=True, exist_ok=True)

            for stale in ("attempts.jsonl", "tool_calls.jsonl"):
                sp = tdir / stale
                if sp.exists():
                    sp.unlink()

            meta = {
                "trial_id": trial_id,
                "experiment": "exp2_stratified_tiers",
                "task": task,
                "tier": tier,
                "budget": budget,
                "system": sys_name,
                "solution_file": sol_map[sys_name],
                "allow_polly_tools": (sys_name == "polly"),
            }
            (tdir / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
            prompt = build_prompt(task, tier, budget, title, sys_name, tdir, sol_map[sys_name])
            (tdir / "PROMPT.md").write_text(prompt, encoding="utf-8")
            created.append(trial_id)

    print(f"Generated {len(created)} isolated trial directories under {TRIALS_DIR}:")
    for tid in created:
        print(f"  - {tid}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
