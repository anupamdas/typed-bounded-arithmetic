#!/usr/bin/env python3
"""Generate web/dist/corpus.json deterministically from prover/examples/*.polly and prover/stdlib/*.polly."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = ROOT / "prover" / "examples"
STDLIB_DIR = ROOT / "prover" / "stdlib"
DIST_DIR = Path(__file__).resolve().parent / "dist"


TUTORIAL_SOURCE = """// Interactive Proof-Hole Tutorial in [IPV].
// Click either `?base` or `?step` below, inspect its local context (Gamma; Delta |- goal),
// then press "Fill Proof Holes" (or replace the holes by hand) and extract a poly-time program!
module interactive_hole_tutorial

def bnot (b : Two) : Two :=
  case b {
    inl u => tt
  | inr u => ff
  }

theorem [IPV] pred_decomp (n : N1) : exists (m : N1 <= n), n = 0 \\/ n = succ(m) := by {
  n1_ind n {
    zero => ?base
  | succ k ih => ?step
  }
}

theorem [IPV] bnot_inverse (b : Two) : exists (c : Two), bnot(c) = b := by {
  cases_sum b {
    inl u =>
      exists tt
      rw ax_d1_one(u)
      simp_eq
  | inr u =>
      exists ff
      rw ax_d1_one(u)
      simp_eq
  }
}
"""

TUTORIAL_SOLVED = """// Interactive Proof-Hole Tutorial in [IPV] — Solved!
// All goal holes are discharged and kernel-checked; try "Extract Pi_2" on `pred_decomp` or `bnot_inverse`.
module interactive_hole_tutorial

def bnot (b : Two) : Two :=
  case b {
    inl u => tt
  | inr u => ff
  }

theorem [IPV] n1_le_succ (x : N1) : x <= succ(x) := by {
  apply ax_s4(N1, x, inr[One, N1](x)) {
    right
    apply ax_s3_r(One, x, x) {
      right
      refl
    }
  }
}

theorem [IPV] pred_decomp (n : N1) : exists (m : N1 <= n), n = 0 \\/ n = succ(m) := by {
  n1_ind n {
    zero =>
      bexists 0 {
        refl
      } {
        left
        refl
      }
  | succ k ih =>
      bexists k {
        exact n1_le_succ(k)
      } {
        right
        refl
      }
  }
}

theorem [IPV] bnot_inverse (b : Two) : exists (c : Two), bnot(c) = b := by {
  cases_sum b {
    inl u =>
      exists tt
      rw ax_d1_one(u)
      simp_eq
  | inr u =>
      exists ff
      rw ax_d1_one(u)
      simp_eq
  }
}
"""


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def build_corpus() -> dict:
    entries = [
        # ---- Tutorial ----
        {
            "id": "tutorial_holes",
            "category": "tutorial",
            "section": "Tutorial",
            "title": "Interactive Goal-Hole Proof",
            "footprints": ["[IPV]"],
            "summary": (
                "Demonstrates live ?base and ?step goal holes inside N1 induction. "
                "Inspect the typed sequents (Gamma; Delta |- goal), click \"Fill Proof Holes\" "
                "to complete the [IPV] proof, and extract a polynomial-time Pi_2 witness."
            ),
            "filename": "interactive_hole_tutorial.polly",
            "source": TUTORIAL_SOURCE,
            "solved_source": TUTORIAL_SOLVED,
            "sample_exprs": [
                {"label": "bnot(tt)", "expr": "bnot(tt)"},
                {"label": "bnot(bnot(ff))", "expr": "bnot(bnot(ff))"},
            ],
            "featured_theorems": [
                {"name": "pred_decomp", "kind": "witness", "label": "Extract Pi_2 Witness"},
                {"name": "bnot_inverse", "kind": "witness", "label": "Extract bnot Inverse"},
            ],
        },
        # ---- Section 8 Case Studies ----
        {
            "id": "cook_levin_tseitin",
            "category": "case_study",
            "section": "§8.1",
            "title": "Cook–Levin & Tseitin Compilation",
            "footprints": ["[IPV]"],
            "summary": (
                "Constructive intuitionistic [IPV] formalization of PureTree NAND circuits (eval_nand_tree via rec def), "
                "tree mirror invariance (tree_ind), subterm clause membership (sub_auto), ground checking (decide), "
                "Tseitin 3-CNF soundness, and Pi_2 unsatisfiable-clause witness extraction."
            ),
            "filename": "cook_levin_tseitin.polly",
            "source": read_text(EXAMPLES_DIR / "cook_levin_tseitin.polly"),
            "sample_exprs": [
                {
                    "label": "eval_nand_tree(env=[1], node(leaf, node(leaf, leaf)))",
                    "expr": "eval_nand_tree(cons(tt, nil[Two]), node(leaf, node(leaf, leaf)))",
                },
                {
                    "label": "eval_cnf3([1,1,0], tseitin_nand_clauses(2, 3, 0, 1))",
                    "expr": "eval_cnf3(cons(tt, cons(tt, cons(ff, cons(ff, nil[Two])))), tseitin_nand_clauses(2, 3, 0, 1))",
                },
                {
                    "label": "cnf3_len(tseitin_nand_clauses(2, 3, 0, 1))",
                    "expr": "cnf3_len(tseitin_nand_clauses(2, 3, 0, 1))",
                },
            ],
            "featured_theorems": [
                {"name": "cook_levin_tseitin_witness", "kind": "witness", "label": "Extract Pi_2 Clause Witness"},
                {"name": "tseitin_nand_sound", "kind": "rocq", "label": "Slice Rocq Certificate"},
            ],
        },
        {
            "id": "karp_lipton_kpt",
            "category": "case_study",
            "section": "§8.2",
            "title": "Karp–Lipton & KPT SAT Self-Reducibility",
            "footprints": ["[IPV]", "[PV]"],
            "summary": (
                "Combines constructive [IPV] Cook–Krajicek local self-reducibility discrepancy checking (local_sr_err) "
                "and explicit Pi_2 clause-witness extraction with a classical [PV] 2-round KPT Student–Teacher SAT-advice protocol."
            ),
            "filename": "karp_lipton_kpt.polly",
            "source": read_text(EXAMPLES_DIR / "karp_lipton_kpt.polly"),
            "sample_exprs": [
                {
                    "label": "cand_sat_step(nil, [0])",
                    "expr": "cand_sat_step(nil[Clause3], cons(ff, nil[Two]))",
                },
                {
                    "label": "local_sr_err(tseitin_not_clauses(0, 1), [], tt)",
                    "expr": "local_sr_err(tseitin_not_clauses(0, 1), nil[Two], tt)",
                },
                {
                    "label": "eval_clause3([1], ((0, tt), ((0, ff), (0, ff))))",
                    "expr": "eval_clause3(cons(tt, nil[Two]), ((0, tt), ((0, ff), (0, ff))))",
                },
            ],
            "featured_theorems": [
                {"name": "karp_lipton_sat_kpt", "kind": "kpt", "label": "Extract 2-Round KPT Protocol"},
                {"name": "self_red_err_or_clause_witness", "kind": "witness", "label": "Extract Clause Witness"},
            ],
        },
        {
            "id": "p_simulation_pk_frege",
            "category": "case_study",
            "section": "§8.3",
            "title": "Propositional PK-to-Frege p-Simulation",
            "footprints": ["[IPV]"],
            "summary": (
                "Verified syntax-tree & DAG compiler in [IPV]: proves soundness of PureTree proof transformations (tree_ind) "
                "and compiles bounded PKDag derivations into FregeDag derivations via bounded rec def + list_ind, "
                "yielding a norm-bounded Pi_2 polynomial-time p-simulation witness."
            ),
            "filename": "p_simulation_pk_frege.polly",
            "source": read_text(EXAMPLES_DIR / "p_simulation_pk_frege.polly"),
            "sample_exprs": [
                {
                    "label": "check_pk_tree(tt, compile_pk_tree(node(leaf, leaf)))",
                    "expr": "check_pk_tree(tt, compile_pk_tree(node(leaf, leaf)))",
                },
                {
                    "label": "check_frege_dag([1], compile_pk_to_frege(cons((ff, 0), nil[PKStep])))",
                    "expr": "check_frege_dag(cons(tt, nil[Two]), compile_pk_to_frege(cons((ff, 0), nil[PKStep])))",
                },
                {
                    "label": "frege_len(compile_pk_to_frege(cons((tt, 0), cons((ff, 0), nil[PKStep]))))",
                    "expr": "frege_len(compile_pk_to_frege(cons((tt, 0), cons((ff, 0), nil[PKStep]))))",
                },
            ],
            "featured_theorems": [
                {"name": "pk_to_frege_p_simulation", "kind": "witness", "label": "Extract Pi_2 Compiler"},
            ],
        },
        {
            "id": "local_max_cut",
            "category": "case_study",
            "section": "§8.4",
            "title": "Weighted Graph Local Max-Cut",
            "footprints": ["[IPV]", "[IS12]"],
            "summary": (
                "Formalizes PLS Local Max-Cut in constructive [IS12]: uses rec def for edge_count and cut_weight, "
                "norm-preserving 1-flip moves, an existential [IPV] best-neighbor step, and Sigma^prec,+_1 N1 induction "
                "up to succ(edge_count(g)) to extract a polynomial-time hill-climbing optimizer."
            ),
            "filename": "local_max_cut.polly",
            "source": read_text(EXAMPLES_DIR / "local_max_cut.polly"),
            "sample_exprs": [
                {
                    "label": "cut_weight([0, 1], [(0, 1)])",
                    "expr": "cut_weight(cons(ff, cons(tt, nil[Two])), cons((0, 1), nil[Edge]))",
                },
                {
                    "label": "is_local_opt([(0, 1)], [0, 0])",
                    "expr": "is_local_opt(cons((0, 1), nil[Edge]), cons(ff, cons(ff, nil[Two])))",
                },
                {
                    "label": "is_local_opt([(0, 1)], [0, 1])",
                    "expr": "is_local_opt(cons((0, 1), nil[Edge]), cons(ff, cons(tt, nil[Two])))",
                },
            ],
            "featured_theorems": [
                {"name": "local_max_cut_search", "kind": "witness", "label": "Extract [IS12] PLS Search"},
                {"name": "best_neighbor_exists", "kind": "witness", "label": "Extract 1-Flip Step"},
            ],
        },
        {
            "id": "dyadic_local_search",
            "category": "case_study",
            "section": "§8.5",
            "title": "Dyadic Binary-Weighted Local Search",
            "footprints": ["[IPV]", "[IS22]", "[S22]"],
            "summary": (
                "Builds on std.dyadic and Theorem 5.2 constructive open Delta^sub_0 Excluded Middle (delta0_lem / by_cases) "
                "to formalize dyadic-weighted Max-Cut trajectories (flip_schedule), constructive Tier-2 [IS22] "
                "bitwidth optimality, and classical Tier-2 [S22] local-opt-or-dominating-cut dichotomy."
            ),
            "filename": "dyadic_local_search.polly",
            "source": read_text(EXAMPLES_DIR / "dyadic_local_search.polly"),
            "sample_exprs": [
                {
                    "label": "wedge_in_cut([0, 1], ((0, 1), [1]))",
                    "expr": "wedge_in_cut(cons(ff, cons(tt, nil[Two])), ((0, 1), cons(tt, nil[Two])))",
                },
                {
                    "label": "dyadic_lt([0], [1])",
                    "expr": "dyadic_lt(cons(ff, nil[Two]), cons(tt, nil[Two]))",
                },
                {
                    "label": "flip_schedule([0], [0, 0], 1)",
                    "expr": "flip_schedule(cons(ff, nil[Two]), cons(ff, cons(ff, nil[Two])), 1)",
                },
            ],
            "featured_theorems": [
                {"name": "dyadic_improving_step_witness", "kind": "witness", "label": "Extract Improving Step"},
                {"name": "dyadic_local_opt_or_dominating_cut_s22", "kind": "rocq", "label": "Slice Tier-2 Rocq Certificate"},
            ],
        },
        # ---- Foundational Showcases ----
        {
            "id": "extraction_showcase",
            "category": "showcase",
            "section": "Extraction",
            "title": "Multi-Tier Program Extraction Showcase",
            "footprints": ["[IPV]", "[IS12]", "[PV]", "[S12]"],
            "summary": (
                "Demonstrates Layer 4 program extraction across all tier-0/1 theories: constructive [IPV] Pi_2 witnesses, "
                "[IS12] doubling witness, classical [PV] ¬¬-translated flag and 2-round Drinker KPT protocol, "
                "and classical [S12] integer halving witness."
            ),
            "filename": "extraction_showcase.polly",
            "source": read_text(EXAMPLES_DIR / "extraction_showcase.polly"),
            "sample_exprs": [
                {"label": "bnot(tt)", "expr": "bnot(tt)"},
                {"label": "pred_n1(4)", "expr": "pred_n1(4)"},
                {"label": "w2_head_is_tt([1, 0])", "expr": "w2_head_is_tt(cons(tt, cons(ff, nil[Two])))"},
            ],
            "featured_theorems": [
                {"name": "bnot_inverse", "kind": "witness", "label": "Extract bnot_inverse"},
                {"name": "kpt_drinker_w2", "kind": "kpt", "label": "Extract Drinker KPT"},
                {"name": "classical_s12_half_witness", "kind": "witness", "label": "Extract n/2 [S12]"},
            ],
        },
        {
            "id": "inductive_and_ph",
            "category": "showcase",
            "section": "Basics",
            "title": "Inductive Sorts, Map & Polynomial Hierarchy",
            "footprints": ["[IPV]", "[IS12]", "[PV]"],
            "summary": (
                "Concise tour of initial-algebra sorts (Two, N1, W2, EmptyMu), functorial map, "
                "strict/erased substructure proofs, positive [IS12] induction, and classical [PV] LEM."
            ),
            "filename": "inductive_and_ph.polly",
            "source": read_text(EXAMPLES_DIR / "inductive_and_ph.polly"),
            "sample_exprs": [
                {"label": "bnot(ff)", "expr": "bnot(ff)"},
            ],
            "featured_theorems": [
                {"name": "sigma1_pos_self_witness", "kind": "witness", "label": "Extract [IS12] Witness"},
            ],
        },
        {
            "id": "tally_arith",
            "category": "showcase",
            "section": "Basics",
            "title": "Tally Integer Arithmetic (N1)",
            "footprints": ["[IPV]"],
            "summary": (
                "Pure [IPV] unary tally arithmetic proving commutativity, associativity, "
                "and predecessor identities by structural N1 induction."
            ),
            "filename": "tally_arith.polly",
            "source": read_text(EXAMPLES_DIR / "tally_arith.polly"),
            "sample_exprs": [
                {"label": "(2 + 3) * 4", "expr": "(2 + 3) * 4"},
                {"label": "pred(succ(7))", "expr": "pred(succ(7))"},
            ],
            "featured_theorems": [
                {"name": "add_comm", "kind": "rocq", "label": "Slice Rocq Certificate"},
            ],
        },
        # ---- Standard Library ----
        {
            "id": "std_bool",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.bool — Booleans (Two)",
            "footprints": ["[IPV]"],
            "summary": "Booleans Two = 1 + 1 with bnot, band, bor, beq, De Morgan, and equational iff lemmas.",
            "filename": "bool.polly",
            "source": read_text(STDLIB_DIR / "bool.polly"),
            "sample_exprs": [
                {"label": "band(tt, bnot(ff))", "expr": "band(tt, bnot(ff))"},
                {"label": "beq(tt, ff)", "expr": "beq(tt, ff)"},
            ],
            "featured_theorems": [],
        },
        {
            "id": "std_tally",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.tally — Tally Naturals (N1)",
            "footprints": ["[IPV]"],
            "summary": "Tally arithmetic, monus, boolean comparison n1_leb/n1_eqb, and ring/order lemmas in [IPV].",
            "filename": "tally.polly",
            "source": read_text(STDLIB_DIR / "tally.polly"),
            "sample_exprs": [
                {"label": "monus(7, 3)", "expr": "monus(7, 3)"},
                {"label": "n1_leb(4, 9)", "expr": "n1_leb(4, 9)"},
            ],
            "featured_theorems": [],
        },
        {
            "id": "std_list",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.list — Binary Strings & Lists (W2)",
            "footprints": ["[IPV]"],
            "summary": "Binary words W2 = List(Two) with bounded iteration length/append/flip and irrelevance theorems.",
            "filename": "list.polly",
            "source": read_text(STDLIB_DIR / "list.polly"),
            "sample_exprs": [
                {"label": "w2_len([1, 0, 1])", "expr": "w2_len(cons(tt, cons(ff, cons(tt, nil[Two]))))"},
                {"label": "w2_flip([1, 0, 1])", "expr": "w2_flip(cons(tt, cons(ff, cons(tt, nil[Two]))))"},
            ],
            "featured_theorems": [],
        },
        {
            "id": "std_tree",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.tree — Pure Binary Trees (PureTree)",
            "footprints": ["[IPV]"],
            "summary": "PureTree with bounded mirror, node_count, leaf_count, and irrelevance lemmas.",
            "filename": "tree.polly",
            "source": read_text(STDLIB_DIR / "tree.polly"),
            "sample_exprs": [
                {"label": "node_count(node(leaf, node(leaf, leaf)))", "expr": "node_count(node(leaf, node(leaf, leaf)))"},
                {"label": "leaf_count(mirror(node(leaf, leaf)))", "expr": "leaf_count(mirror(node(leaf, leaf)))"},
            ],
            "featured_theorems": [],
        },
        {
            "id": "std_delta0",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.delta0 — Constructive Witnessing",
            "footprints": ["[IPV]"],
            "summary": "Constructive [IPV] Pi_2 witnessing over W2 (w2_first_tt_witness) and Two.",
            "filename": "delta0.polly",
            "source": read_text(STDLIB_DIR / "delta0.polly"),
            "sample_exprs": [
                {"label": "w2_has_tt([0, 0, 1])", "expr": "w2_has_tt(cons(ff, cons(ff, cons(tt, nil[Two]))))"},
            ],
            "featured_theorems": [
                {"name": "w2_first_tt_witness", "kind": "witness", "label": "Extract First '1' Witness"},
            ],
        },
        {
            "id": "std_prop",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.prop — 3-CNF & Tseitin Gadgets",
            "footprints": ["[IPV]"],
            "summary": "3-CNF evaluator, Tseitin AND/NOT gadgets, soundness, and unsatisfiable-clause witness extraction.",
            "filename": "prop.polly",
            "source": read_text(STDLIB_DIR / "prop.polly"),
            "sample_exprs": [
                {"label": "eval_cnf3([1, 1], tseitin_not_clauses(1, 0))", "expr": "eval_cnf3(cons(tt, cons(tt, nil[Two])), tseitin_not_clauses(1, 0))"},
                {"label": "eval_cnf3([1, 0], tseitin_not_clauses(1, 0))", "expr": "eval_cnf3(cons(tt, cons(ff, nil[Two])), tseitin_not_clauses(1, 0))"},
            ],
            "featured_theorems": [
                {"name": "cnf3_unsat_clause_witness", "kind": "witness", "label": "Extract Falsified Clause"},
            ],
        },
        {
            "id": "std_dyadic",
            "category": "stdlib",
            "section": "stdlib",
            "title": "std.dyadic — Dyadic Binary Numerals",
            "footprints": ["[IPV]"],
            "summary": "MSB-first dyadic binary numerals with carry-ripple dyadic_succ, single-pass shortlex comparator dyadic_lt, totality, and strict totality.",
            "filename": "dyadic.polly",
            "source": read_text(STDLIB_DIR / "dyadic.polly"),
            "sample_exprs": [
                {"label": "dyadic_succ([1, 1])", "expr": "dyadic_succ(cons(tt, cons(tt, nil[Two])))"},
                {"label": "dyadic_lt([0, 1], [1, 0])", "expr": "dyadic_lt(cons(ff, cons(tt, nil[Two])), cons(tt, cons(ff, nil[Two])))"},
                {"label": "dyadic_max([0, 1], [1])", "expr": "dyadic_max(cons(ff, cons(tt, nil[Two])), cons(tt, nil[Two]))"},
            ],
            "featured_theorems": [
                {"name": "dyadic_zero_or_pos_witness", "kind": "witness", "label": "Extract Positivity Witness"},
            ],
        },
    ]

    return {
        "schema_version": 1,
        "title": "Polly Typed Bounded Arithmetic Corpus",
        "entries": entries,
    }


def main() -> None:
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    corpus = build_corpus()
    out_path = DIST_DIR / "corpus.json"
    out_path.write_text(json.dumps(corpus, indent=2), encoding="utf-8")
    print(f"wrote {len(corpus['entries'])} entries to {out_path}")


if __name__ == "__main__":
    main()
