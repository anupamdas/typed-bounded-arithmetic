From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print check_entry.
Search kproof.
Eval cbv delta [check_kaxiom] in (fun G tau s u v => check_kaxiom G (KAx_D3_BetaL tau s u v)).
Eval cbv delta [check_kaxiom] in (fun G sigma t u v => check_kaxiom G (KAx_D3_BetaR sigma t u v)).
Eval cbv delta [check_kaxiom] in (fun G z => check_kaxiom G (KAx_D3_Exhaust z)).

Check __probe_stop.
