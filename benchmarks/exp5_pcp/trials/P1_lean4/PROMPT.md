# Experiment 5 Task `P1` (lean4) — Budget `[IPV+PV]`: PCP(log n, 1) subseteq NP & KPT Transcript Witness (Pich Thm 7.0)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`P1`, Footprint `IPV+PV`)
Shared list/boolean helpers matching the specification checker:
```lean
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
private def _beq  (a b : KTm) : KTm := .case a (ktmShift (_bnot b)) (ktmShift b)

private def _listHead (elt : Ty) (dflt xs : KTm) : KTm :=
  .case (.out xs) (ktmShift dflt) (.fst (.var 0))
private def _listTail (elt : Ty) (xs : KTm) : KTm :=
  .case (.out xs) (ktmNil elt) (.snd (.var 0))
private def _listDrop (elt : Ty) (xs k : KTm) : KTm :=
  .iter fN1 (tyList elt) k
    (.case (.var 0) (ktmShift (ktmShift xs)) (_listTail elt (.var 0)))
    xs
private def _listNth (elt : Ty) (dflt xs idx : KTm) : KTm :=
  _listHead elt dflt (_listDrop elt xs idx)
private def _w2Nth (w idx : KTm) : KTm := _listNth tyTwo ktmFF w idx
```

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_lean4/Solution.lean`:
**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

Fixed object-level types & macros matching the specification checker:
```lean
private def tyTbl2 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def tyCoin2 : Ty := .prod (.prod tyN1 tyN1) tyTbl2
private def tyPCPVerifier : Ty := tyList tyCoin2

private def _evalTbl2 (tbl b1 b2 : KTm) : KTm :=
  .case b1
    (.case (ktmShift b2) (.fst (.fst (ktmShift (ktmShift tbl)))) (.snd (.fst (ktmShift (ktmShift tbl)))))
    (.case (ktmShift b2) (.fst (.snd (ktmShift (ktmShift tbl)))) (.snd (.snd (ktmShift (ktmShift tbl)))))
private def _evalCoin (pi c : KTm) : KTm :=
  _evalTbl2 (.snd c) (_w2Nth pi (.fst (.fst c))) (_w2Nth pi (.snd (.fst c)))

def extract_transcript_at (cap pi v : KTm) : KTm :=
  .iter (fList tyCoin2) tyW2 v
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalCoin (ktmShift (ktmShift pi)) (.fst (.var 0))) (.snd (.var 0))))
    cap
def extract_transcript (pi v : KTm) : KTm :=
  extract_transcript_at (.norm v) pi v

def coin_count_at (cap v : KTm) : KTm :=
  .iter (fList tyCoin2) tyN1 v
    (.case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0))))
    cap
def coin_count (v : KTm) : KTm :=
  coin_count_at (.norm v) v
```

Export ALL of the following exact symbol names in root namespace (keeping the exact definitions above, and each `KTm` macro reducing under `ktmSubst` on closed sample terms by `rfl`):
- `def check_transcript (t : KTm) : KTm`, `def w2_len (t : KTm) : KTm`, `def count_tt (t : KTm) : KTm`
- `extract_transcript_at_nil : NDPrv Footprint.muIPV [tyN1, tyW2] [] (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil tyCoin2)) (ktmNil tyTwo))`
- `extract_transcript_at_cons : NDPrv Footprint.muIPV [tyN1, tyW2, tyCoin2, tyPCPVerifier] [] (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 2) (.var 3))) (.var 0)) (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmCons tyCoin2 (.var 2) (.var 3))) (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3)))))`
- `coin_count_at_nil : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (coin_count_at (.var 0) (ktmNil tyCoin2)) ktmZeroN1)`
- `coin_count_at_cons : NDPrv Footprint.muIPV [tyN1, tyCoin2, tyPCPVerifier] [] (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 1) (.var 2))) (.var 0)) (.eq tyN1 (coin_count_at (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))) (ktmSucc (coin_count_at (.var 0) (.var 2)))))`
- `check_transcript_nil : NDPrv Footprint.muIPV [] [] (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT)`
- `check_transcript_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1))) (_band (.var 0) (check_transcript (.var 1))))`
- `w2_len_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)`
- `w2_len_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))`
- `count_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1)`
- `count_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1))))))`
- `transcript_len : NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] [] (.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))`
- `accept_le_coins : NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] [] (.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))`
- `transcript_accepts_iff : NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] [] (.and (.imp (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT) (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))) (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)))`
- `pcp_soundness_rejects_np : NDPrv Footprint.muIPV [tyW2, tyCoin2, tyPCPVerifier] [] (.imp (.sub tyN1 tyN1 (.add (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))))) (coin_count (ktmCons tyCoin2 (.var 1) (.var 2)))) (kfmNot (.eq tyTwo (check_transcript (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) ktmTT)))`
- `pcp_np_witness_kpt : NDPrv Footprint.muPV [tyPCPVerifier] [] (.exists_ tyW2 (.forall_ tyW2 (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2))) (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2))) (.eq tyTwo (check_transcript (.var 1)) ktmTT)))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_lean4
```
