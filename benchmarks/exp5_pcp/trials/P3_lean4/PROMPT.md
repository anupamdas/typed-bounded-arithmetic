# Experiment 5 Task `P3` (lean4) — Budget `[IPV]`: Walsh-Hadamard Alphabet Reduction & BLR Gadget (Pich Props 7.6-7.7 / cc2+prox)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`P3`, Footprint `IPV`)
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

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_lean4/Solution.lean`:
**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

Fixed object-level types & macros matching the specification checker:
```lean
private def tySym4 : Ty := .prod tyTwo tyTwo
private def tyWH4 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def tyAssign4 : Ty := tyList tySym4
private def tyProofWH : Ty := tyList tyWH4
private def tyCon2_4 : Ty := .prod (.prod tyN1 tyN1) tySym4
private def tyCSP2_4 : Ty := tyList tyCon2_4

private def _sym4Nth (u idx : KTm) : KTm := _listNth tySym4 (.pair ktmFF ktmFF) u idx
private def _wh4Nth (p idx : KTm) : KTm := _listNth tyWH4 (.pair (.pair ktmFF ktmFF) (.pair ktmFF ktmFF)) p idx
private def _whEncode (a : KTm) : KTm := .pair (.pair ktmFF (.snd a)) (.pair (.fst a) (_bxor (.fst a) (.snd a)))
private def _whDecode (t : KTm) : KTm := .pair (.fst (.snd t)) (.snd (.fst t))
private def _whIsLinear (t : KTm) : KTm :=
  _band (_beq (.fst (.fst t)) ktmFF) (_beq (_bxor (.fst (.snd t)) (.snd (.fst t))) (.snd (.snd t)))
private def _wh4Eq (a b : KTm) : KTm :=
  _band (_band (_beq (.fst (.fst a)) (.fst (.fst b))) (_beq (.snd (.fst a)) (.snd (.fst b))))
        (_band (_beq (.fst (.snd a)) (.fst (.snd b))) (_beq (.snd (.snd a)) (.snd (.snd b))))
private def _evalCon2_4Vals (a b d : KTm) : KTm :=
  _band (_beq (_bxor (.fst a) (.fst b)) (.fst d)) (_beq (_bxor (.snd a) (.snd b)) (.snd d))
private def _chkBLR0I (p c : KTm) : KTm := _beq (.fst (.fst (_wh4Nth p (.fst (.fst c))))) ktmFF
private def _chkBLR1I (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.fst (.fst c))))) (.snd (.fst (_wh4Nth p (.fst (.fst c)))))) (.snd (.snd (_wh4Nth p (.fst (.fst c)))))
private def _chkBLR0J (p c : KTm) : KTm := _beq (.fst (.fst (_wh4Nth p (.snd (.fst c))))) ktmFF
private def _chkBLR1J (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.snd (.fst c))))) (.snd (.fst (_wh4Nth p (.snd (.fst c)))))) (.snd (.snd (_wh4Nth p (.snd (.fst c)))))
private def _chkXorE1 (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.fst (.fst c))))) (.fst (.snd (_wh4Nth p (.snd (.fst c)))))) (.fst (.snd c))
private def _chkXorE12 (p c : KTm) : KTm :=
  _beq (_bxor (.snd (.snd (_wh4Nth p (.fst (.fst c))))) (.snd (.snd (_wh4Nth p (.snd (.fst c)))))) (_bxor (.fst (.snd c)) (.snd (.snd c)))

def eval_2csp4_at (cap u phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo
        (_evalCon2_4Vals (_sym4Nth (ktmShift (ktmShift u)) (.fst (.fst (.fst (.var 0)))))
                         (_sym4Nth (ktmShift (ktmShift u)) (.snd (.fst (.fst (.var 0)))))
                         (.snd (.fst (.var 0))))
        (.snd (.var 0))))
    cap
def eval_2csp4 (u phi : KTm) : KTm := eval_2csp4_at (.norm phi) u phi

def eval_2csp4_dec_at (cap p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo
        (_evalCon2_4Vals (_whDecode (_wh4Nth (ktmShift (ktmShift p)) (.fst (.fst (.fst (.var 0))))))
                         (_whDecode (_wh4Nth (ktmShift (ktmShift p)) (.snd (.fst (.fst (.var 0))))))
                         (.snd (.fst (.var 0))))
        (.snd (.var 0))))
    cap
def eval_2csp4_dec (p phi : KTm) : KTm := eval_2csp4_dec_at (.norm phi) p phi

def alpha_red_at (cap p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_chkBLR0I (ktmShift (ktmShift p)) (.fst (.var 0)))
        (ktmCons tyTwo (_chkBLR1I (ktmShift (ktmShift p)) (.fst (.var 0)))
          (ktmCons tyTwo (_chkBLR0J (ktmShift (ktmShift p)) (.fst (.var 0)))
            (ktmCons tyTwo (_chkBLR1J (ktmShift (ktmShift p)) (.fst (.var 0)))
              (ktmCons tyTwo (_chkXorE1 (ktmShift (ktmShift p)) (.fst (.var 0)))
                (ktmCons tyTwo (_chkXorE12 (ktmShift (ktmShift p)) (.fst (.var 0)))
                  (.snd (.var 0)))))))))
    cap
def alpha_red (p phi : KTm) : KTm := alpha_red_at (.add (.norm phi) (.norm phi)) p phi

def wh_consistent (u p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyTwo phi
    (.case (.var 0) ktmTT
      (_band
        (_band (_wh4Eq (_wh4Nth (ktmShift (ktmShift p)) (.fst (.fst (.fst (.var 0)))))
                       (_whEncode (_sym4Nth (ktmShift (ktmShift u)) (.fst (.fst (.fst (.var 0)))))))
               (_wh4Eq (_wh4Nth (ktmShift (ktmShift p)) (.snd (.fst (.fst (.var 0)))))
                       (_whEncode (_sym4Nth (ktmShift (ktmShift u)) (.snd (.fst (.fst (.var 0))))))))
        (.snd (.var 0))))
    ktmTT
```

Export `w2_len`, `count_ff`, `[IPV]` equations (`w2_len_nil`, `w2_len_cons`, `count_ff_nil`, `count_ff_cons`), and ALL `[IPV]` theorems:
- `eval_2csp4_at_nil`, `eval_2csp4_at_cons` (`|cons(c, rest)| <= cap -> ...`)
- `eval_2csp4_dec_at_nil`, `eval_2csp4_dec_at_cons` (`|cons(c, rest)| <= cap -> ...`)
- `alpha_red_at_nil`, `alpha_red_at_cons` (`|cons(c, rest)| + |cons(c, rest)| <= cap -> ...`)
- `wh_consistent_nil`, `wh_consistent_cons`
- `wh_blr_iff_codeword : NDPrv Footprint.muIPV [tyWH4] [] (.and (.imp (.eq tyTwo (_whIsLinear (.var 0)) ktmTT) (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0))))) (.imp (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0)))) (.eq tyTwo (_whIsLinear (.var 0)) ktmTT)))`
- `alpha_red_count : NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] [] (.eq tyN1 (w2_len (alpha_red (.var 1) (.var 2))) (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 0) (.var 2)))))`
- `alpha_red_complete : NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] [] (.imp (.eq tyN1 (count_ff (eval_2csp4 (.var 0) (.var 2))) ktmZeroN1) (.imp (.eq tyTwo (wh_consistent (.var 0) (.var 1) (.var 2)) ktmTT) (.eq tyN1 (count_ff (alpha_red (.var 1) (.var 2))) ktmZeroN1)))`
- `alpha_red_unsat_le : NDPrv Footprint.muIPV [tyProofWH, tyCSP2_4] [] (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec (.var 0) (.var 1))) (count_ff (alpha_red (.var 0) (.var 1))))`
- `alpha_red_gap_preserve : NDPrv Footprint.muIPV [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] [] (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_2csp4 (.var 2) (.var 4)))) (.mul (.var 1) (count_ff (eval_2csp4_dec (.var 3) (.var 4))))) (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (alpha_red (.var 3) (.var 4)))) (.mul (.mul (ktmNat 6) (.var 1)) (count_ff (alpha_red (.var 3) (.var 4))))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_lean4
```
