# ballantine-orellana-schur-square

Resolution of the Lex-Minimality Conjecture, sharp staircase necessity, and counterexamples to Conjectures I, II, and 3.6 and intended Corollary 6.5 of Ballantine and Orellana (*Electronic J. Combin.* 21(3), 2014, #P3.46, arXiv:1310.2930).

Author: Lluis Eriksson

## Main Results

1. **Bipartite Schur Reduction (all n):** For partitions $\nu \subseteq \mu$ with $|\mu| = |\nu| + 1$ and $m \ge \mu_1 + \ell(\mu)$, the difference $s_{\mu'} s_{\mu^c} - s_{\nu'} s_{\nu^c}$ is Schur-positive if and only if $\langle s_{\mu/\eta}, s_{\mu'/\tau} \rangle \ge \langle s_{\nu/\eta}, s_{\nu'/\tau} \rangle$ for all $\eta \subseteq \nu$ and $\tau \vdash |\eta|$.
2. **Unconditional Proof of the Lex-Minimality Conjecture (all partitions $\beta$):** Using the skew-shape row dominance theorem (McNamara, *J. Combin.* 5(1), 2014, Prop. 3.1; self-contained proof included), for every partition $\beta$ with $\kappa = \beta \cap \beta'$ and $\eta_0 = r(\beta/\kappa)$, every occurring $\eta$ in $s_{\beta'} s_{\beta^c}$ satisfies $\sum_{s=1}^t (\eta_0)_s \le \sum_{s=1}^t \eta_s$ for all $t \ge 1$ (hence $\eta_0 \le_{\mathrm{lex}} \eta$), and $c_{\beta', \beta^c}^{\eta_0^c + \eta_0'} = 1$.
3. **Sharp Staircase Necessity (all partitions $\nu, \mu$):** If $\mu = \nu \cup \{(k, j)\}$ covers $\nu$, then $\delta_{j+k-1} \subseteq \mu$. This establishes the restricted implication $[\mu \text{ covers } \nu \land \text{(C1)}] \implies \text{(C2)}$, unconditional uniqueness (BO14 Cor. 3.13), and unconditional non-iterability (BO14 Cor. 3.15).
4. **Counterexamples to Conjectures I/II/3.6 and Intended Corollary 6.5:**
   - **Global minimality ($n = 27$, self-conjugate):** $\nu_{27} = \delta_7 \setminus \{(4,4)\} = (7,6,5,3,3,2,1)$ is covered by $\delta_7 = (7,6,5,4,3,2,1)$ (95,316 nonzero pairs, 0 neg, 16 zeros), failing (C1') and (C1) in both orientations. All 6,894 staircase candidates with $1 \le n \le 26$ (3,462 conjugation reps) are certified positive with 0 failures (`scripts/verify_staircase_le26.py`).
   - **Non-self-conjugate counterexamples:** $\nu_{28} = (8,6,5,3,3,2,1) \to (8,6,5,4,3,2,1)$ (158,373 pairs, 0 neg, 30 zeros) and $\nu_{35} = \delta_8 \setminus \{(4,5)\} \to \delta_8$ (950,288 pairs, 0 neg, 16 zeros).
   - **Intended Corollary 6.5 ($n = 5$, minimal among nonempty SC partitions, and $n = 14$):** $\nu_5 = (3,1,1) \to \delta_3$ (also implied by BO14 Theorem 5.6; directly verified in $(6^6)$ via Jacobi-Trudi) and $\nu_{14} = (5,4,2,2,1) \to \delta_5$.

## Verification Layers

- **Analytical proofs (`paper/main.tex`):** Bipartite reduction, skew-shape row dominance, Lex-Minimality Conjecture, staircase necessity, uniqueness, non-iterability, minimality bound ($n \ge 27$), infinite family failing (C1')/(C1) ($s, i \ge 3$), and weight-5 nonempty SC minimality.
- **Exact integer Python (`scripts/verify_zero_float.py`, `scripts/verify_staircase_le26.py`, `data/certificates.json`, `data/staircase_le26.json`):** Syntactic AST audit `(0, 0, 0)` on `verify_zero_float.py`; exact verification of `nu5`, `nu14`, `nu27`, `nu28`, `nu35`, L-shape equality formulas, Lex-Minimality ($n \le 12$, type-1 $n \le 16$), all 1,770 pairs ($n \le 14$), pair-predicate equivalence ($n \le 20$), and all 6,894 staircase candidate pairs ($n \le 26$).
- **Independent cross-verification (`scripts/verify_independent.py`):** Direct Jacobi-Trudi expansion in $(6^6)$ (`nu5` only), full transpose-LR verification (`nu5`, `nu14`, `nu27`), sampled transpose-LR (`nu28`, `nu35`), and 80-digit `mpmath` Aitken determinant checks (352 sampled skew shapes).
- **Pure-Init Lean 4.36.0 (`lean/BO14.lean`, `lean/AuditAxioms.lean`):** 55 audited declarations (`warningAsError = true`, no Mathlib, zero `sorry`, zero `native_decide`, axioms in `{propext, Classical.choice, Quot.sound}`: 26 none, 17 `{propext}`, 3 `{propext, Quot.sound}`, 9 all three), rechecked with `leanchecker --fresh BO14`.
- **Tests, parity & checksums:** `pytest -W error tests/` (9 passed), `scripts/check_tex_parity.py`, and LF `SHA256SUMS` (19 files).
