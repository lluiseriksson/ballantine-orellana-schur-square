# ballantine-orellana-schur-square

Resolution of the Lex-Minimality Conjecture, sharp staircase necessity, and exact counterexamples to Conjectures I, II, and 3.6 and Corollary 6.5 of Ballantine and Orellana (*Electronic J. Combin.* 21(3), 2014, #P3.46, arXiv:1310.2930).

Author: Lluis Eriksson

## Main Results

1. **Bipartite Schur Reduction (all n):** For partitions $\nu \subseteq \mu$ with $|\mu| = |\nu| + 1$ and $m \ge \mu_1 + \ell(\mu)$, the difference $s_{\mu'} s_{\mu^c} - s_{\nu'} s_{\nu^c}$ is Schur-positive if and only if $\langle s_{\mu/\eta}, s_{\mu'/\delta} \rangle \ge \langle s_{\nu/\eta}, s_{\nu'/\delta} \rangle$ for all $\eta \subseteq \nu$ and $\delta \vdash |\eta|$.
2. **Unconditional Proof of the Lex-Minimality Conjecture (all partitions $\beta$):** Using a self-contained skew-shape row dominance lemma, for every partition $\beta$ with $\kappa = \beta \cap \beta'$ and $\eta_0 = r(\beta/\kappa)$, every occurring $\eta$ in $s_{\beta'} s_{\beta^c}$ satisfies $\sum_{s=1}^t (\eta_0)_s \le \sum_{s=1}^t \eta_s$ for all $t \ge 1$ (hence $\eta_0 \le_{\mathrm{lex}} \eta$), and $c_{\beta', \beta^c}^{\eta_0^c + \eta_0'} = 1$.
3. **Sharp Staircase Necessity (all partitions $\nu, \mu$):** If $\mu = \nu \cup \{(k, j)\}$ covers $\nu$, then $\delta_{j+k-1} \subseteq \mu$. This unconditionally proves the entire "only if" direction of Ballantine and Orellana's Conjecture 3.6, uniqueness of covers (Corollary 3.13), and non-iterability of covers (Corollary 3.15).
4. **Counterexamples to Conjectures I/II/3.6 and Corollary 6.5:**
   - Corollary 6.5 (no self-conjugate partition is covered) fails at $n = 5$: $\nu_5 = (3,1,1)$ is self-conjugate and covered by $\delta_3 = (3,2,1)$ (also $n = 14$: $(5,4,2,2,1) \to \delta_5$).
   - Conjectures I, II, and 3.6 fail minimally at $n = 27$: $\nu_{27} = \delta_7 \setminus \{(4,4)\} = (7,6,5,3,3,2,1)$ (self-conjugate) is covered by $\delta_7 = (7,6,5,4,3,2,1)$ (all 95,316 nonzero pairs verified exact integer, 0 negative, 16 zeros).
   - Non-self-conjugate counterexample at $n = 35$: $\nu_{35} = \delta_8 \setminus \{(4,5)\} = (8,7,6,4,4,3,2,1)$ is covered by $\delta_8 = (8,7,6,5,4,3,2,1)$ (all 950,288 nonzero pairs verified exact integer, 0 negative, 16 zeros).

## Verification Layers

- **Analytical proofs (`paper/main.tex`):** Bipartite reduction, skew-shape dominance, Lex-Minimality Conjecture, staircase necessity (mirror-corner obstruction and column/row stripping), uniqueness, non-iterability, minimality bound $n \ge 27$, and infinite family failing (C1') for all $s, i \ge 3$.
- **Exact zero-float Python (`scripts/verify_zero_float.py`, `data/certificates.json`):** AST purity `(0, 0, 0)` (zero float literals, zero float/complex calls, zero true divisions). Exact integer verification of `nu5`, `nu14`, `nu27`, `nu35`, Lex-Minimality for $n \le 12$ and type-1 $n \le 16$, covering criterion for $n \le 14$, and `(C1')=(C1)=staircase` for $n \le 20$.
- **Independent cross-verification (`scripts/verify_independent.py`):** Direct Jacobi-Trudi product expansion in $(6^6)$ for `nu5`, transpose Littlewood-Richardson identity for all of `nu5`, `nu14`, `nu27` and sampled layers of `nu35`, and 80-digit `mpmath` Aitken determinant dimension checks.
- **Test suite (`tests/test_bo14.py`):** Run with `pytest -W error tests/`.
- **Pure-Init Lean 4.36.0 (`lean/BO14.lean`, `lean/AuditAxioms.lean`):** 48 kernel-checked declarations under `warningAsError = true`, all axioms contained in `{propext, Classical.choice, Quot.sound}`, verified with `leanchecker --fresh BO14`.
- **LaTeX parity & checksums:** `scripts/check_tex_parity.py` and `SHA256SUMS` (LF line endings).

## Reproducing

```bash
python3 -W error scripts/verify_zero_float.py
python3 -W error scripts/verify_independent.py
pytest -W error tests/
python3 -W error scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh BO14
cd .. && sha256sum -c SHA256SUMS
```
