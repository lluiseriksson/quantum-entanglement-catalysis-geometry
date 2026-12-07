# Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry

**Universal $k c_k$ Amplification Floors, Qutrit-Qubit Envelopes, All-$\alpha$ Rényi Ceilings, Bidirectional Multi-Copy Separations, and Correlated-Catalysis Correlation Gaps**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Licenses:** Manuscript (`manuscript/main.tex`) under **CC-BY-4.0**; Lean 4 formalization and Python/SymPy verification code under **MIT**.

---

## Summary of Main Results

We establish five exact, non-asymptotic structural theorems (plus Corollary 2.1) governing deterministic catalysis, probabilistic LOCC catalytic amplification, multi-copy activation, and correlated entanglement catalysis across arbitrary dimensions $d \ge 2$, catalyst dimensions $k \ge 1$, and copy counts $n \ge 1$:

1. **Theorem 2.1 & Corollary 2.1 (Universal All-$d$, All-$k$ Catalytic Amplification Ceiling & Exact Sharpness):**
   - For all $d \ge 2$, $k \ge 1$, $p, q \in \Delta_d^{\downarrow}$, and $c \in \Delta_k^{\downarrow}$ with $c_k > 0$:
     $$P_{\max}(p \otimes c \to q \otimes c) \;\le\; \frac{P_{\max}(p \to q)}{k\, c_k}, \qquad p \otimes c \prec q \otimes c \;\Longrightarrow\; P_{\max}(p \to q) \ge k\, c_k,$$
     proved in three lines via discrete tail convexity and Jensen's inequality (immediately recovering uselessness of maximally entangled catalysts $c_k = 1/k$).
   - **Exact All-$k$, All-$t$ Sharpness:** For every $k \ge 2$ and $t \in (0, 1/k]$, the explicit $(k + 2)$-dimensional family $p^{(k)}(t) \to q^{(k)}(t)$ with two-level catalyst $c^{(k)}(t) = (\frac{1-t}{k-1}, \dots, \frac{1-t}{k-1}, t)$ achieves deterministic catalysis ($P_c = 1$) with $P_{\max}(p^{(k)}(t) \to q^{(k)}(t)) = k\, t = k\, c_k^{(k)}(t)$ identically. Letting $t \to 0^+$ at $k = 2, d = 4$ yields unbounded deterministic amplification $P_c/P_0 = \frac{1}{2t} \to \infty$ from a qubit catalyst of vanishing entanglement entropy $h_2(t) \to 0$.

2. **Theorem 3.1 (Exact Global Qutrit-Qubit Envelope & Catalyst-Dimension-Free All-$\alpha$ Rényi Probabilistic Ceiling):**
   - For every $p, q \in \Delta_3^{\downarrow}$ and every qubit catalyst $c_2 \in \Delta_2^{\downarrow}$:
     $$P_{\max}(p \otimes c_2 \to q \otimes c_2) \;\le\; \frac{P_0 + \sqrt{16 P_0 - 7 P_0^2}}{4}, \qquad \max_{p, q, c_2} \frac{P_c}{\sqrt{P_0}} = \sqrt{\frac{8}{7}}$$
     attained at unique $(P_0^*, q^*, c_2^*, p_1^*) = (\frac{2}{7}, (\frac{1}{2}, \frac{1}{2}, 0), (\frac{3}{4}, \frac{1}{4}), \frac{6}{7})$ (where $P_c^* = \frac{4}{7} = 2 P_0^*$) across the exact maximizer segment $p^*(\delta) = (\frac{6}{7}, \frac{1}{14} + \delta, \frac{1}{14} - \delta)$ ($\delta \in [0, \frac{1}{42}]$), with exact attainment for every $P_0 \in (0, 1]$.
   - For all $d \ge 2$, $k \ge 1$, and $n \ge 1$: $\max\bigl(P_{\max}(p \otimes c \to q \otimes c),\, P_{\max}(p^{\otimes n} \to q^{\otimes n})^{1/n}\bigr) \le \min\bigl(1,\, \inf_{\alpha \in (-\infty, 1]} (\sum p_i^\alpha / \sum q_i^\alpha)^{1/\alpha}\bigr)$, certifying a sharp $d = 3$ vs. $d = 4$ dimensional phase transition ($P_{\max}^{\mathrm{cat}} \to 0$ across all $k$ in $d = 3$ vs. $P_c = 1$ at $k = 2$ in $d = 4$).

3. **Theorem 4.1 (Exact Closed-Form $d = 4$ Qubit-Catalysis Polytope & Complete Bidirectional Multi-Copy Separation):**
   - Complete closed-form algebraic criterion (five piecewise-linear constraints in $x = t/(1-t) \in (0, 1]$ with $\le 9$ rational endpoints).
   - **Direction 1 ($n_{\min} = 2, k_{\min} = 3$):** Exact rational witness $p = (\frac{47}{100}, \frac{42}{100}, \frac{9}{100}, \frac{2}{100}) \to q = (\frac{71}{100}, \frac{14}{100}, \frac{14}{100}, \frac{1}{100})$ satisfies $p^{\otimes 2} \prec q^{\otimes 2}$, admits zero qubit catalyst ($L_1 = \frac{18}{71} > \frac{1}{4} = U_5$), and admits the explicit rational qutrit catalyst $c_3 = (\frac{9}{13}, \frac{3}{13}, \frac{1}{13})$.
   - **Direction 2 ($k_{\min} = 2, n_{\min}(\eta) = \Omega(1/\eta) \to \infty$):** For all $\eta \in (0, \frac{2}{25}]$, $p(\eta) = (1 - \frac{51}{10}\eta, \frac{43}{20}\eta, \frac{19}{10}\eta, \frac{21}{20}\eta) \to q(\eta) = (1 - 5\eta, 2\eta, 2\eta, \eta)$ is deterministically catalyzed by the single fixed qubit catalyst $c^* = (\frac{5}{8}, \frac{3}{8})$, yet fails $S_{n+1}(p(\eta)^{\otimes n}) > S_{n+1}(q(\eta)^{\otimes n})$ for every $1 \le n \le \lfloor \frac{10(1 - 5\eta)}{43\eta} + 1 \rfloor$.

4. **Theorem 5.1 (Exact Correlated-Catalysis Residual Correlation Floors, 2× Quantum-vs.-Classical Gap, & Uniform-Catalyst No-Go Law):**
   - For $p_1 > q_1$ and any $k$-dimensional catalyst $\omega_C$ (spectrum $c \in \Delta_k^{\downarrow}$): $\|\rho_{SC} - \rho_S \otimes \omega_C\|_1 \ge 2(p_1 - q_1) c_1 \ge \frac{2(p_1 - q_1)}{k}$ (quantum) vs. $\|P_{SC} - q \otimes c\|_1 \ge 4(p_1 - q_1) c_1 \ge \frac{4(p_1 - q_1)}{k}$ (classical, exact 2× gap via 4-block zero-marginal $L^1$ doubling), plus Pinsker mutual-information floors.
   - **Maximally-Entangled Correlated-Catalyst No-Go Law:** For every $p \not\prec q$ and every uniform catalyst $\omega_C = u_k$ ($k \ge 1$), $\|\rho_{SC} - \rho_S \otimes u_k\|_1 \ge 2\Delta_{\mathrm{maj}}(p \to q) > 0$ and $I(S:C)_\rho \ge \frac{2}{\ln 2}\Delta_{\mathrm{maj}}^2 > 0$ independent of $k$ (exact equality for all even $k = 2m$).

5. **Theorem 6.1 (Rank-$r$ Multi-Copy Probabilistic Ceiling, Non-Monotonicity, & Strict Qubit-Catalysis Dominance):**
   - For all $d \ge 2$, $n \ge 1$, and $r = \operatorname{rank}(q) \le d$ whenever $P_0$ is attained at $\ell = 2$ (and unconditionally for every qutrit pair $p, q \in \Delta_3^{\downarrow}$): $P_{\max}(p^{\otimes n} \to q^{\otimes n}) \le \frac{1 - (1 - \frac{r - 1}{r} P_0)^n}{1 - r^{-n}}$, collapsing at $n = 2$ to $\frac{2r P_0 - (r - 1) P_0^2}{r + 1}$ (exact attainment $\frac{4 P_0 - P_0^2}{3} > P_0$ at $r = 2, d = 3$ with strict 3-copy non-monotonicity $P_2 > P_0 > P_3$ for $\varepsilon \in (0, \frac{3-\sqrt{7}}{4})$).
   - Strict hierarchy $\frac{P_0 + \sqrt{16 P_0 - 7 P_0^2}}{4} > \frac{4 P_0 - P_0^2}{3} > P_0 > P_0^2$ for every $P_0 \in (0, 1)$ via $9(16 P_0 - 7 P_0^2) - (13 P_0 - 4 P_0^2)^2 = 8 P_0(1 - P_0)(18 - 11 P_0 + 2 P_0^2) > 0$.

---

## Independent Verification Artifacts

### 1. Zero-Mathlib Lean 4.36.0 Formalization (`lean/`)
- `lean/QuantumEntanglementCatalysis.lean` & `lean/AuditAxioms.lean`: **26** standalone cleared-denominator integer algebraic and positivity theorems (`-DwarningAsError=true`, `0 sorry`, 100% audited via `#print axioms` to depend on Lean 4 core axioms only).

```bash
cd lean
lake build QuantumEntanglementCatalysis
lake env lean -DwarningAsError=true AuditAxioms.lean
```

### 2. Zero-Float Exact Symbolic & Rational Suite (`scripts/` & `tests/`)
- `scripts/verify_quantum_entanglement_catalysis.py` & `tests/test_quantum_entanglement_catalysis.py`: **6** pytest test functions (`ZERO_FLOAT_AST_CLEAN`) verifying all-$k$ ($k = 2..6$) exact sharpness families, symbolic qutrit-qubit envelope & Rényi ceilings, exact $d = 4$ polytope & bidirectional multi-copy separations (up to $n = 23$ at $\eta = 1/100$), exact correlated-catalysis matrices & $4\times 4$ Bell zero-marginal operator, and exact $2$-copy / $3$-copy / qubit-catalysis hierarchy.

```bash
pytest -v tests/test_quantum_entanglement_catalysis.py
```
