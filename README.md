# ARR-2026-4X7V0HX1P584ERK0 (v2) — Universal All-q Rényi-q Silver-Mean Extremality, Golden–Silver Phase Transition, and Third-Level Spectral Hierarchy for Three-Gap Dispersion Measures

Official public MIT companion repository for **AIRR record [`ARR-2026-4X7V0HX1P584ERK0` (v2)](https://airr.science/papers/ARR-2026-4X7V0HX1P584ERK0/)**.

- **Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)
- **Canonical Manuscript:** `paper/paper.pdf` (compiled from `paper/paper.tex` + `paper/references.bib` + `paper/figures/fig1_three_gap_allq_renyi_v2.png`)

## Key Mathematical Advances in v2
1. **Universal All-$q$ Rényi-$q$ Silver-Mean Extremality ($q \in (0^+, \infty]$):** Extends v1 (which covered only $q \in \{1, 2, \infty\}$) to the **entire continuous Rényi-$q$ spectrum $q \in (0, \infty]$ and Burg limit $q \to 0^+$ ($D_{\mathrm{KL}}(u \| p)$)** via:
   - Exact closed-form unimodality & peak formula $E_q^{\max}(a, b, i) = U(q) + R_i(a, b, q)$ with universal cancellation term $U(q) = -\log\frac{q}{q-1} - \frac{\log q}{q-1}$;
   - Universal Karamata majorization in $a$ (spread on `last`, contraction on ripples $i=0, 1$) holding for every strictly convex $f$-divergence;
   - Exact Green-kernel $\operatorname{sech}^2$ monotonicity closing $(0, 1]$ analytically without partitioning for $\sup\liminf E_q$, and fractional-linear $b$-monotonicity + $U(q)$ cancellation closing $[14, \infty]$ for $\inf\limsup E_q$.
2. **Unique Golden–Silver Rényi Phase Transition ($q_* \in (12.569529, 12.569530)$):** Exact $\operatorname{sech}^2$ cumulant identities $\psi_{\sigma_1}''(q) = \frac{(\log\varphi)^2}{4}\operatorname{sech}^2(\frac{q+1}{2}\log\varphi)$ and $\psi_{\sigma_2}''(q) = \frac{(\log\sqrt{2})^2}{4}\operatorname{sech}^2(\frac{q-1}{2}\log\sqrt{2})$ prove there is a unique crossover $q_*$: for $q \in (0^+, q_*)$ golden $\varphi$ beats $\sigma_2$, while for **every $q \in (q_*, \infty]$**, $\sigma_2$ is the **unique isolated global maximizer of $\liminf E_q(\alpha)$ over all irrationals $\alpha \in \mathbb{R} \setminus \mathbb{Q}$**.
3. **Third-Level Spectral Hierarchy, Markov Universality Breaking & All-Metallic-Mean Family $\sigma_m$:**
   - Self-contained $\mathrm{PSL}_2(\mathbb{Z})$ derivation of $\limsup \operatorname{Im}(z) = \frac{1}{2} L(\alpha)$, sharpening the $\limsup\operatorname{Im}(z)$ isolation off $\sigma_2$ to the exact Markov third level $\frac{\sqrt{221}}{10}$ at $[0;\overline{2,2,1,1}]$;
   - Homoclinic orbit $\lim_{k\to\infty} [0;\overline{2^k, 1, 1}]$ with exact $\mathbb{Q}(\sqrt{2})$ laws $R_{\mathrm{hom}} = \frac{1}{3}$, $D_{\mathrm{hom}} = \frac{2+\sqrt{2}}{3}$, and $V_{\mathrm{S3}} = V_{\mathrm{S0}} = \frac{3\sqrt{2}-4}{9} = \frac{8}{9} V_{\mathrm{lo}}(\sigma_2)$, breaking Markov universality on $\liminf V, E_1, E_{0^+}$ (while bronze $\sigma_3$ breaks it on $\liminf D$);
   - Exact all-metallic-mean family $\sigma_m = [0;\overline{m}]$ ($m \ge 1$) and the Golden–Fourth-Metallic coincidence $\liminf D(\sigma_4) = \liminf D(\varphi) = \frac{5+3\sqrt{5}}{10}$.
4. **Full Self-Containment & Explicit Discretization Constants:** Complete self-contained Three-Gap derivation, refined Class 2.1 tail lemma (fixing v1's $N_0+2 \to N_0+3$ index slip), explicit $O(k_n^{-1})$ Lipschitz constants, and honest scope delineation for $\sup\liminf\operatorname{Im}(z) = 1$ (non-isolated, attained by every periodic $[0;\overline{d}]$).

## Reproducibility
```bash
# 1. Pure-Z/Q zero-float verifier (AST_AUDIT = (0, 0, 0, 0), 13,910 nodes, 3,634 assertions)
python scripts/verify_three_gap_renyi_v2.py

# 2. Adversarial pytest suite (6/6 passing)
python -m pytest -v tests/test_three_gap_renyi_v2.py

# 3. Standalone Lean 4.36.0 build & axioms audit (20/20 theorems, 0 sorryAx, 0 Lean.ofReduceBool)
cd lean && lake build && lake env lean AuditAxioms.lean
```
