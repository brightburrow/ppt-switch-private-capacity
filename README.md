# Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH

**Author:** BrightBurrow Labs ([https://brightburrowlabs.com](https://brightburrowlabs.com), `research@brightburrowlabs.com`)  
**Zenodo Archive (v1.2.0):** [https://doi.org/10.5281/zenodo.25546689](https://doi.org/10.5281/zenodo.25546689) (Concept DOI: [https://doi.org/10.5281/zenodo.25543408](https://doi.org/10.5281/zenodo.25543408))  
**GitHub Repository:** [https://github.com/brightburrow/ppt-switch-private-capacity](https://github.com/brightburrow/ppt-switch-private-capacity)

This repository contains the manuscript, standalone pure Lean 4 (`v4.33.1`) formal verification, and end-to-end Python verification suite resolving the finiteness of **QIQCOP Zoo Open Problem `op_60e7d41045fb107c`** (*Minimum target dimension for a PPT quantum SWITCH with positive private capacity*) and determining the exact dimensional threshold for PPT bound-entanglement activation.

## Main Results (`v1.2.0`)

1. **Theorem 1 (Unassisted Private Capacity Breaks Below 50: $`3 \le d_{\min} \le 49`$, all $`d \ge 49`$; plus All-Real $`D = 63`$):**
   - Combining our factored-midpoint relay architecture ($`D = 4d_s + d_a + d_b + 2`$, $`8d_s + 2(d_a + d_b) + 2`$ closed-form rank-1 Kraus operators) with **noisy binary input mixing** $`\rho_x = (1 - q)\sigma_x + q\sigma_{1-x}`$ at $`q = \frac{1}{5}`$ shifts the exact single-letter threshold from $`d_s = 12`$ ($`p_{\mathrm{err}} < 0.2271`$) to $`d_s = 10`$ ($`p_{\mathrm{err}} < 1/4`$) and turns the midpoint/dump drag strictly linear with exact rational concavity slope $`\frac{6}{5}`$.
   - Factoring $`d_s = 2 \times 5 = 10`$ via $`H_2 \otimes F_5`$ gives **$D = 49$** (96 closed-form rank-1 Kraus operators), where $`\mathcal{S}_{\mathcal{E},+}`$ is PPT across $`R : BC`$, non-2-extendible (non-anti-degradable), and achieves

```math
P(\mathcal{S}_{\mathcal{E},+}) \;\ge\; P^{(1)}(\mathcal{S}_{\mathcal{E},+}) \;>\; 7.40 \times 10^{-10} \;>\; 0
```

   extending to every $`d \ge 49`$ (over 2,000x higher than our `v1.1.0` rate at $`D = 57`$).
   - Taking $`(d_a, d_b) = (12, 1)`$ with the real Paley Type-I Hadamard matrix $`H_{12}`$ yields an **all-real** realization at $`D = 63`$ (124 operators) with $`P^{(1)}(\mathcal{S}_{\mathcal{E},+}) > 6.89 \times 10^{-8} > 0`$.

2. **Theorem 2 (All-Real Exact Rational Choi Realization at $`D = 74`$):**
   - Factoring $`d_s = 4 \times 4 = 16`$ via $`H_4 \otimes H_4`$ (146 all-real rank-1 Kraus operators) with $`q = \frac{1}{5}`$ yields strictly rational Choi matrices $`J(\mathcal{E}), J(\mathcal{S}_{\mathcal{E},+}) \in \mathbb{Q}`$ and boosts the certified rate 4,000x to

```math
P(\mathcal{S}_{\mathcal{E},+}) \;\ge\; P^{(1)}(\mathcal{S}_{\mathcal{E},+}) \;>\; 8.38 \times 10^{-7} \;>\; 0.
```

3. **Theorem 3 (Zero-Midpoint, Zero-Dump MUB Switch: $`3 \le d_{\min}^\leftrightarrow \le 6`$, all $`d \ge 6`$):**
   - Eliminating both midpoint and dump registers completely ($`D = 2d_s`$ on $`\mathbb{C}^{d_s} \oplus \mathbb{C}^{d_s}`$), the mutually unbiased Fourier pair $`(U_0, U_1) = (F_3^{(2)}/\sqrt{3}, F_3/\sqrt{3})`$ at $`d_s = 3`$ gives **$D = 6$** using only **12 closed-form rank-1 Kraus operators** with exact rational weights $`\alpha^2 = \frac{11}{36}, \beta^2 = \frac{25}{36}`$ ($`\beta = \frac{5}{6}`$).
   - Proved **strictly interior PPT** on all 36 dimensions ($`\min\lambda(J_\pm^{T_R}) = +2.246 \times 10^{-3} > 0`$), exact zero Eve leakage on the correlated $`|-\rangle_C`$ branch, $`w = \frac{22}{25} = 0.88`$, and $`P^\leftrightarrow(\mathcal{S}_{\mathcal{E},+}) > 0`$ via $`n = 12`$ recurrence (plus a 1-line determinant theorem proving $`d_s = 3, D = 6`$ is the exact minimum of the $`D = 2d_s`$ MUB switch family).

4. **Theorem 4 (Exact Minimum Dimension for PPT Bound Entanglement: $`d_{\min}^{\mathrm{PPT\text{-}ent}} = 3`$):**
   - Explicit **all-real, exact-$`\mathbb{Q}`$-Choi** qutrit ($`d = 3`$) EB channel (11 rank-1 Kraus operators with single-digit core integer vectors and exact diagonal-dominant completion).
   - Pure exact rational arithmetic (Cholesky + Gershgorin certificates + exact rational realignment witness $`U \in \frac{1}{1000}\mathbb{Z}^{9 \times 9}`$) proves both strictly interior PPT ($`J_+^{T_R} \succ 0, J_-^{T_R} \succ 0`$) and $`\lVert \mathcal{R}(J_- / \mathrm{Tr}(J_-)) \rVert_1 \ge 1.0120 > 1`$, establishing $`d_{\min}^{\mathrm{PPT\text{-}ent}} = 3`$ **exactly**.

### Version History
- **`v1.2.0` (2026-12-22):** Broke the $`D < 50`$ unassisted barrier ($`57 \to 49`$, $`H_2 \otimes F_5`$, 96 ops) via noisy binary input mixing ($`q = 1/5`$, linear concavity slope $`6/5`$), boosting certified rates 2,000x–200,000x across $`D \in \{49, 63, 74\}`$; introduced the zero-midpoint, zero-dump MUB switch cutting two-way $`8 \to 6`$ (12 ops, strictly interior PPT $`+2.25 \times 10^{-3}`$); proved exact $`d_{\min}^{\mathrm{PPT\text{-}ent}} = 3`$ via an all-real exact-$`\mathbb{Q}`$-Choi qutrit channel verified in pure Lean 4; clarified the technical distinction between two-way $`P^\leftrightarrow > 0`$ (non-entanglement-breaking) and one-way $`P > 0`$ (non-2-extendible).
- **`v1.1.0` (2026-12-22):** Factored-midpoint reduction $`63 \to 57`$ ($`F_3 \otimes H_4`$), exact-$`\mathbb{Q}`$ Choi $`83 \to 74`$ ($`H_4 \otimes H_4`$), merged two-way $`13 \to 8`$ (19 ops), Complex Rank-1 Master Identity, and Separable-Support Hadamard Optimality Proposition.
- **`v1.0.0` (2026-12-22):** Initial finiteness proof ($`3 \le d_{\min} \le 63`$, exact-$`\mathbb{Q}`$ Choi $`D = 83`$, two-way $`D = 13`$).

## Repository Layout

- `paper/main.tex` & `paper/main.pdf`: Self-contained manuscript with complete analytic proofs of Theorems 1–4 and structural propositions.
- `paper/refs.bib`: Verified bibliography.
- `paper/fig_ppt_switch_overview.pdf` / `.png`: Factored architecture, noisy-mixing threshold shift ($`d_s^*: 11.58 \to 9`$), and boosted certified rate figure.
- `lean/PPTSwitchPrivateCapacity.lean`: Standalone pure Lean 4 (`v4.33.1`) formal proof (zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`) checking all 28 core theorems across Theorems 1–4 (including $`F_3`$ over $`\mathbb{Z}[\omega_3]`$, $`F_5`$ over $`\mathbb{Z}[\zeta_5]`$, $`H_2, H_4, H_{12}`$, unique-interference theorems, $`4 \times 4`$ SOS, Gershgorin positivity, and the exact cleared-denominator $`d = 3`$ PPT & CCNR proof).
- `scripts/verify_ppt_switch.py`: End-to-end verification under `python3 -W error` (exact rational certificates matching Lean 4, 80-digit `mpmath`, 60-digit $`36^2`$ full-space PPT at $`D = 6`$, Complex Rank-1 Master Identity, direct Kraus-level Eve Gram-matrix audits, and full-space dense `eigvalsh` at $`d = 3`$ ($`9^2`$), $`D = 6`$ ($`36^2`$), $`D = 49`$ ($`2401^2`$), $`D = 63`$ ($`3969^2`$), and $`D = 74`$ ($`5476^2`$)).
- `scripts/generate_figures.py`: Reproduces `paper/fig_ppt_switch_overview.{pdf,png}`.
- `verify.sh`: One-command reproducibility script running Lean 4, Python verification, figure generation, and LaTeX build.
- `SHA256SUMS.txt`: Cryptographic checksums for all release artifacts.

## Quick Verification

```bash
# Full end-to-end verification (includes 9^2, 36^2, 2401^2, 3969^2, and 5476^2 dense eigvalsh; ~3.5 min):
bash verify.sh

# Fast CI verification (skips only the 5476x5476 dense eigvalsh at D = 74; ~1 min):
bash verify.sh --fast
```

## License

MIT License (see `LICENSE`).
