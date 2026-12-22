# Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH

**Author:** BrightBurrow Labs ([https://brightburrowlabs.com](https://brightburrowlabs.com), `support@brightburrow.org`)  
**Zenodo Archive (v1.1.0):** [https://doi.org/10.5281/zenodo.25544952](https://doi.org/10.5281/zenodo.25544952) (Concept DOI: [https://doi.org/10.5281/zenodo.25543408](https://doi.org/10.5281/zenodo.25543408))  
**GitHub Repository:** [https://github.com/brightburrow/ppt-switch-private-capacity](https://github.com/brightburrow/ppt-switch-private-capacity)

This repository contains the manuscript, standalone pure Lean 4 (`v4.33.1`) formal verification, and end-to-end Python verification suite resolving the finiteness of **QIQCOP Zoo Open Problem `op_60e7d41045fb107c`** (*Minimum target dimension for a PPT quantum SWITCH with positive private capacity*).

## Main Results (`v1.1.0`)

We construct a unified, closed-form **factored-midpoint** family of entanglement-breaking (EB) channels $\mathcal{E} : M_D(\mathbb{C}) \to M_D(\mathbb{C})$ of dimension $D = 4 d_s + d_a + d_b + 2$ (with $8 d_s + 2(d_a + d_b) + 2$ rank-1 Kraus operators parameterized by any pair of complex Hadamard matrices $H^{(a)} \in \mathbb{C}^{d_a \times d_a}$, $H^{(b)} \in \mathbb{C}^{d_b \times d_b}$ with $d_s = d_a d_b$), together with a merged-endpoint two-way construction of dimension $D = 3 d_s + 2$. In every case the unconditional switched channel $\mathcal{S}_{\mathcal{E},+}$ is **PPT across $R : BC$** and yields:

1. **Theorem 1 ($3 \le d_{\min} \le 57$, all $d \ge 57$):** Factoring $d_s = 3 \times 4 = 12$ with $F_3 \otimes H_4$ gives **$D = 57$** ($112$ closed-form rank-1 Kraus operators), where $\mathcal{S}_{\mathcal{E},+}$ is PPT across $R : BC$ and achieves strictly positive unconditional unassisted private classical capacity
   $$P(\mathcal{S}_{\mathcal{E},+}) \;\ge\; P^{(1)}(\mathcal{S}_{\mathcal{E},+}) \;>\; 3.439 \times 10^{-13} \;>\; 0.$$
   Direct-sum padding extends this to **every** target dimension $d \ge 57$, unconditionally disproving $d_{\min} = +\infty$. Taking $(d_a, d_b) = (12, 1)$ with the Paley Type-I Hadamard matrix $H_{12}$ yields an **all-real** realization at $D = 63$ ($124$ rank-1 Kraus operators) with the identical exact capacity bound.
2. **Theorem 2 (All-Real Exact Rational Choi Realization at $D = 74$):** Factoring $d_s = 4 \times 4 = 16$ with $H_4 \otimes H_4$ gives **$D = 74$** ($146$ closed-form all-real rank-1 Kraus operators), where both Choi matrices $J(\mathcal{E})$ and $J(\mathcal{S}_{\mathcal{E},+})$ have strictly rational entries over $\mathbb{Q}$ and satisfy
   $$P(\mathcal{S}_{\mathcal{E},+}) \;\ge\; P^{(1)}(\mathcal{S}_{\mathcal{E},+}) \;>\; 2.109 \times 10^{-10} \;>\; 0.$$
3. **Theorem 3 (Single-Digit Two-Way Private Capacity at $D = 8$, all $d \ge 8$):** Merging $\mathcal{H}_{\mathrm{out}} \equiv \mathcal{H}_{\mathrm{in}}$ at $d_s = 2$ with the constant-diagonal Hadamard twist $\tilde{H}_2 = \begin{psmallmatrix} 1 & -1 \\ 1 & 1 \end{psmallmatrix}$ gives **$D = 8$** with just **$19$ closed-form all-real rank-1 Kraus operators** whose unconditional switch $\mathcal{S}_{\mathcal{E},+}$ is PPT across $R : BC$ and achieves strictly positive two-way assisted private capacity $P^\leftrightarrow(\mathcal{S}_{\mathcal{E},+}) > 0$ via $|-\rangle_C$-branch filtering and a $4$-copy advantage-distillation recurrence protocol, proving $3 \le d_{\min}^\leftrightarrow \le 8$.
4. **Separable-Support Hadamard Optimality Proposition:** Proves analytically why separable $A^{T_R}$ forces SWAP-based Horodecki twists ($X = F/d_s^2$) to pay separable trace $\ge 1$ (zero capacity) while flat-spectrum complex Hadamard twists achieve the exact Frobenius lower bound $w = 1/\sqrt{d_s}$, and establishes Schur-complement optimality of diagonal input self-loops.

### Version History
- **`v1.1.0` (2026-12-22):** Sharpened unassisted upper bound $63 \to 57$ via factored-midpoint $F_3 \otimes H_4$ ($D = 4d_s + d_a + d_b + 2$); sharpened exact-rational Choi realization $83 \to 74$ via $H_4 \otimes H_4$; reduced two-way bound into single digits $13 \to 8$ ($19$ ops) via merged $\mathcal{H}_{\mathrm{out}} \equiv \mathcal{H}_{\mathrm{in}}$, constant-diagonal $\tilde{H}_2$, and factor-of-2 self-loop doubling; added Complex Rank-1 Master Identity, Separable-Support Hadamard Optimality Proposition, and small-$d$ ($d = 3\text{--}7$) search findings.
- **`v1.0.0` (2026-12-22):** Initial proof of finiteness ($3 \le d_{\min} \le 63$, exact $\mathbb{Q}$ Choi at $D = 83$, two-way $P^\leftrightarrow > 0$ at $D = 13$).

## Repository Layout

- `paper/main.tex` & `paper/main.pdf`: Self-contained manuscript with complete analytic proofs of Theorems 1–3 and structural propositions.
- `paper/refs.bib`: Verified bibliography.
- `paper/fig_ppt_switch_overview.pdf` / `.png`: Factored architecture, sharp $d_s = 12$ threshold, and certified sector budget figure.
- `lean/PPTSwitchPrivateCapacity.lean`: Standalone pure Lean 4 (`v4.33.1`) formal proof (zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`) verifying $F_3$ over $\mathbb{Z}[\omega_3]$, $H_4$, $H_{12}$, $\tilde{H}_2$, unique-interference theorems for both $D = 4d_s+d_a+d_b+2$ and merged $D = 8$, the $4 \times 4$ PPT sum-of-squares, $2 \times 2$ Schur-complement and $D = 8$ block-inverse identities, and exact rational capacity certificates for $D \in \{8, 57, 63, 74\}$.
- `scripts/verify_ppt_switch.py`: End-to-end verification under `python3 -W error` (exact rational certificates matching Lean 4, 80-digit `mpmath`, 60-digit $64 \times 64$ full-space PPT at $D = 8$, Complex Rank-1 Master Identity check, exhaustive Kraus-pair interference & direct Eve Gram-matrix sector audits, and full-space dense eigenvalue audits at $D = 8$ ($64^2$), $D = 57$ ($3249^2$), $D = 63$ ($3969^2$), and $D = 74$ ($5476^2$)).
- `scripts/generate_figures.py`: Reproduces `paper/fig_ppt_switch_overview.{pdf,png}`.
- `verify.sh`: One-command reproducibility script running Lean 4, Python verification, figure generation, and LaTeX build.
- `SHA256SUMS.txt`: Cryptographic checksums for all release artifacts.

## Quick Verification

```bash
# Full end-to-end verification (includes 64^2, 3249^2, 3969^2, and 5476^2 dense eigvalsh; ~2 min):
bash verify.sh

# Fast CI verification (skips only the 5476x5476 dense eigvalsh at D = 74; ~35 s):
bash verify.sh --fast
```

## License

MIT License (see `LICENSE`).
