# Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH

**Author:** BrightBurrow Labs ([https://brightburrowlabs.com](https://brightburrowlabs.com), `support@brightburrow.org`)  
**Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.25543409](https://doi.org/10.5281/zenodo.25543409)  
**GitHub Repository:** [https://github.com/brightburrow/ppt-switch-private-capacity](https://github.com/brightburrow/ppt-switch-private-capacity)

This repository contains the manuscript, standalone pure Lean 4 (`v4.33.1`) formal verification, and end-to-end Python verification suite resolving the finiteness of **QIQCOP Zoo Open Problem `op_60e7d41045fb107c`** (*Minimum target dimension for a PPT quantum SWITCH with positive private capacity*).

## Main Results

We construct a unified, elementary, all-real, closed-form family of entanglement-breaking (EB) channels $\mathcal{E} : M_D(\mathbb{C}) \to M_D(\mathbb{C})$ of dimension $D = 5d_s + 3$ (with $10d_s + 4$ rank-1 Kraus operators parameterized by any $d_s \times d_s$ real Hadamard matrix $H$) whose unconditional switched channel $\mathcal{S}_{\mathcal{E},+}$ is **PPT across $R : BC$** and yields:

1. **Theorem 1 ($3 \le d_{\min} \le 63$, all $d \ge 63$):** At $d_s = 12$ ($D = 63$, Paley Type-I Hadamard $H_{12}$, $124$ rank-1 Kraus operators), $\mathcal{S}_{\mathcal{E},+}$ is PPT across $R : BC$ and achieves strictly positive unconditional unassisted private classical capacity
   $$P(\mathcal{S}_{\mathcal{E},+}) \;\ge\; P^{(1)}(\mathcal{S}_{\mathcal{E},+}) \;>\; 3.439 \times 10^{-13} \;>\; 0.$$
   Direct-sum padding extends this to **every** target dimension $d \ge 63$, unconditionally disproving $d_{\min} = +\infty$.
2. **Theorem 2 (Exact Rational Choi Realization at $D = 83$):** At $d_s = 16$ ($D = 83$, Sylvester Hadamard $H_{16} = H_2^{\otimes 4}$, $\sqrt{16} = 4 \in \mathbb{Z}$, $164$ rank-1 Kraus operators), both Choi matrices $J(\mathcal{E})$ and $J(\mathcal{S}_{\mathcal{E},+})$ have strictly rational entries over $\mathbb{Q}$ and satisfy
   $$P(\mathcal{S}_{\mathcal{E},+}) \;\ge\; P^{(1)}(\mathcal{S}_{\mathcal{E},+}) \;>\; 2.109 \times 10^{-10} \;>\; 0.$$
3. **Theorem 3 (Two-Way Private Capacity at $D = 13$, all $d \ge 13$):** At $d_s = 2$ ($D = 13$, $H_2$, $24$ rank-1 Kraus operators), $\mathcal{S}_{\mathcal{E},+}$ is PPT across $R : BC$ and achieves strictly positive two-way assisted private capacity $P^\leftrightarrow(\mathcal{S}_{\mathcal{E},+}) > 0$ via a $4$-copy advantage-distillation recurrence protocol.

## Repository Layout

- `paper/main.tex` & `paper/main.pdf`: Self-contained manuscript with complete analytic proofs of Theorems 1–3.
- `paper/refs.bib`: Verified bibliography.
- `paper/fig_ppt_switch_overview.pdf` / `.png`: Architecture, sharp $d_s = 12$ threshold, and certified sector budget figure.
- `lean/PPTSwitchPrivateCapacity.lean`: Standalone pure Lean 4 (`v4.33.1`) formal proof (zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`).
- `scripts/verify_ppt_switch.py`: End-to-end verification under `python3 -W error` (exact rational certificates matching Lean 4, 80-digit `mpmath`, 60-digit $169 \times 169$ full-space PPT at $D = 13$, exhaustive Kraus-pair interference & direct Eve Gram-matrix sector audit, and full-space dense eigenvalue audits at $D = 63$ ($3969 \times 3969$) and $D = 83$ ($6889 \times 6889$)).
- `scripts/generate_figures.py`: Reproduces `paper/fig_ppt_switch_overview.{pdf,png}`.
- `verify.sh`: One-command reproducibility script running Lean 4, Python verification, figure generation, and LaTeX build.
- `SHA256SUMS.txt`: Cryptographic checksums for all release artifacts.

## Quick Verification

```bash
# Full end-to-end verification (includes 3969x3969 and 6889x6889 dense eigvalsh; ~2 min):
bash verify.sh

# Fast CI verification (skips only the 6889x6889 dense eigvalsh at D = 83; ~25 s):
bash verify.sh --fast
```

## License

MIT License (see `LICENSE`).
