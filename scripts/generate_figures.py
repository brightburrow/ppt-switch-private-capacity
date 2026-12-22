#!/usr/bin/env python3
"""
Generate publication-grade overview figure (v1.1.0) for:
  "Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH"
"""

import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches


def h2(p):
    p = np.asarray(p, dtype=np.float64)
    out = np.zeros_like(p)
    m = (p > 0.0) & (p < 1.0)
    pm = p[m]
    out[m] = -(pm * np.log2(pm) + (1.0 - pm) * np.log2(1.0 - pm))
    return out


def make_figure(out_dir):
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig = plt.figure(figsize=(12.6, 4.30), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.18, 1.18, 0.98], wspace=0.29)

    # ------------------------------------------------------------------
    # Panel (a): Factored-Midpoint Architecture D = 4*d_s + d_a + d_b + 2
    # ------------------------------------------------------------------
    ax = fig.add_subplot(gs[0, 0])
    ax.set_xlim(0, 10.3)
    ax.set_ylim(-0.4, 10.1)
    ax.axis("off")
    ax.set_title(r"(a) Factored $D = 4d_s + d_a + d_b + 2$ Relay", fontweight="bold", fontsize=10.4, pad=8)

    boxes = [
        (0.15, 7.15, 2.25, 1.55, r"$\mathcal{H}_{\mathrm{in},0}$" + "\n" + r"($d_s = d_a d_b$)", "#dceaf7", "#1f5a96"),
        (0.15, 1.95, 2.25, 1.55, r"$\mathcal{H}_{\mathrm{in},1}$" + "\n" + r"($d_s = d_a d_b$)", "#dceaf7", "#1f5a96"),
        (3.85, 7.15, 2.20, 1.55, r"$\mathcal{H}_{m_1}$" + "\n" + r"($d_a$)", "#fde9d9", "#c05600"),
        (3.85, 1.95, 2.20, 1.55, r"$\mathcal{H}_{m_2}$" + "\n" + r"($d_b$)", "#fde9d9", "#c05600"),
        (7.45, 7.15, 2.45, 1.55, r"$\mathcal{H}_{\mathrm{out},0}$" + "\n" + r"($d_s$)", "#e2f0d9", "#2e6b29"),
        (7.45, 1.95, 2.45, 1.55, r"$\mathcal{H}_{\mathrm{out},1}$" + "\n" + r"($d_s$)", "#e2f0d9", "#2e6b29"),
        (7.60, 4.60, 2.15, 1.30, r"$\mathcal{H}_{\mathrm{dump}}$" + "\n" + r"$|z_0\rangle, |z_1\rangle$ ($2$)", "#efefef", "#555555"),
    ]
    for x, y, w, h, lbl, fc, ec in boxes:
        rect = patches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.16,rounding_size=0.24",
            facecolor=fc, edgecolor=ec, linewidth=1.35
        )
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h / 2, lbl, ha="center", va="center", fontsize=8.2)

    # Unique bidirectional interference cycle: m1 <-> m2 via P_{a,b}, Q_{a',b'}
    ax.annotate(
        "", xy=(4.58, 3.72), xytext=(4.58, 6.95),
        arrowprops=dict(arrowstyle="-|>", color="#b30000", lw=2.1, connectionstyle="arc3,rad=0.25")
    )
    ax.annotate(
        "", xy=(5.32, 6.95), xytext=(5.32, 3.72),
        arrowprops=dict(arrowstyle="-|>", color="#b30000", lw=2.1, connectionstyle="arc3,rad=0.25")
    )
    ax.text(3.55, 5.28, r"$P_{a,b}$" + "\n" + r"($H^{(b)\dagger}$)", color="#b30000", fontweight="bold", fontsize=8.0, ha="center")
    ax.text(6.48, 5.28, r"$Q_{a',b'}$" + "\n" + r"($H^{(a)}$)", color="#b30000", fontweight="bold", fontsize=8.0, ha="center")

    # One-way arrows from in -> mid and mid -> out
    ax.annotate("", xy=(3.66, 7.92), xytext=(2.58, 7.92),
                arrowprops=dict(arrowstyle="-|>", color="#1f5a96", lw=1.3))
    ax.text(3.12, 8.36, r"$Q$", color="#1f5a96", fontsize=8.4, ha="center")
    ax.annotate("", xy=(3.66, 2.72), xytext=(2.58, 2.72),
                arrowprops=dict(arrowstyle="-|>", color="#1f5a96", lw=1.3))
    ax.text(3.12, 2.18, r"$P$", color="#1f5a96", fontsize=8.4, ha="center")

    ax.annotate("", xy=(7.26, 7.92), xytext=(6.24, 7.92),
                arrowprops=dict(arrowstyle="-|>", color="#2e6b29", lw=1.3))
    ax.text(6.75, 8.36, r"$P$", color="#2e6b29", fontsize=8.4, ha="center")
    ax.annotate("", xy=(7.26, 2.72), xytext=(6.24, 2.72),
                arrowprops=dict(arrowstyle="-|>", color="#2e6b29", lw=1.3))
    ax.text(6.75, 2.18, r"$Q$", color="#2e6b29", fontsize=8.4, ha="center")

    # Output dump arrows (acyclic into H_dump)
    ax.annotate("", xy=(8.68, 6.08), xytext=(8.68, 6.96),
                arrowprops=dict(arrowstyle="-|>", color="#666666", lw=1.1, ls="--"))
    ax.annotate("", xy=(8.68, 4.42), xytext=(8.68, 3.68),
                arrowprops=dict(arrowstyle="-|>", color="#666666", lw=1.1, ls="--"))
    ax.text(9.45, 6.50, r"$O_0$", color="#555555", fontsize=7.8, ha="center")
    ax.text(9.45, 4.00, r"$O_1$", color="#555555", fontsize=7.8, ha="center")

    # Self-loop annotations
    ax.text(1.28, 9.22, r"loops $S^{(0)}$ ($\alpha$)", fontsize=7.8, color="#1f5a96", ha="center")
    ax.text(1.28, 1.15, r"loops $S^{(1)}$ ($\alpha$)", fontsize=7.8, color="#1f5a96", ha="center")
    ax.text(4.95, 9.22, r"$L_1$ ($\gamma$)", fontsize=7.8, color="#c05600", ha="center")
    ax.text(4.95, 1.15, r"$L_2$ ($\gamma$)", fontsize=7.8, color="#c05600", ha="center")
    ax.text(8.68, 9.22, r"TP $\mathrm{Rem}_{0,1} \to |z_{0,1}\rangle$", fontsize=7.4, color="#555555", ha="center")
    ax.text(5.15, 0.30, r"Red cycle $\{P,Q\}$: unique off-diagonal interference ($H^{(a)}\!\otimes\!H^{(b)}$)",
            fontsize=7.6, color="#b30000", ha="center", style="italic")
    ax.text(5.15, -0.22, r"Two-way merge $\mathcal{H}_{\mathrm{out}}\equiv\mathcal{H}_{\mathrm{in}}$ at $d_s=2 \Rightarrow D=8$ ($19$ ops)",
            fontsize=7.5, color="#1f5a96", ha="center", fontweight="bold")

    # ------------------------------------------------------------------
    # Panel (b): Sharp One-Way Threshold & Factored-Midpoint Dimensions
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ds_cont = np.linspace(2.0, 20.0, 400)
    w_cont = 1.0 / np.sqrt(ds_cont)
    g_cont = 1.0 - (1.0 + w_cont) * h2(w_cont / (1.0 + w_cont))

    ax2.axhline(0.0, color="#333333", lw=1.0, ls="--", zorder=1)
    ax2.axvspan(11.5838, 20.8, color="#e6f5ea", alpha=0.65, zorder=0, label=r"Unassisted $P^{(1)} > 0$")
    ax2.plot(ds_cont, g_cont, color="#1f5a96", lw=2.0, zorder=3,
             label=r"$g(d_s) = 1 - (1+d_s^{-1/2})h_2(\frac{1}{1+\sqrt{d_s}})$")

    # Highlight complex/real Hadamard orders d_s = 2, 4, 6, 8, 9, 12, 16, 20
    had_ds = np.array([2, 4, 6, 8, 9, 12, 16, 20], dtype=float)
    had_g = 1.0 - (1.0 + 1.0 / np.sqrt(had_ds)) * h2(1.0 / (1.0 + np.sqrt(had_ds)))
    neg_mask = had_g <= 0
    pos_mask = had_g > 0
    ax2.scatter(had_ds[neg_mask], had_g[neg_mask], s=38, color="#888888", edgecolors="black", zorder=4,
                label=r"$d_s \leq 11$ ($P^\leftrightarrow > 0$ only)")
    ax2.scatter(had_ds[pos_mask], had_g[pos_mask], s=58, color="#d62728", edgecolors="black", zorder=5,
                label=r"Certified $P^{(1)} > 0$ ($d_s \geq 12$)")

    ax2.annotate(r"$d_s=2 \Rightarrow \mathbf{D=8}$" + "\n" + r"merged $P^\leftrightarrow > 0$ (19 ops)",
                 xy=(2, had_g[0]), xytext=(4.8, -0.45),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=1.1),
                 fontsize=7.8, color="#222222", fontweight="bold")
    ax2.annotate(r"$d_s=12 \Rightarrow \mathbf{D=57}$ ($F_3\!\otimes\!H_4$)" + "\n" + r"real $D=63$ ($H_{12}$), $g=+0.0110$",
                 xy=(12, had_g[5]), xytext=(3.6, 0.10),
                 arrowprops=dict(arrowstyle="->", color="#b30000", lw=1.2),
                 fontsize=7.8, color="#b30000", fontweight="bold")
    ax2.annotate(r"$d_s=16 \Rightarrow \mathbf{D=74}$" + "\n" + r"$H_4\!\otimes\!H_4$ (Exact $\mathbb{Q}$ Choi)",
                 xy=(16, had_g[6]), xytext=(11.3, -0.26),
                 arrowprops=dict(arrowstyle="->", color="#1f5a96", lw=1.1),
                 fontsize=7.9, color="#1f5a96", fontweight="bold")

    ax2.set_xlim(1.2, 20.8)
    ax2.set_ylim(-0.74, 0.28)
    ax2.set_xlabel(r"Twist block size $d_s = d_a d_b$ (factored $D = 4d_s + d_a + d_b + 2$)")
    ax2.set_ylabel(r"Normalized output rate $P^{(1)}_{\mathrm{out}} / \mathrm{sig}$")
    ax2.set_title(r"(b) Sharp Unassisted Threshold ($d_s^* \approx 11.58$)", fontweight="bold", fontsize=10.4, pad=8)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.4)
    ax2.grid(alpha=0.22, linestyle=":")

    # ------------------------------------------------------------------
    # Panel (c): Certified Sector Budget (Factoring-Invariant!)
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    labels = [
        r"$D=57$ ($F_3\!\otimes\!H_4$)" + "\n" + r"& $D=63$ ($H_{12}$)",
        r"$D=74$ ($H_4\!\otimes\!H_4$)" + "\n" + r"(Exact $\mathbb{Q}$ Choi)",
    ]
    x = np.arange(len(labels))
    width = 0.20

    # Exact certified ratios relative to total signal sig = (lam*mu*s)^2
    out_vals = [0.010918, 0.096427]
    mid_drag = [0.000516, 0.006660]
    z_drag   = [0.001595, 0.005385]
    net_vals = [0.008806, 0.084381]

    ax3.bar(x - 1.5 * width, out_vals, width, label=r"$+\Delta_{\mathrm{out}}/\mathrm{sig}$", color="#2e7d32", edgecolor="black", lw=0.7)
    ax3.bar(x - 0.5 * width, mid_drag, width, label=r"$|\Delta_{\mathrm{mid}}|/\mathrm{sig}$", color="#e67e22", edgecolor="black", lw=0.7)
    ax3.bar(x + 0.5 * width, z_drag, width, label=r"$|\Delta_{\mathrm{dump}}|/\mathrm{sig}$", color="#8e44ad", edgecolor="black", lw=0.7)
    ax3.bar(x + 1.5 * width, net_vals, width, label=r"Net $P^{(1)}/\mathrm{sig}$", color="#1f5a96", edgecolor="black", lw=0.7)

    ax3.set_yscale("log")
    ax3.set_ylim(2e-4, 0.34)
    ax3.set_xticks(x)
    ax3.set_xticklabels(labels, fontsize=8.3)
    ax3.set_ylabel(r"Magnitude relative to $\mathrm{sig} = (\lambda\mu s)^2$")
    ax3.set_title(r"(c) Certified Sector Budget", fontweight="bold", fontsize=10.4, pad=8)
    ax3.legend(loc="upper left", frameon=True, framealpha=0.94, ncol=1, fontsize=7.8)
    ax3.grid(axis="y", alpha=0.25, linestyle=":")

    for idx, val in enumerate(net_vals):
        ax3.text(idx + 1.5 * width, val * 1.18, f"{val:.4f}", ha="center", va="bottom",
                 fontsize=7.8, fontweight="bold", color="#1f5a96")

    fig.subplots_adjust(left=0.025, right=0.98, top=0.89, bottom=0.145)
    pdf_path = os.path.join(out_dir, "fig_ppt_switch_overview.pdf")
    png_path = os.path.join(out_dir, "fig_ppt_switch_overview.png")
    fig.savefig(pdf_path)
    fig.savefig(png_path, dpi=300)
    plt.close(fig)
    print(f"Saved {pdf_path} and {png_path}")


if __name__ == "__main__":
    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "paper")
    os.makedirs(out_dir, exist_ok=True)
    make_figure(out_dir)
