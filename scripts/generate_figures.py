#!/usr/bin/env python3
"""
Generate publication-grade figures for:
  "Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH"
"""

import os
import math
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
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig = plt.figure(figsize=(12.2, 4.15), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.15, 1.15, 1.0], wspace=0.30)

    # ------------------------------------------------------------------
    # Panel (a): Subspace Flow & Unique-Interference Architecture
    # ------------------------------------------------------------------
    ax = fig.add_subplot(gs[0, 0])
    ax.set_xlim(0, 10.2)
    ax.set_ylim(-0.3, 10.0)
    ax.axis("off")
    ax.set_title(r"(a) $D = 5d_s + 3$ Relay & Unique Cycle", fontweight="bold", fontsize=10.5, pad=8)

    boxes = [
        (0.2, 7.1, 2.2, 1.55, r"$\mathcal{H}_{\mathrm{in},0}$" + "\n" + r"($d_s$)", "#dceaf7", "#1f5a96"),
        (0.2, 1.9, 2.2, 1.55, r"$\mathcal{H}_{\mathrm{in},1}$" + "\n" + r"($d_s$)", "#dceaf7", "#1f5a96"),
        (3.8, 7.1, 2.2, 1.55, r"$\mathcal{H}_{m_1}$" + "\n" + r"($d_s$)", "#fde9d9", "#c05600"),
        (3.8, 1.9, 2.2, 1.55, r"$\mathcal{H}_{m_2}$" + "\n" + r"($1$)", "#fde9d9", "#c05600"),
        (7.4, 7.1, 2.4, 1.55, r"$\mathcal{H}_{\mathrm{out},0}$" + "\n" + r"($d_s$)", "#e2f0d9", "#2e6b29"),
        (7.4, 1.9, 2.4, 1.55, r"$\mathcal{H}_{\mathrm{out},1}$" + "\n" + r"($d_s$)", "#e2f0d9", "#2e6b29"),
        (7.55, 4.55, 2.1, 1.30, r"$\mathcal{H}_{\mathrm{dump}}$" + "\n" + r"$|z_0\rangle, |z_1\rangle$ ($2$)", "#efefef", "#555555"),
    ]
    for x, y, w, h, lbl, fc, ec in boxes:
        rect = patches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.16,rounding_size=0.24",
            facecolor=fc, edgecolor=ec, linewidth=1.35
        )
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h / 2, lbl, ha="center", va="center", fontsize=8.4)

    # Unique bidirectional interference cycle: m1 <-> m2 via P_j, Q_i (completely unobstructed!)
    ax.annotate(
        "", xy=(4.55, 3.66), xytext=(4.55, 6.90),
        arrowprops=dict(arrowstyle="-|>", color="#b30000", lw=2.1, connectionstyle="arc3,rad=0.25")
    )
    ax.annotate(
        "", xy=(5.25, 6.90), xytext=(5.25, 3.66),
        arrowprops=dict(arrowstyle="-|>", color="#b30000", lw=2.1, connectionstyle="arc3,rad=0.25")
    )
    ax.text(3.65, 5.25, r"$P_j$", color="#b30000", fontweight="bold", fontsize=9.5, ha="center")
    ax.text(6.48, 5.25, r"$Q_i$" + "\n" + r"($H/\sqrt{d_s}$)", color="#b30000", fontweight="bold", fontsize=8.3, ha="center")

    # One-way arrows from in -> mid and mid -> out
    ax.annotate("", xy=(3.62, 7.88), xytext=(2.58, 7.88),
                arrowprops=dict(arrowstyle="-|>", color="#1f5a96", lw=1.3))
    ax.text(3.10, 8.32, r"$Q_i$", color="#1f5a96", fontsize=8.3, ha="center")
    ax.annotate("", xy=(3.62, 2.68), xytext=(2.58, 2.68),
                arrowprops=dict(arrowstyle="-|>", color="#1f5a96", lw=1.3))
    ax.text(3.10, 2.15, r"$P_j$", color="#1f5a96", fontsize=8.3, ha="center")

    ax.annotate("", xy=(7.22, 7.88), xytext=(6.18, 7.88),
                arrowprops=dict(arrowstyle="-|>", color="#2e6b29", lw=1.3))
    ax.text(6.70, 8.32, r"$P_j$", color="#2e6b29", fontsize=8.3, ha="center")
    ax.annotate("", xy=(7.22, 2.68), xytext=(6.18, 2.68),
                arrowprops=dict(arrowstyle="-|>", color="#2e6b29", lw=1.3))
    ax.text(6.70, 2.15, r"$Q_i$", color="#2e6b29", fontsize=8.3, ha="center")

    # Output dump arrows (acyclic into H_dump)
    ax.annotate("", xy=(8.6, 6.03), xytext=(8.6, 6.92),
                arrowprops=dict(arrowstyle="-|>", color="#666666", lw=1.1, ls="--"))
    ax.annotate("", xy=(8.6, 4.37), xytext=(8.6, 3.63),
                arrowprops=dict(arrowstyle="-|>", color="#666666", lw=1.1, ls="--"))
    ax.text(9.35, 6.45, r"$O_{0,j}$", color="#555555", fontsize=7.6, ha="center")
    ax.text(9.35, 3.95, r"$O_{1,i}$", color="#555555", fontsize=7.6, ha="center")

    # Self-loop annotations
    ax.text(1.30, 9.15, r"self-loops $S^{(0)}_i$ ($\alpha$)", fontsize=7.8, color="#1f5a96", ha="center")
    ax.text(1.30, 1.12, r"self-loops $S^{(1)}_j$ ($\alpha$)", fontsize=7.8, color="#1f5a96", ha="center")
    ax.text(4.90, 9.15, r"$L_{1,j}$ ($\gamma$)", fontsize=7.8, color="#c05600", ha="center")
    ax.text(4.90, 1.12, r"$L_2$ ($\gamma$)", fontsize=7.8, color="#c05600", ha="center")
    ax.text(8.60, 9.15, r"TP $\mathrm{Rem}_0, \mathrm{Rem}_1 \to |z_{0,1}\rangle$", fontsize=7.4, color="#555555", ha="center")
    ax.text(5.1, 0.15, r"Red cycle $\{P_j, Q_i\}$ is the UNIQUE off-diagonal interference",
            fontsize=8.0, color="#b30000", ha="center", style="italic")

    # ------------------------------------------------------------------
    # Panel (b): Sharp One-Way Threshold at d_s = 12 (D = 63)
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ds_cont = np.linspace(2.0, 20.0, 400)
    w_cont = 1.0 / np.sqrt(ds_cont)
    g_cont = 1.0 - (1.0 + w_cont) * h2(w_cont / (1.0 + w_cont))

    ax2.axhline(0.0, color="#333333", lw=1.0, ls="--", zorder=1)
    ax2.axvspan(11.5838, 20.8, color="#e6f5ea", alpha=0.65, zorder=0, label=r"Unassisted $P^{(1)} > 0$")
    ax2.plot(ds_cont, g_cont, color="#1f5a96", lw=2.0, zorder=3,
             label=r"$g(d_s) = 1 - (1+d_s^{-1/2})h_2(\frac{1}{1+\sqrt{d_s}})$")

    # Highlight Hadamard orders d_s = 2, 4, 8, 12, 16, 20
    had_ds = np.array([2, 4, 8, 12, 16, 20], dtype=float)
    had_g = 1.0 - (1.0 + 1.0 / np.sqrt(had_ds)) * h2(1.0 / (1.0 + np.sqrt(had_ds)))
    neg_mask = had_g <= 0
    pos_mask = had_g > 0
    ax2.scatter(had_ds[neg_mask], had_g[neg_mask], s=42, color="#888888", edgecolors="black", zorder=4,
                label=r"Hadamard $d_s$ ($P^\leftrightarrow > 0$ only)")
    ax2.scatter(had_ds[pos_mask], had_g[pos_mask], s=58, color="#d62728", edgecolors="black", zorder=5,
                label=r"Certified $P^{(1)} > 0$ ($H_{12}, H_{16}, \dots$)")

    ax2.annotate(r"$d_s=2$ ($D=13$)" + "\n" + r"$P^\leftrightarrow > 0$",
                 xy=(2, had_g[0]), xytext=(1.8, -0.14),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=1.0),
                 fontsize=8.0, color="#333333")
    ax2.annotate(r"$d_s=12$ ($D=63$)" + "\n" + r"$g = +0.01104$",
                 xy=(12, had_g[3]), xytext=(6.6, 0.12),
                 arrowprops=dict(arrowstyle="->", color="#b30000", lw=1.2),
                 fontsize=8.2, color="#b30000", fontweight="bold")
    ax2.annotate(r"$d_s=16$ ($D=83$)" + "\n" + r"Exact $\mathbb{Q}$ Choi",
                 xy=(16, had_g[4]), xytext=(13.2, -0.22),
                 arrowprops=dict(arrowstyle="->", color="#1f5a96", lw=1.1),
                 fontsize=8.0, color="#1f5a96", fontweight="bold")

    ax2.set_xlim(1.2, 20.8)
    ax2.set_ylim(-0.74, 0.26)
    ax2.set_xlabel(r"Hadamard block size $d_s$ (dimension $D = 5d_s + 3$)")
    ax2.set_ylabel(r"Normalized output rate $P^{(1)}_{\mathrm{out}} / \mathrm{sig}$")
    ax2.set_title(r"(b) Sharp Unassisted Threshold ($d_s^* \approx 11.58$)", fontweight="bold", fontsize=10.5, pad=8)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.6)
    ax2.grid(alpha=0.22, linestyle=":")

    # ------------------------------------------------------------------
    # Panel (c): Sector Budget for Certified D = 63 and D = 83 Instances
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    labels = [r"$D=63$" + "\n" + r"($H_{12}$)", r"$D=83$" + "\n" + r"($H_{16}, \mathbb{Q}$)"]
    x = np.arange(len(labels))
    width = 0.20

    # Exact certified ratios relative to total signal 2*sig_1
    out_vals = [0.010918, 0.096427]
    mid_drag = [0.000516, 0.006660]
    z_drag   = [0.001595, 0.005385]
    net_vals = [0.008806, 0.084381]

    ax3.bar(x - 1.5 * width, out_vals, width, label=r"$+\Delta_{\mathrm{out}}/\mathrm{sig}$", color="#2e7d32", edgecolor="black", lw=0.7)
    ax3.bar(x - 0.5 * width, mid_drag, width, label=r"$|\Delta_{\mathrm{mid}}|/\mathrm{sig}$", color="#e67e22", edgecolor="black", lw=0.7)
    ax3.bar(x + 0.5 * width, z_drag, width, label=r"$|\Delta_{\mathrm{dump}}|/\mathrm{sig}$", color="#8e44ad", edgecolor="black", lw=0.7)
    ax3.bar(x + 1.5 * width, net_vals, width, label=r"Net $P^{(1)}/\mathrm{sig}$", color="#1f5a96", edgecolor="black", lw=0.7)

    ax3.set_yscale("log")
    ax3.set_ylim(2e-4, 0.30)
    ax3.set_xticks(x)
    ax3.set_xticklabels(labels)
    ax3.set_ylabel(r"Magnitude relative to $\mathrm{sig} = (\lambda\mu s)^2$")
    ax3.set_title(r"(c) Certified Sector Budget", fontweight="bold", fontsize=10.5, pad=8)
    ax3.legend(loc="upper left", frameon=True, framealpha=0.94, ncol=1, fontsize=8.0)
    ax3.grid(axis="y", alpha=0.25, linestyle=":")

    for idx, val in enumerate(net_vals):
        ax3.text(idx + 1.5 * width, val * 1.18, f"{val:.4f}", ha="center", va="bottom",
                 fontsize=7.8, fontweight="bold", color="#1f5a96")

    fig.subplots_adjust(left=0.03, right=0.975, top=0.89, bottom=0.14)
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
