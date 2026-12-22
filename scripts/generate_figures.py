#!/usr/bin/env python3
"""
Generate publication-grade overview figure (v1.2.0) for:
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
        "legend.fontsize": 8.0,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig = plt.figure(figsize=(12.8, 4.35), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.16, 1.22, 1.02], wspace=0.30)

    # ------------------------------------------------------------------
    # Panel (a): Factored Relay D = 4*d_s + d_a + d_b + 2 & Zero-Dump D = 6
    # ------------------------------------------------------------------
    ax = fig.add_subplot(gs[0, 0])
    ax.set_xlim(0, 10.3)
    ax.set_ylim(-0.6, 10.1)
    ax.axis("off")
    ax.set_title(r"(a) Factored $D = 4d_s + d_a + d_b + 2$ Relay", fontweight="bold", fontsize=10.3, pad=8)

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
        ax.text(x + w / 2, y + h / 2, lbl, ha="center", va="center", fontsize=8.1)

    ax.annotate("", xy=(4.58, 3.72), xytext=(4.58, 6.95),
                arrowprops=dict(arrowstyle="-|>", color="#b30000", lw=2.1, connectionstyle="arc3,rad=0.25"))
    ax.annotate("", xy=(5.32, 6.95), xytext=(5.32, 3.72),
                arrowprops=dict(arrowstyle="-|>", color="#b30000", lw=2.1, connectionstyle="arc3,rad=0.25"))
    ax.text(3.55, 5.28, r"$P_{a,b}$" + "\n" + r"($H^{(b)\dagger}$)", color="#b30000", fontweight="bold", fontsize=7.9, ha="center")
    ax.text(6.48, 5.28, r"$Q_{a',b'}$" + "\n" + r"($H^{(a)}$)", color="#b30000", fontweight="bold", fontsize=7.9, ha="center")

    ax.annotate("", xy=(3.66, 7.92), xytext=(2.58, 7.92), arrowprops=dict(arrowstyle="-|>", color="#1f5a96", lw=1.3))
    ax.text(3.12, 8.36, r"$Q$", color="#1f5a96", fontsize=8.3, ha="center")
    ax.annotate("", xy=(3.66, 2.72), xytext=(2.58, 2.72), arrowprops=dict(arrowstyle="-|>", color="#1f5a96", lw=1.3))
    ax.text(3.12, 2.18, r"$P$", color="#1f5a96", fontsize=8.3, ha="center")

    ax.annotate("", xy=(7.26, 7.92), xytext=(6.24, 7.92), arrowprops=dict(arrowstyle="-|>", color="#2e6b29", lw=1.3))
    ax.text(6.75, 8.36, r"$P$", color="#2e6b29", fontsize=8.3, ha="center")
    ax.annotate("", xy=(7.26, 2.72), xytext=(6.24, 2.72), arrowprops=dict(arrowstyle="-|>", color="#2e6b29", lw=1.3))
    ax.text(6.75, 2.18, r"$Q$", color="#2e6b29", fontsize=8.3, ha="center")

    ax.annotate("", xy=(8.68, 6.08), xytext=(8.68, 6.96), arrowprops=dict(arrowstyle="-|>", color="#666666", lw=1.1, ls="--"))
    ax.annotate("", xy=(8.68, 4.42), xytext=(8.68, 3.68), arrowprops=dict(arrowstyle="-|>", color="#666666", lw=1.1, ls="--"))
    ax.text(9.45, 6.50, r"$O_0$", color="#555555", fontsize=7.7, ha="center")
    ax.text(9.45, 4.00, r"$O_1$", color="#555555", fontsize=7.7, ha="center")

    ax.text(1.28, 9.22, r"loops $S^{(0)}$ ($\alpha$)", fontsize=7.7, color="#1f5a96", ha="center")
    ax.text(1.28, 1.15, r"loops $S^{(1)}$ ($\alpha$)", fontsize=7.7, color="#1f5a96", ha="center")
    ax.text(4.95, 9.22, r"$L_1$ ($\gamma$)", fontsize=7.7, color="#c05600", ha="center")
    ax.text(4.95, 1.15, r"$L_2$ ($\gamma$)", fontsize=7.7, color="#c05600", ha="center")
    ax.text(8.68, 9.22, r"TP $\mathrm{Rem}_{0,1} \to |z_{0,1}\rangle$", fontsize=7.3, color="#555555", ha="center")
    ax.text(5.15, 0.35, r"Unique interference cycle $\{P,Q\}$ ($H^{(a)}\!\otimes\!H^{(b)}$); $q=1/5$ mixing",
            fontsize=7.4, color="#b30000", ha="center", style="italic")
    ax.text(5.15, -0.25, r"Zero-dump MUB ($D=2d_s$): $D=6$ ($12$ ops, $P^\leftrightarrow > 0$); Exact $d=3$ BE",
            fontsize=7.3, color="#1f5a96", ha="center", fontweight="bold")

    # ------------------------------------------------------------------
    # Panel (b): Noisy Mixing Shifts Threshold d_s = 12 -> d_s = 10 (D = 49)
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ds_cont = np.linspace(3.0, 18.0, 400)
    w_cont = 1.0 / np.sqrt(ds_cont)
    p_cont = w_cont / (1.0 + w_cont)

    # q = 0 (orthogonal inputs) vs q = 1/5 (noisy binary mixing)
    g_q0 = 1.0 - (1.0 + w_cont) * h2(p_cont)
    q = 0.2
    u_cont = q * (1.0 - p_cont) + (1.0 - q) * p_cont
    g_q2 = (1.0 + w_cont) * (1.0 - h2(u_cont)) - w_cont * (1.0 - h2(q))

    ax2.axhline(0.0, color="#333333", lw=1.0, ls="--", zorder=1)
    ax2.axvspan(9.0, 18.6, color="#e6f5ea", alpha=0.60, zorder=0, label=r"$q=1/5$ $P^{(1)}>0$ ($d_s \geq 10$)")
    ax2.plot(ds_cont, g_q0, color="#888888", lw=1.4, ls="--", zorder=2, label=r"Orthogonal $q=0$ ($d_s^* \approx 11.58$)")
    ax2.plot(ds_cont, g_q2, color="#1f5a96", lw=2.2, zorder=3, label=r"Noisy mixing $q=1/5$ ($d_s^* = 9$)")

    # Key integer points on q = 1/5 curve
    pts_ds = np.array([6, 8, 9, 10, 12, 16], dtype=float)
    pts_w = 1.0 / np.sqrt(pts_ds)
    pts_p = pts_w / (1.0 + pts_w)
    pts_u = q * (1.0 - pts_p) + (1.0 - q) * pts_p
    pts_g = (1.0 + pts_w) * (1.0 - h2(pts_u)) - pts_w * (1.0 - h2(q))

    ax2.scatter(pts_ds[:3], pts_g[:3], s=36, color="#888888", edgecolors="black", zorder=4)
    ax2.scatter(pts_ds[3:], pts_g[3:], s=58, color="#d62728", edgecolors="black", zorder=5)

    ax2.annotate(r"$d_s=10 \Rightarrow \mathbf{D=49}$" + "\n" + r"$H_2\!\otimes\!F_5$ (96 ops, $<50$!)",
                 xy=(10, pts_g[3]), xytext=(3.6, 0.085),
                 arrowprops=dict(arrowstyle="->", color="#b30000", lw=1.2),
                 fontsize=7.8, color="#b30000", fontweight="bold")
    ax2.annotate(r"$d_s=12 \Rightarrow D=63$" + "\n" + r"all-real $H_{12}$",
                 xy=(12, pts_g[4]), xytext=(11.8, 0.145),
                 arrowprops=dict(arrowstyle="->", color="#2e6b29", lw=1.1),
                 fontsize=7.6, color="#2e6b29", fontweight="bold")
    ax2.annotate(r"$d_s=16 \Rightarrow \mathbf{D=74}$" + "\n" + r"$H_4\!\otimes\!H_4$ (Exact $\mathbb{Q}$ Choi)",
                 xy=(16, pts_g[5]), xytext=(11.6, -0.075),
                 arrowprops=dict(arrowstyle="->", color="#1f5a96", lw=1.1),
                 fontsize=7.7, color="#1f5a96", fontweight="bold")
    ax2.annotate(r"$d_s=3 \Rightarrow \mathbf{D=6}$ (12 ops)" + "\n" + r"zero-dump MUB $P^\leftrightarrow > 0$",
                 xy=(3.1, g_q2[0]), xytext=(4.3, -0.155),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=1.0),
                 fontsize=7.5, color="#222222", fontweight="bold")

    ax2.set_xlim(2.6, 18.6)
    ax2.set_ylim(-0.24, 0.22)
    ax2.set_xlabel(r"Twist block size $d_s = d_a d_b$")
    ax2.set_ylabel(r"Normalized output rate $\Delta_{\mathrm{out}} / \mathrm{sig}$")
    ax2.set_title(r"(b) Noisy Mixing Shifts $d_s^*: 11.58 \to 9$", fontweight="bold", fontsize=10.3, pad=8)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.2)
    ax2.grid(alpha=0.22, linestyle=":")

    # ------------------------------------------------------------------
    # Panel (c): Boosted Certified Unassisted Rates & Linear Drag (q = 1/5)
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    labels = [
        r"$D=49$" + "\n" + r"($H_2\!\otimes\!F_5$)",
        r"$D=63$" + "\n" + r"($H_{12}$, real)",
        r"$D=74$" + "\n" + r"($H_4\!\otimes\!H_4, \mathbb{Q}$)",
    ]
    x = np.arange(len(labels))
    width = 0.24

    # Exact certified 2*Delta_out, linear drag 2*(6/5)*(w_mid_bad + w_z_bad), and net P^(1) (bits/use)
    out_bits  = [2.038e-9,  1.448e-7, 2.763e-6]
    drag_bits = [1.297e-9,  7.584e-8, 1.925e-6]
    net_bits  = [7.403e-10, 6.893e-8, 8.382e-7]

    ax3.bar(x - width, out_bits,  width, label=r"$+2\Delta_{\mathrm{out}}$", color="#2e7d32", edgecolor="black", lw=0.7)
    ax3.bar(x,         drag_bits, width, label=r"Linear $\frac{6}{5}$ drag", color="#e67e22", edgecolor="black", lw=0.7)
    ax3.bar(x + width, net_bits,  width, label=r"Certified $P^{(1)}$", color="#1f5a96", edgecolor="black", lw=0.7)

    ax3.set_yscale("log")
    ax3.set_xlim(-0.52, 2.66)
    ax3.set_ylim(2e-10, 1.8e-5)
    ax3.set_xticks(x)
    ax3.set_xticklabels(labels, fontsize=8.0)
    ax3.set_ylabel(r"Unassisted private rate (bits / channel use)")
    ax3.set_title(r"(c) Boosted Certified Rates ($q=1/5$)", fontweight="bold", fontsize=10.3, pad=8)
    ax3.legend(loc="upper left", frameon=True, framealpha=0.94, ncol=1, fontsize=7.6)
    ax3.grid(axis="y", alpha=0.25, linestyle=":")

    net_strs = [r"$7.4\!\times\!10^{-10}$", r"$6.9\!\times\!10^{-8}$", r"$8.4\!\times\!10^{-7}$"]
    label_ys = [out_bits[0] * 1.55, out_bits[1] * 1.55, out_bits[2] * 1.55]
    for idx, (val, ly, st) in enumerate(zip(net_bits, label_ys, net_strs)):
        ax3.annotate(
            st,
            xy=(idx + width, val * 1.06),
            xytext=(idx + width, ly),
            ha="center",
            va="bottom",
            fontsize=7.2,
            fontweight="bold",
            color="#1f5a96",
            arrowprops=dict(arrowstyle="->", color="#1f5a96", lw=0.85, shrinkA=1.0, shrinkB=1.0),
        )

    fig.subplots_adjust(left=0.025, right=0.985, top=0.89, bottom=0.145)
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
