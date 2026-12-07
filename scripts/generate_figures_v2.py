#!/usr/bin/env python3
"""Generate publication-grade 3-panel figure for ARR-2026-4X7V0HX1P584ERK0 v2."""
from __future__ import annotations

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures" / "fig1_three_gap_allq_renyi_v2.png"
OUT.parent.mkdir(parents=True, exist_ok=True)

s1 = (math.sqrt(5) - 1) / 2
s2 = math.sqrt(2) - 1
s3 = (math.sqrt(13) - 3) / 2


def E_last(a: float, b: float, q: float) -> float:
    wb, Xb = b, (1 + a) / (1 + a * b)
    ws, Xs = 1 - b, 1 / (1 + a * b)
    if abs(q) < 1e-9:
        return -(wb * math.log(Xb) + ws * math.log(Xs))
    if abs(q - 1.0) < 1e-9:
        return wb * Xb * math.log(Xb) + ws * Xs * math.log(Xs)
    return math.log(wb * Xb**q + ws * Xs**q) / (q - 1.0)


def Eq_max_closed(a: float, b: float, i: int, q: float) -> float:
    if abs(q - 1.0) < 1e-9:
        q = 1.0 + 1e-7
    c1, c2 = 1 - i * a, 1 - (i + 1) * a
    Aq = c1**q + (b + i) * a**q
    Bq = c1**q - c2**q - a**q
    Lq = Bq / (q - 1.0)
    return (q / (q - 1.0)) * math.log((Aq + (b + i + 1) * Bq) / (q * (1 + a * b))) - math.log(Lq)


plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "figure.dpi": 220,
})

fig, axes = plt.subplots(1, 3, figsize=(14.4, 4.35), constrained_layout=True)

# ---------------- PANEL (a): All-q liminf E_q & Golden-Silver Phase Transition q* ----------------
ax = axes[0]
qs = np.geomspace(0.2, 60.0, 260)
y_s1 = [E_last(s1, s1, q) for q in qs]
y_s2 = [E_last(s2, s2, q) for q in qs]
y_s3 = [E_last(s3, s3, q) for q in qs]
y_21 = [E_last(3/7, 4/7, q) if q >= 1.0 else q * (math.log(25/18)**2) / 8.0 for q in qs]

ax.semilogx(qs, y_s1, color="#C88A00", lw=2.0, label=r"Golden $\varphi = [0;\overline{1}]$")
ax.semilogx(qs, y_s2, color="#1B4F9C", lw=2.3, label=r"Silver $\sigma_2 = [0;\overline{2}]$ (max off $\varphi$)")
ax.semilogx(qs, y_s3, color="#7A4988", lw=1.6, ls="--", label=r"Bronze $\sigma_3 = [0;\overline{3}]$")
ax.semilogx(qs, y_21, color="#0B7A75", lw=1.6, ls=":", label=r"Class 2.1 upper barrier")

q_star = 12.5695293
y_star = E_last(s2, s2, q_star)
ax.axvline(q_star, color="#B22222", lw=1.1, ls="-.")
ax.scatter([q_star], [y_star], color="#B22222", s=38, zorder=6)
ax.annotate(
    r"$q_* \approx 12.57$" + "\n" + r"($\sigma_2$ beats $\varphi$!)",
    xy=(q_star, y_star),
    xytext=(2.3, 0.148),
    fontsize=8.2,
    color="#901010",
    fontweight="bold",
    arrowprops=dict(arrowstyle="->", color="#901010", lw=1.0),
)
ax.axhline(math.log((1 + math.sqrt(2)) / 2), color="#1B4F9C", lw=0.8, ls="--", alpha=0.45)
ax.text(0.23, math.log((1 + math.sqrt(2)) / 2) + 0.004, r"$\log D_{\min}(\sigma_2)$", fontsize=7.6, color="#1B4F9C")
ax.set_xlabel(r"R\'enyi order $q$ (log scale)")
ax.set_ylabel(r"$\liminf E_q(\alpha)$")
ax.set_title(r"(a) All-$q$ $\liminf E_q$ & phase transition $q_*$", fontweight="bold")
ax.set_ylim(0.0, 0.205)
ax.grid(True, which="both", alpha=0.22)
ax.legend(loc="lower right", frameon=True, framealpha=0.92)

# ---------------- PANEL (b): All-q limsup E_q & Universal U(q) Isolation ----------------
ax = axes[1]
qs2 = np.geomspace(0.2, 50.0, 240)
u_s2 = [Eq_max_closed(s2, s2, 0, q) for q in qs2]
u_s2_i1 = [Eq_max_closed(s2, s2, 1, q) if q >= 0.4 else E_last(s2, s2, q) for q in qs2]
u_3b = [Eq_max_closed(1/3, 1/4, 0, q) for q in qs2]
u_3a = [Eq_max_closed(1/4, 0.0, 1, q) if q >= 1.5 else Eq_max_closed(1/4, 0.0, 0, q) for q in qs2]
u_21 = [Eq_max_closed(7/18, 1/3, 0, q) if q <= 6.0 else Eq_max_closed(3/7, 4/7, 0, q) for q in qs2]

ax.semilogx(qs2, u_s2, color="#1B4F9C", lw=2.3, label=r"Silver $\sigma_2$ exact $E_q^{\max}$ ($i=0$)")
ax.semilogx(qs2, u_21, color="#D95F02", lw=1.7, ls="--", label=r"Class 2.1 lower barrier ($i=0$)")
ax.semilogx(qs2, u_3b, color="#0B7A75", lw=1.5, ls="-.", label=r"Class 3b lower barrier ($i=0$)")
ax.semilogx(qs2, u_3a, color="#7A4988", lw=1.5, ls=":", label=r"Class 3a lower barrier ($i=0/1$)")
ax.semilogx(qs2[qs2 >= 0.4], [Eq_max_closed(s2, s2, 1, q) for q in qs2[qs2 >= 0.4]],
            color="#666666", lw=1.2, ls="--", alpha=0.8, label=r"Silver $\sigma_2$ ripple $i=1$")
ax.axvline(14.0, color="#444444", lw=0.9, ls=":")
ax.text(15.2, 0.22, r"$U(q)$ tail" + "\n" + r"$q \geq 14$", fontsize=7.8, color="#333333")
ax.set_xlabel(r"R\'enyi order $q$ (log scale)")
ax.set_ylabel(r"$\limsup E_q(\alpha)$")
ax.set_title(r"(b) All-$q$ $\limsup E_q$ silver-mean isolation", fontweight="bold")
ax.set_ylim(0.0, 0.78)
ax.grid(True, which="both", alpha=0.22)
ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.5)

# ---------------- PANEL (c): Third-Level Markov Breaking & Metallic Means ----------------
ax = axes[2]
labels = [r"$\sigma_1$"+"\n"+r"($\varphi$)", r"$\sigma_2$"+"\n(silver)", r"$[2,2,1,1]$"+"\n(Markov)",
          r"$[2^\infty,1,1]$"+"\n(homocl.)", r"$\sigma_3$"+"\n(bronze)", r"$\sigma_4$"]
# Plot normalized ratios to silver mean for liminf D and liminf V
d_vals = [
    (1 + s1)/(1 + s1**2),
    (1 + s2)/(1 + s2**2),
    1.139039,
    (2 + math.sqrt(2))/3,
    (1 + s3)/(1 + s3**2),
    (1 + (math.sqrt(5)-2))/(1 + (math.sqrt(5)-2)**2),
]
v_vals = [
    s1**3*(1-s1)/(1+s1**2)**2,
    s2**3*(1-s2)/(1+s2**2)**2,
    0.026826,
    (3*math.sqrt(2)-4)/9,
    s3**3*(1-s3)/(1+s3**2)**2,
    ((math.sqrt(5)-2)**3)*(3-math.sqrt(5))/(1+(math.sqrt(5)-2)**2)**2,
]
d_rel = [x / d_vals[1] for x in d_vals]
v_rel = [x / v_vals[1] for x in v_vals]

idx = np.arange(len(labels))
w = 0.36
ax.bar(idx - w/2, d_rel, width=w, color="#1B4F9C", alpha=0.88, label=r"$\liminf D / D_{\min}(\sigma_2)$")
ax.bar(idx + w/2, v_rel, width=w, color="#0B7A75", alpha=0.88, label=r"$\liminf V / V_{\min}(\sigma_2)$")
ax.axhline(1.0, color="#B22222", lw=1.0, ls="--")
ax.annotate(r"$\sigma_3$ beats"+"\nClass 2.1", xy=(4 - w/2, d_rel[4]), xytext=(3.05, 1.33),
            fontsize=7.6, color="#1B4F9C", fontweight="bold",
            arrowprops=dict(arrowstyle="->", color="#1B4F9C", lw=0.9))
ax.annotate(r"$\frac{8}{9} > \mathrm{Markov}$", xy=(3 + w/2, v_rel[3]), xytext=(1.95, 1.18),
            fontsize=7.6, color="#0B7A75", fontweight="bold",
            arrowprops=dict(arrowstyle="->", color="#0B7A75", lw=0.9))
ax.annotate(r"$\sigma_4 = \varphi$!", xy=(5 - w/2, d_rel[5]), xytext=(4.35, 1.12),
            fontsize=7.6, color="#901010", fontweight="bold",
            arrowprops=dict(arrowstyle="->", color="#901010", lw=0.9))
ax.set_xticks(idx)
ax.set_xticklabels(labels, fontsize=7.8)
ax.set_ylabel(r"Ratio relative to silver mean $\sigma_2$")
ax.set_title(r"(c) Third-level Markov breaking & $\sigma_m$", fontweight="bold")
ax.set_ylim(0.0, 1.72)
ax.grid(True, axis="y", alpha=0.22)
ax.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)

fig.savefig(OUT, dpi=220)
print(f"Saved figure to {OUT} ({OUT.stat().st_size} bytes)")
