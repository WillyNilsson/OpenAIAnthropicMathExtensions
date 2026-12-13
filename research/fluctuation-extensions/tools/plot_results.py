#!/usr/bin/env python3
"""Render exact analytic quantities and explicitly labelled scaling examples."""

from __future__ import annotations

import importlib.util
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    spec = importlib.util.spec_from_file_location("operational", root / "diagnostics" / "operational.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    out = root / "figures"
    out.mkdir(exist_ok=True)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.spines.top": False, "axes.spines.right": False})
    fig, axes = plt.subplots(1, 2, figsize=(12.2, 4.7))
    r = np.linspace(-2, 1, 121)
    exact = [module.two_w_probability(float(x))[0] for x in r]
    axes[0].plot(r, exact, color="#155f88", lw=2.7, label="Joint four-cut prediction")
    axes[0].plot(r, norm.sf(r / math.sqrt(4 / 9)), color="#b8542c", lw=2,
                 ls="--", label="One cut alone")
    axes[0].scatter([0, 0], [math.asin(.25) / math.pi, .5], color=["#155f88", "#b8542c"], zorder=5)
    axes[0].annotate("8.04%", (0, math.asin(.25) / math.pi), xytext=(.15, .16),
                     arrowprops={"arrowstyle": "-", "color": "#155f88"}, color="#155f88")
    axes[0].annotate("50%", (0, .5), xytext=(.18, .56), color="#b8542c")
    axes[0].axvline(0, color="#c6cdd2", lw=1, zorder=0)
    axes[0].set(xlabel="Target offset r (bits per square-root copy)",
                ylabel="Limiting success probability / squared fidelity", ylim=(-.015, 1.02),
                title="Two W states with separate helpers")
    axes[0].legend(loc="upper right", frameon=False, fontsize=9)
    n = np.geomspace(16, 1e6, 250)
    axes[1].plot(n, .5 * np.log2(n) / n, color="#155f88", lw=2.7,
                 label="Logarithmic deficit scale: ½ log₂(n) / n")
    axes[1].axhline(1 / 6, color="#b8542c", lw=2, ls="--",
                   label="Exact stabilizer gap: 4 − 23/6")
    axes[1].set(xscale="log", xlabel="Number of copies n", ylabel="GHZ-bit deficit per input copy",
                ylim=(-.005, .185), title="Why logarithmic loss does not prove a rate gap")
    axes[1].legend(loc="center right", frameon=False, fontsize=8.5)
    axes[1].text(.98, .07, "Unrestricted reliable gap remains unknown.\n"
                 "Blue curve illustrates the asymptotic scale;\nit omits the unspecified additive constant.",
                 transform=axes[1].transAxes, ha="right", va="bottom", fontsize=9, color="#414d55")
    for ax in axes:
        ax.grid(True, color="#e7ecef", linewidth=.8)
        ax.set_axisbelow(True)
    fig.suptitle("Joint fluctuations predict reliability; sublinear loss disappears per copy",
                 fontsize=14, fontweight="bold", y=1.02)
    fig.tight_layout()
    fig.savefig(out / "reliability_and_scaling.png", dpi=190, bbox_inches="tight")
    fig.savefig(out / "reliability_and_scaling.pdf", bbox_inches="tight")
    print(out / "reliability_and_scaling.png")


if __name__ == "__main__":
    main()
