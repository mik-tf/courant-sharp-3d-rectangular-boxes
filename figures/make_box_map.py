"""Map of the (B, C) plane for Courant-sharp Dirichlet eigenvalues on 3D boxes.

B = 1/b^2, C = 1/c^2 with 1 <= B <= C. Draws the certified regions
(box, band, needle, slab) and the loci of the six Courant-sharp families.
Run: python3 make_box_map.py  (writes courant_sharp_3d_box_map.pdf and .png)
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

matplotlib.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9,
    "pdf.fonttype": 42,
    "hatch.linewidth": 0.4,
})

HERE = os.path.dirname(os.path.abspath(__file__))
BMAX, CMAX = 60.0, 66.0 * 60.0

fig, ax = plt.subplots(figsize=(6.4, 5.0))
ax.set_xscale("log")
ax.set_yscale("log")
ax.set_xlim(1.0, BMAX)
ax.set_ylim(1.0, CMAX)

B = np.geomspace(1.0, BMAX, 400)

# certified regions (light fills)
def band(b0, b1, color, label):
    bb = np.geomspace(b0, b1, 200)
    ax.fill_between(bb, bb, 66 * bb, color=color, alpha=0.35, lw=0, label=label)

band(1.0, 8.0, "#c6dbef", r"box: $1\leq B\leq 8$, $C\leq 66B$")
band(8.0, 37.0, "#c7e9c0", r"band: $8<B\leq 37$, $C\leq 66B$")
band(37.0, BMAX, "#fdd0a2", r"needle: $B>37$")
ax.fill_between(B, 66 * B, CMAX, color="#dadaeb", alpha=0.55, lw=0,
                label=r"slab: $C>66B$")

ax.plot(B, B, color="0.25", lw=0.8)
ax.plot(B, 66 * B, color="#54278f", lw=1.0, ls="--")
ax.axvline(8.0, color="0.35", lw=0.7, ls=":")
ax.axvline(37.0, color="#a63603", lw=1.0, ls="--")
# slope of a line C = const * B on screen, so labels sit parallel to it
def screen_angle(b0, b1):
    p0 = ax.transData.transform((b0, b0))
    p1 = ax.transData.transform((b1, b1))
    return np.degrees(np.arctan2(p1[1] - p0[1], p1[0] - p0[0]))

ANG = screen_angle(10.0, 30.0)
ax.text(11.0, 66 * 11.0 * 1.35, r"$C=66B$", color="#54278f", rotation=ANG,
        rotation_mode="anchor", ha="left", va="bottom")
ax.text(38.5, 1.3, r"$B=37$", color="#a63603", rotation=90, ha="left", va="bottom")
ax.text(20.0, 20.0 / 1.35, r"$C=B$", color="0.25", rotation=ANG,
        rotation_mode="anchor", ha="left", va="top")

# (m,1,1) thresholds B = (m^2-1)/3: Courant-sharp for B >= threshold
for m in range(3, 13):
    t = (m * m - 1) / 3.0
    if t > BMAX:
        break
    ax.plot([t, t], [t, 66 * t], color="0.45", lw=0.5, ls=(0, (1, 2)))
    ax.text(t, CMAX * 1.08, rf"${m}$", ha="center", va="bottom", fontsize=8, color="0.3")
ax.text(2.45, CMAX * 1.08, r"$m=$", ha="right", va="bottom", fontsize=8, color="0.3")

# (2,2,1): B <= 5/3, C >= 1 + B
bb = np.linspace(1.0, 5.0 / 3.0, 100)
ax.fill_between(bb, 1 + bb, CMAX, facecolor="none", edgecolor="#08519c",
                hatch="////", lw=0.0)
ax.plot(bb, 1 + bb, color="#08519c", lw=1.2)
ax.text(1.05, 1500, r"$(2,2,1)$", color="#08519c", fontsize=8,
        bbox=dict(fc="white", ec="none", pad=0.5))

# (3,2,1): 8/5 <= B <= 7/3, C >= (8 + 3B)/3
bb = np.linspace(8.0 / 5.0, 7.0 / 3.0, 100)
ax.fill_between(bb, (8 + 3 * bb) / 3, CMAX, facecolor="none", edgecolor="#006d2c",
                hatch="\\\\\\\\", lw=0.0)
ax.plot(bb, (8 + 3 * bb) / 3, color="#006d2c", lw=1.2)
ax.text(1.7, 300, r"$(3,2,1)$", color="#006d2c", fontsize=8,
        bbox=dict(fc="white", ec="none", pad=0.5))

# (4,2,1): B = 3, C >= 8
ax.plot([3.0, 3.0], [8.0, CMAX], color="#cb181d", lw=1.6)
ax.plot([3.0], [8.0], "o", color="#cb181d", ms=3.5)
ax.text(3.15, 60, r"$(4,2,1)$", color="#cb181d", fontsize=8)

# cube and (1,2,1) on B = 1
ax.plot([1.0], [1.0], "s", color="k", ms=5, clip_on=False, zorder=5)
ax.annotate(r"cube $(1,1,2)$", xy=(1.0, 1.0), xytext=(1.7, 1.15), fontsize=8,
            ha="left", va="center",
            arrowprops=dict(arrowstyle="-", lw=0.6, relpos=(0.0, 0.5),
                            shrinkA=0, shrinkB=0))
ax.plot([1.0, 1.0], [1.0, CMAX], color="k", lw=2.2, clip_on=False)
ax.text(1.04, 6.0, r"$(1,2,1)$", fontsize=8, rotation=90,
        bbox=dict(fc="white", ec="none", pad=0.5))

ax.set_xlabel(r"$B = 1/b^2$")
ax.set_ylabel(r"$C = 1/c^2$")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.13), ncol=2, fontsize=7.5,
          frameon=False)
fig.tight_layout()
for ext in ("pdf", "png"):
    fig.savefig(os.path.join(HERE, f"courant_sharp_3d_box_map.{ext}"), dpi=200)
