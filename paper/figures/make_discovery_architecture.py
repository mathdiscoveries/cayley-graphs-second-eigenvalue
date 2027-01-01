#!/usr/bin/env python3
"""Section 1 Discovery & Proof Architecture schematic (nominal 7-inch
source width, scaled to 0.98 of text width in each edition).

Three columns per row: (i) what was found, (ii) how it was found, and
(iii) how it is proved in the paper (`Lean 4 kernel` and a
flat borderless `Unsettled` tag). Verifies row-band and column-gutter
non-overlap invariants before saving `discovery_architecture.png` at 300 DPI.
"""

from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch, Rectangle  # noqa: E402

HERE = Path(__file__).resolve().parent
NAVY = '#1B4F72'
DARK = '#163A54'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
MUTED = '#4A5568'
FS = 8.0

ROWS = [
    (
        'Conjecture 4.1 holds: for every odd $n\\geq 7$\nand every admissible $I$',
        'weighted combination of the two gaps\nwith one-signed optional terms',
        'lean',
        'Theorem 1; Lemmas 10, 11',
    ),
    (
        'Weak form of Conjecture 6.1, exact tie\ncriterion $S_n(O)=1$, and companion laws',
        'closed forms of the three candidate\ndifferences and integrality',
        'lean',
        'Thms. 2, 3; Props. 12, 13; App. B',
    ),
    (
        'Tie at $n=23$, $I=\\{19,22,23\\}$ ($875\\cdot 18!$);\nunique among $2^{20}$ sets; none for $n\\leq 21$',
        'exhaustive search up to $n=23$ and\ngeometric tail bound on $S_n(O)$',
        'lean',
        'Theorems 4 to 6; Appendix A',
    ),
    (
        'Refutation for infinitely many odd $n$:\n$n_a=a!-a+3$ for every even $a\\geq 4$',
        'solving $S_n(\\{k\\})=1$ with a single\nodd optional cycle length $k_a=n_a-a$',
        'lean',
        'Theorem 7, Corollary 8',
    ),
    (
        'At $n=23$ the four-way tie is the second\nlargest eigenvalue of the graph',
        'formalized $S_n$ character theory;\n1,255 partitions in the Lean 4 kernel',
        'lean',
        'Proposition 9; Props. 14, 15',
    ),
    (
        'Attainer split in Conjecture 4.1; can\n$S_n(O)=1$ hold with $|O|\\geq 2$?',
        'not settled here',
        'open',
        'Section 6',
    ),
]

TAG = {
    'lean': ('Lean 4 kernel', NAVY, 'white', True),
    'wlean': ('Written + Lean', '#3D5A73', 'white', True),
    'open': ('Unsettled', PANEL, MUTED, False),
}


def main() -> None:
    fig_w, fig_h = Fraction(700, 100), Fraction(328, 100)
    cols = [
        (Fraction(8, 100), Fraction(248, 100), '(i) What was found'),
        (Fraction(262, 100), Fraction(216, 100), '(ii) How it was found'),
        (Fraction(484, 100), Fraction(208, 100), '(iii) How it is proved'),
    ]
    for idx in range(len(cols) - 1):
        assert cols[idx][0] + cols[idx][1] < cols[idx + 1][0]

    top = Fraction(322, 100)
    row_h = Fraction(43, 100)
    row_bands = []
    for i in range(len(ROWS)):
        y_lo = top - Fraction(30, 100) - (i + 1) * row_h + Fraction(2, 100)
        y_hi = y_lo + row_h - Fraction(3, 100)
        row_bands.append((y_lo, y_hi))
    for idx in range(len(row_bands) - 1):
        assert row_bands[idx][0] > row_bands[idx + 1][1]
    assert row_bands[-1][0] > Fraction(30, 100)

    fig = plt.figure(figsize=(float(fig_w), float(fig_h)), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, float(fig_w))
    ax.set_ylim(0, float(fig_h))
    ax.axis('off')

    for x, wd, title in cols:
        ax.add_patch(Rectangle((float(x), float(top - Fraction(26, 100))), float(wd), 0.24, fc=NAVY, ec='none'))
        ax.text(
            float(x + wd / 2), float(top - Fraction(14, 100)), title,
            ha='center', va='center', fontsize=FS + 0.5, color='white', weight='bold',
        )

    for i, ((found, how, tier, where), (y_lo, y_hi)) in enumerate(zip(ROWS, row_bands)):
        fc = TINT if i % 2 == 0 else 'white'
        ymid = float((y_lo + y_hi) / 2)
        ax.add_patch(Rectangle((0.08, float(y_lo)), 6.84, float(y_hi - y_lo), fc=fc, ec='none'))
        ax.text(0.14, ymid, found, ha='left', va='center', fontsize=FS, color='#1A1A1A', linespacing=1.14)
        ax.text(2.68, ymid, how, ha='left', va='center', fontsize=FS, color='#1A1A1A', linespacing=1.14)
        label, bg, ink, boxed = TAG[tier]
        if boxed:
            ax.add_patch(
                FancyBboxPatch(
                    (4.90, ymid + 0.010), 1.06, 0.155,
                    boxstyle='round,pad=0.0,rounding_size=0.04', fc=bg, ec='none',
                )
            )
        ax.text(
            4.90 + (0.53 if boxed else 0.0), ymid + 0.088,
            label, ha='center' if boxed else 'left', va='center',
            fontsize=FS, color=ink, weight='bold',
        )
        ax.text(4.90, ymid - 0.092, where, ha='left', va='center', fontsize=FS, color=DARK)

    ax.text(
        0.08, 0.15,
        'Lean 4 proves 17 of 17 numbered claims, and the character table for every n >= 5;\n'
        'global second-eigenvalue attainment for family orders beyond n = 23 uses Theorem 6.3(b) of Li, Xia and Zhou.',
        ha='left', va='center', fontsize=FS, color=MUTED, style='italic',
    )

    out = HERE / 'discovery_architecture.png'
    fig.savefig(out, dpi=300)
    (HERE / 'discovery_architecture.out').write_text(
        f'discovery_architecture.png written at 300 dpi, {float(fig_w):.2f} x {float(fig_h):.2f} in\n'
        f'rows: {len(ROWS)}; tags: ' + ', '.join(TAG[r[2]][0] for r in ROWS) + '\n'
        f'column spans: ' + ', '.join(f'[{float(x):.2f}, {float(x + w):.2f}]' for x, w, _ in cols) + '\n',
        encoding='utf-8',
    )
    print(out)


if __name__ == '__main__':
    main()
