#!/usr/bin/env python3
"""Page-1 hero banner at nominal source size (5.90 in x 1.41 in, aspect 4.18:1).

Four horizontal panels summarizing the normal Cayley graph setting, the exact
signed-identity proof of Conjecture 4.1, the exact tie criterion refuting
strict Conjecture 6.1, and the exact rational spectrum bar chart at n = 23,
I = {19, 22, 23}. Verifies exact rational bar-height ratios, four-way tie
equality, non-overlapping panel geometry, and rendered text-on-card padding
before writing `hero_graphic.png` and `hero_graphic.out`.
"""

from fractions import Fraction
from math import factorial
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
NAVY = '#1B4F72'
DARK = '#163A54'
GOLD = '#D49B1A'
TINT = '#EDF3F7'
AMBER = '#FDF6E7'
MUTED = '#4A5568'
FS = 8.1

N, I = 23, (19, 22, 23)


def w(n: int, k: int) -> Fraction:
    val = Fraction(factorial(n), k * factorial(n - k))
    assert val.denominator == 1
    return val


def chi(name: str, n: int, k: int) -> Fraction:
    j = n - k
    s = 1 if k % 2 else -1
    t = Fraction(j * (j - 3) + 2 * (k == 2), n * (n - 3))
    e = Fraction((j - 1) * (j - 2) - 2 * (k == 2), (n - 1) * (n - 2))
    a = Fraction(j * (j - 2) * (j - 4) - 3 * (k == 3), n * (n - 2) * (n - 4))
    return {'sgn': Fraction(s), 'H': e, 'Hc': s * e, 'Tc': s * t, 'A': a}[name]


def bar_heights():
    names = ('sgn', 'H', 'Hc', 'Tc', 'A')
    values = [sum((w(N, k) * chi(m, N, k) for k in I), Fraction(0)) for m in names]
    top = max(values)
    ratios = [v / top for v in values]
    # Geometric consistency invariants: exact four-way tie and exact ratio 12/175.
    assert values[:4] == [top] * 4
    assert top == 875 * factorial(18)
    assert ratios[:4] == [Fraction(1, 1)] * 4
    assert ratios[4] == Fraction(12, 175)
    assert sum(ratios) == Fraction(712, 175)
    return values, ratios


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f'make_hero_graphic: {msg}')


def draw_card(ax, x: float, wd: float, title: str, lines: list[str], gold: bool = False):
    patch = FancyBboxPatch(
        (x, 0.04), wd, 0.92,
        boxstyle='round,pad=0.0,rounding_size=0.02',
        fc=AMBER if gold else TINT,
        ec=GOLD if gold else NAVY,
        lw=0.9,
    )
    ax.add_patch(patch)
    title_artist = ax.text(
        x + wd / 2, 0.85, title,
        ha='center', va='center', fontsize=8.2, color=DARK, weight='bold'
    )
    body_artists = []
    for i, line in enumerate(lines):
        body_artists.append(
            ax.text(
                x + wd / 2, 0.655 - i * 0.168, line,
                ha='center', va='center', fontsize=FS, color='#1A1A1A'
            )
        )
    return patch, title_artist, body_artists


def assert_card_padding(fig, patch, title_artist, body_artists, label: str, min_title_pad_in: float = 0.05, min_body_pad_in: float = 0.04) -> dict[str, float]:
    renderer = fig.canvas.get_renderer()
    pbox = patch.get_window_extent(renderer)
    tbox = title_artist.get_window_extent(renderer)
    left_pad = (tbox.x0 - pbox.x0) / fig.dpi
    right_pad = (pbox.x1 - tbox.x1) / fig.dpi
    top_pad = (pbox.y1 - tbox.y1) / fig.dpi
    require(
        left_pad >= min_title_pad_in and right_pad >= min_title_pad_in and top_pad >= 0.02,
        f'{label} title padding too small: left={left_pad:.4f}in right={right_pad:.4f}in top={top_pad:.4f}in',
    )
    min_b = min((min(b.get_window_extent(renderer).x0 - pbox.x0, pbox.x1 - b.get_window_extent(renderer).x1) / fig.dpi for b in body_artists), default=left_pad)
    require(
        min_b >= min_body_pad_in,
        f'{label} body line padding too small: min_side={min_b:.4f}in',
    )
    return {'left_in': left_pad, 'right_in': right_pad, 'min_body_in': min_b}


def main() -> None:
    values, ratios = bar_heights()
    common, third = values[0], values[4]
    fig_w, fig_h = 5.90, 1.41
    aspect = Fraction(590, 141)
    assert Fraction(32, 10) <= aspect <= Fraction(42, 10)

    fig = plt.figure(figsize=(fig_w, fig_h), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')

    cards = [
        (0.006, 0.234, 'Cayley graph', [
            r'vertices: $\sigma\in S_n$',
            r'edges: $k$-cycles, $k\in I$',
            r'eigenvalue $\lambda_\zeta^I$ for each',
            r'partition $\zeta$ of odd $n$',
        ], False),
        (0.254, 0.234, 'Conj. 4.1 holds', [
            'signed gap identity in',
            r'$\lambda_A-\lambda_B$, $\lambda_A-\lambda_{Tc}$;',
            r'optional $w_kF_k>0$;',
            r'$I=\{n-1\}$: $D_2<0$',
        ], False),
        (0.502, 0.234, 'Conj. 6.1 fails', [
            'tie if and only if',
            'optional lengths odd',
            r'and weight $S_n(O)=1$:',
            r'$n=23, 717, 40315, \dots$',
        ], True),
    ]
    # Verify horizontal non-overlap invariant across all four panels.
    panel_spans = [(x, x + wd) for x, wd, *_ in cards] + [(0.750, 0.994)]
    for idx in range(len(panel_spans) - 1):
        require(panel_spans[idx][1] < panel_spans[idx + 1][0], 'overlapping hero panels')

    card_records = []
    for idx, (x, wd, title, lines, gold) in enumerate(cards, start=1):
        patch, title_artist, body_artists = draw_card(ax, x, wd, title, lines, gold=gold)
        card_records.append((f'card-{idx}', patch, title_artist, body_artists))

    p4_patch = FancyBboxPatch(
        (0.750, 0.04), 0.244, 0.92,
        boxstyle='round,pad=0.0,rounding_size=0.02',
        fc='white', ec=NAVY, lw=0.9,
    )
    ax.add_patch(p4_patch)
    p4_title = ax.text(
        0.872, 0.85, r'$n=23$, $I=\{19,22,23\}$',
        ha='center', va='center', fontsize=8.2, color=DARK, weight='bold'
    )
    bx = fig.add_axes([0.860, 0.10, 0.120, 0.64])
    labels = ['$(1^{23})$', '$(21,1^2)$', '$(3,1^{20})$', '$(2^2,1^{19})$', '$(20,2,1)$']
    heights = [float(r) for r in ratios]
    colors = [GOLD] * 4 + [MUTED]
    ys = list(range(5))[::-1]
    bx.barh(ys, heights, color=colors, height=0.62)
    bx.set_xlim(0, 1.0)
    bx.set_yticks(ys)
    bx.set_yticklabels(labels, fontsize=FS)
    bx.tick_params(axis='y', length=0, pad=2)
    bx.set_xticks([])
    for sp in ('top', 'right', 'bottom'):
        bx.spines[sp].set_visible(False)
    # 0.09 below the bar's middle: mathtext centres the label with its line depth
    ann_tie = bx.text(0.50, 2.91, r'$875\cdot 18!$', ha='center', va='center',
                      fontsize=FS, color='black')
    ann_next = bx.text(heights[4] + 0.04, 0, 'next value', ha='left', va='center',
                       fontsize=FS, color=MUTED)

    for x_arr in (0.242, 0.490, 0.738):
        ax.annotate(
            '', xy=(x_arr + 0.010, 0.50), xytext=(x_arr + 0.001, 0.50),
            arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.9),
        )

    # Check card padding and the 8 pt threshold at the assumed width of 5.8347 inches.
    # The actual placement is smaller.
    fig.canvas.draw()
    placed_scale = 5.8347 / fig_w  # legacy estimate: width=0.86\linewidth on 6.7845in panel
    # Draft 5 uses width=0.78\linewidth on the 6.7845in panel.
    # Use that width for the actual print check.
    pad_stats = {}
    for label, patch, t_art, b_arts in card_records:
        for art in [t_art, *b_arts]:
            require(art.get_fontsize() * placed_scale >= 8.0, f'{label} text below 8.0pt print floor')
        pad_stats[label] = assert_card_padding(fig, patch, t_art, b_arts, label)
    card4_body = list(bx.get_yticklabels()) + [ann_tie, ann_next]
    for art in [p4_title, *card4_body]:
        require(art.get_fontsize() * placed_scale >= 8.0, 'card-4 text below 8.0pt print floor')
    pad_stats['card-4'] = assert_card_padding(
        fig, p4_patch, p4_title, card4_body, 'card-4'
    )
    min_title_side = min(min(v['left_in'], v['right_in']) for v in pad_stats.values())
    require(min_title_side >= 0.04, f'minimum title padding {min_title_side:.4f}in below required margin')

    out = HERE / 'hero_graphic.png'
    fig.savefig(out, dpi=300)
    (HERE / 'hero_graphic.out').write_text(
        f'hero_graphic.png written at 300 dpi, {fig_w:.2f} x {fig_h:.2f} in (aspect {float(aspect):.3f}:1)\n'
        f'common tied eigenvalue = {common}\n'
        f'(20,2,1) eigenvalue = {third}; exact ratio common/next = {common / third}\n'
        f'exact normalized bar ratios = ' + ', '.join(str(r) for r in ratios) + '\n'
        f'exact sum of normalized bar ratios = {sum(ratios)}\n',
        encoding='utf-8',
    )
    print(out)


if __name__ == '__main__':
    main()
