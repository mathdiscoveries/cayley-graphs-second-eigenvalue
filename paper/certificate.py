#!/usr/bin/env python3
"""Exact checks of finite data stated in `lean/CayleyGraphsSecondEigenvalue/`
(zero floats, standard library only).

Reads `Spectrum.lean`, `Supplement.lean`, and `Sanity.lean` as text and takes
from them the parameters and values it needs: the range of `table1_window`;
the order, cycle lengths, partition count, eigenvalues, partitions, degrees,
multiplicity and ratio in `spectrum23_certificate`, `tied23`, `tied23_facts`
and `eig_third`; four small ground and mutant theorems; the values in
`familyN_values` and the power in `admissible61_23_count`. It recomputes them
over `int` and `fractions.Fraction`. It does not compare the Lean theorems
clause by clause: identities such as the sum of the squared degrees are checked
in their standard form.

Of `Sanity.lean` it checks the relations that match the one-line pattern in
`verify_supplement_and_sanity` and whose two sides `eval_sanity_expr` can
evaluate, and it skips the others. The text summary gives their number in its
last line, the JSON output as `sanity_relations_verified`.

Every CLI option carries a single-letter form (`-l`, `-o`, `-j`, `-q`, `-h`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import factorial
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
def _resolve_lean_dir() -> Path:
    for cand in (
        HERE / 'lean' / 'CayleyGraphsSecondEigenvalue',
        HERE.parents[2] / 'lean' / 'CayleyGraphsSecondEigenvalue',
        HERE.parents[2] / 'findings' / 'cayley-graphs-second-eigenvalue'
        / 'lean' / 'CayleyGraphsSecondEigenvalue',
    ):
        if cand.is_dir():
            return cand
    return (
        HERE.parents[2] / 'findings' / 'cayley-graphs-second-eigenvalue'
        / 'lean' / 'CayleyGraphsSecondEigenvalue'
    )


DEFAULT_LEAN_DIR = _resolve_lean_dir()


# ------------------------------ independent exact combinatorics & characters

def require(cond: object, msg: object = 'certificate verification failed') -> None:
    if not cond:
        raise AssertionError(msg)


def partitions(n: int, cap: int | None = None):
    require(n >= 0, n)
    if cap is None:
        cap = n
    if n == 0:
        yield ()
        return
    for head in range(1, min(n, cap) + 1):
        for tail in partitions(n - head, head):
            yield (head,) + tail


@lru_cache(maxsize=None)
def hook_prod_and_dim(shape: tuple[int, ...]) -> tuple[int, int]:
    require(all(x > 0 for x in shape), shape)
    require(all(shape[i] >= shape[i + 1] for i in range(len(shape) - 1)), shape)
    n = sum(shape)
    conj = [sum(1 for r in shape if r > j) for j in range(shape[0])] if shape else []
    hprod = 1
    for i, row in enumerate(shape):
        for j in range(row):
            hook = (row - j) + (conj[j] - i) - 1
            require(hook >= 1, hook)
            hprod *= hook
    deg, rem = divmod(factorial(n), hprod)
    require(rem == 0, rem)
    return hprod, deg


@lru_cache(maxsize=None)
def mn_cycle(shape: tuple[int, ...], k: int) -> int:
    require(k >= 1 and sum(shape) >= k, (shape, k))
    r = len(shape)
    beta = [shape[i] + (r - 1 - i) for i in range(r)]
    bset = set(beta)
    total = 0
    for x in beta:
        if x >= k and (x - k) not in bset:
            height = sum(1 for y in beta if x - k < y < x)
            nb = sorted((bset - {x}) | {x - k}, reverse=True)
            rem_shape = tuple(
                nb[i] - (len(nb) - 1 - i)
                for i in range(len(nb))
                if nb[i] - (len(nb) - 1 - i) > 0
            )
            sub_dim = hook_prod_and_dim(rem_shape)[1] if rem_shape else 1
            total += (1 if height % 2 == 0 else -1) * sub_dim
    return total


def mn_chi(shape: tuple[int, ...], k: int) -> Fraction:
    return Fraction(mn_cycle(shape, k), hook_prod_and_dim(shape)[1])


def cycle_class_card(n: int, k: int) -> Fraction:
    require(1 <= k <= n, (n, k))
    num = 1
    for j in range(k):
        num *= n - j
    return Fraction(num, k)


def closed_chi(tag: str, n: int, k: int) -> Fraction:
    j = Fraction(n - k)
    nf = Fraction(n)
    sgn = Fraction(-1 if k % 2 == 0 else 1)
    if tag == 'chiSgn':
        return sgn
    if tag == 'chiB':
        return (j - 1) / (nf - 1)
    if tag == 'chiT':
        return (j * (j - 3) + (2 if k == 2 else 0)) / (nf * (nf - 3))
    if tag == 'chiTc':
        return sgn * closed_chi('chiT', n, k)
    if tag == 'chiH':
        return ((j - 1) * (j - 2) - (2 if k == 2 else 0)) / ((nf - 1) * (nf - 2))
    if tag == 'chiHc':
        return sgn * closed_chi('chiH', n, k)
    if tag == 'chiA':
        return (j * (j - 2) * (j - 4) - (3 if k == 3 else 0)) / (
            nf * (nf - 2) * (nf - 4)
        )
    raise ValueError(f'unknown character tag: {tag}')


def cayley_eig_closed(tag: str, n: int, ks: tuple[int, ...]) -> Fraction:
    return sum((cycle_class_card(n, k) * closed_chi(tag, n, k) for k in ks), Fraction(0))


def cayley_eig_mn(shape: tuple[int, ...], n: int, ks: tuple[int, ...]) -> Fraction:
    return sum((cycle_class_card(n, k) * mn_chi(shape, k) for k in ks), Fraction(0))


# ---------------------------------------------------- Lean expression parsers

def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if src[i:i + 2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0 and src[i:i + 2] == '--':
            while i < n and src[i] != '\n':
                i += 1
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return ''.join(out)


def extract_decl_block(clean_src: str, kind: str, name: str) -> str:
    pat = re.compile(
        rf'^\s*{kind}\s+{re.escape(name)}\b(.*?)(?=^\s*(?:(?:private|protected)\s+)?(?:def|theorem|lemma|end)\b|\Z)',
        re.MULTILINE | re.DOTALL,
    )
    m = pat.search(clean_src)
    if not m:
        raise RuntimeError(f'missing {kind} {name} in Lean source')
    return m.group(0)


def parse_lean_nat_list(expr: str) -> tuple[int, ...]:
    expr = expr.strip()
    m_rep = re.fullmatch(r'List\.replicate\s+(\d+)\s+(\d+)', expr)
    if m_rep:
        return (int(m_rep.group(2)),) * int(m_rep.group(1))
    if '::' in expr:
        head, tail = expr.split('::', 1)
        return (int(head.strip()),) + parse_lean_nat_list(tail)
    if expr.startswith('[') and expr.endswith(']'):
        inner = expr[1:-1].strip()
        if not inner:
            return ()
        return tuple(int(x.strip()) for x in inner.split(','))
    raise ValueError(f'cannot parse Lean list expression: {expr!r}')


def split_top_level_commas(inner: str) -> list[str]:
    parts, cur, depth = [], [], 0
    for ch in inner:
        if ch in '([':
            depth += 1
            cur.append(ch)
        elif ch in ')]':
            depth -= 1
            cur.append(ch)
        elif ch == ',' and depth == 0:
            parts.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append(''.join(cur).strip())
    return parts


def parse_lean_rat_rhs(rhs: str) -> Fraction:
    rhs = rhs.strip()
    m_fac = re.fullmatch(r'(\d+)\s*\*\s*\(Nat\.factorial\s+(\d+)\s*:\s*ℚ\)', rhs)
    if m_fac:
        return Fraction(int(m_fac.group(1)) * factorial(int(m_fac.group(2))))
    m_frac = re.fullmatch(r'(-?\d+)\s*/\s*(\d+)', rhs)
    if m_frac:
        return Fraction(int(m_frac.group(1)), int(m_frac.group(2)))
    m_int = re.fullmatch(r'-?\d+', rhs)
    if m_int:
        return Fraction(int(rhs))
    raise ValueError(f'cannot parse Lean rational literal: {rhs!r}')


# ------------------------------------------------------ module verifiers

def verify_spectrum_lean(lean_dir: Path) -> dict:
    raw = (lean_dir / 'Spectrum.lean').read_text(encoding='utf-8')
    src = strip_lean_comments(raw)

    # 1. Parse `tied23` witness list directly from Spectrum.lean.
    tied_blk = extract_decl_block(src, 'def', 'tied23')
    m_list = re.search(r':=\s*\[(.*)\]\s*$', tied_blk, re.DOTALL)
    require(m_list, 'cannot parse tied23 list body')
    tied23 = [parse_lean_nat_list(item) for item in split_top_level_commas(m_list.group(1))]

    # 2. Parse `table1_window` bounds and verify every (n, k) against MN.
    t1_blk = extract_decl_block(src, 'theorem', 'table1_window')
    m_win = re.search(r'(\d+)\s*≤\s*n\s*→\s*n\s*≤\s*(\d+).*?(\d+)\s*≤\s*k', t1_blk, re.DOTALL)
    require(m_win, 'cannot parse table1_window range')
    n_lo, n_hi, k_lo = map(int, m_win.groups())
    t1_pairs = 0
    for n in range(n_lo, n_hi + 1, 2):
        shapes = {
            'chiB': (n - 1, 1),
            'chiA': (n - 3, 2, 1),
            'chiT': (n - 2, 2),
            'chiH': (n - 2, 1, 1),
            'chiSgn': (1,) * n,
            'chiTc': (2, 2) + (1,) * (n - 4),
            'chiHc': (3,) + (1,) * (n - 3),
        }
        for k in range(k_lo, n + 1):
            for tag, sh in shapes.items():
                require(closed_chi(tag, n, k) == mn_chi(sh, k), (tag, n, k))
            t1_pairs += 1

    # 3. Parse `spectrum23_certificate`, `tied23_facts`, and `eig_third`.
    cert_blk = extract_decl_block(src, 'theorem', 'spectrum23_certificate')
    n_order = int(re.search(r'parts\s+(\d+)', cert_blk).group(1))
    ks = tuple(
        int(x.strip())
        for x in re.search(r'\{([\d,\s]+)\}', cert_blk).group(1).split(',')
    )
    want_len = int(re.search(r'\.length\s*=\s*(\d+)', cert_blk).group(1))
    want_top_part = parse_lean_nat_list(
        re.search(r'cayleyEig\s*\(mnChi\s*(\[[^\]]+\])\)', cert_blk).group(1)
    )
    want_top_val = Fraction(
        int(re.search(r'cayleyEig\s*\(mnChi\s*\[[^\]]+\]\)\s*\d+\s*\{[^}]+\}\s*=\s*(\d+)', cert_blk).group(1))
    )
    m_sec = re.search(r'≤\s*(\d+\s*\*\s*\(Nat\.factorial\s+\d+\s*:\s*ℚ\))', cert_blk)
    want_second_val = parse_lean_rat_rhs(m_sec.group(1))
    want_mult = int(re.search(r'dim\s+p\s*\^\s*2\)\.sum\s*=\s*(\d+)', cert_blk).group(1))
    m_third = re.search(r'≤\s*(\d+)\s*∧.*?=\s*\1\s*↔\s*p\s*=\s*(\[[^\]]+\])', cert_blk, re.DOTALL)
    want_third_val = Fraction(int(m_third.group(1)))
    want_third_part = parse_lean_nat_list(m_third.group(2))

    facts_blk = extract_decl_block(src, 'theorem', 'tied23_facts')
    want_dims = list(
        parse_lean_nat_list(re.search(r'tied23\.map\s+dim\s*=\s*(\[[^\]]+\])', facts_blk).group(1))
    )
    third_blk = extract_decl_block(src, 'theorem', 'eig_third')
    m_ratio = re.search(r'/\s*\d+\s*=\s*(\d+\s*/\s*\d+)', third_blk)
    want_ratio = parse_lean_rat_rhs(m_ratio.group(1))

    # Independently enumerate all partitions of n_order in strict lex order.
    plist = list(partitions(n_order))
    require(len(plist) == want_len, (len(plist), want_len))
    require(all(plist[i] < plist[i + 1] for i in range(len(plist) - 1)), 'non-lex partition list')
    sq_sum = 0
    eigs: dict[tuple[int, ...], Fraction] = {}
    for p in plist:
        hp, d = hook_prod_and_dim(p)
        require(hp * d == factorial(n_order), p)
        sq_sum += d * d
        eigs[p] = cayley_eig_mn(p, n_order, ks)
    require(sq_sum == factorial(n_order), sq_sum)

    deg = sum((cycle_class_card(n_order, k) for k in ks), Fraction(0))
    require(eigs[want_top_part] == want_top_val == deg, (eigs[want_top_part], want_top_val, deg))
    non_top = [p for p in plist if p != want_top_part]
    require(all(eigs[p] < want_top_val for p in non_top), 'non-top >= top')
    require(all(eigs[p] <= want_second_val for p in non_top), 'non-top > second')
    attainers_second = [p for p in plist if eigs[p] == want_second_val]
    require(sorted(attainers_second) == sorted(tied23), attainers_second)
    actual_dims = [hook_prod_and_dim(p)[1] for p in tied23]
    require(actual_dims == want_dims, (actual_dims, want_dims))
    require(sum(d * d for d in actual_dims) == want_mult, want_mult)

    below_tie = [p for p in non_top if p not in set(tied23)]
    require(all(eigs[p] <= want_third_val for p in below_tie), 'below_tie > third')
    attainers_third = [p for p in below_tie if eigs[p] == want_third_val]
    require(attainers_third == [want_third_part], attainers_third)
    require(want_second_val / want_third_val == want_ratio, want_ratio)

    # Cross-check closed forms at the four tied partitions.
    for p, tag in zip(tied23, ('chiSgn', 'chiH', 'chiHc', 'chiTc')):
        require(eigs[p] == cayley_eig_closed(tag, n_order, ks), (p, tag))

    # 4. Parse and verify ground-truth and mutant theorems in Spectrum.lean.
    pg_blk = extract_decl_block(src, 'theorem', 'parts_ground')
    m_pg = re.search(r'parts\s+(\d+)\s*=\s*\[(.*)\]\s*:=', pg_blk, re.DOTALL)
    n_pg = int(m_pg.group(1))
    want_p5 = [parse_lean_nat_list(x) for x in split_top_level_commas(m_pg.group(2))]
    require(list(partitions(n_pg)) == want_p5, want_p5)

    dg_blk = extract_decl_block(src, 'theorem', 'dim_ground')
    for m in re.finditer(r'dim\s*(\[[^\]]+\])\s*=\s*(\d+)', dg_blk):
        require(hook_prod_and_dim(parse_lean_nat_list(m.group(1)))[1] == int(m.group(2)), m.group(0))

    mg_blk = extract_decl_block(src, 'theorem', 'mnCycle_ground')
    for m in re.finditer(
        r'\(List\.range\s+(\d+)\)\.map\s*\(fun\s+k\s*=>\s*mnCycle\s*(\[[^\]]+\])\s*\(k\s*\+\s*1\)\)\s*=\s*(\[[^\]]+\])',
        mg_blk,
        re.DOTALL,
    ):
        rng = int(m.group(1))
        sh = parse_lean_nat_list(m.group(2))
        want_vec = [int(x.strip()) for x in m.group(3)[1:-1].split(',')]
        require([mn_cycle(sh, k + 1) for k in range(rng)] == want_vec, (sh, want_vec))

    mm_blk = extract_decl_block(src, 'theorem', 'mnCycle_mutant')
    m_mut = re.search(r'mnCycle\s*(\[[^\]]+\])\s*(\d+)\s*≠\s*(-?\d+)', mm_blk)
    require(mn_cycle(parse_lean_nat_list(m_mut.group(1)), int(m_mut.group(2))) != int(m_mut.group(3)), m_mut.group(0))

    return {
        'table1_window_range': [n_lo, n_hi],
        'table1_pairs_verified': t1_pairs,
        'spectrum_order': n_order,
        'spectrum_cycles': list(ks),
        'partitions_verified': len(plist),
        'tied_partitions_count': len(tied23),
        'multiplicity_second': want_mult,
        'ground_theorems_verified': 4,
    }


def verify_supplement_and_sanity(lean_dir: Path) -> dict:
    sup_src = strip_lean_comments((lean_dir / 'Supplement.lean').read_text(encoding='utf-8'))
    san_src = strip_lean_comments((lean_dir / 'Sanity.lean').read_text(encoding='utf-8'))

    # Supplement: familyN_values and admissible61_23_count.
    fv_blk = extract_decl_block(sup_src, 'theorem', 'familyN_values')
    fam_checked = 0
    for m in re.finditer(r'familyN\s+(\d+)\s*=\s*(\d+)', fv_blk):
        a, val = int(m.group(1)), int(m.group(2))
        require(factorial(a) - a + 3 == val, (a, val))
        fam_checked += 1
    require(fam_checked > 0, 'no familyN_values parsed')

    ac_blk = extract_decl_block(sup_src, 'theorem', 'admissible61_23_count')
    m_pow = re.search(r'\((\d+)\s*:\s*ℕ\)\s*\^\s*(\d+)\s*=\s*(\d+)', ac_blk)
    require(int(m_pow.group(1)) ** int(m_pow.group(2)) == int(m_pow.group(3)), m_pow.groups())

    # Sanity: relations that match this pattern and whose two sides
    # eval_sanity_expr can evaluate; the others are skipped.
    sanity_checked = 0
    for m in re.finditer(
        r'theorem\s+(\w+)\s*:\s*([^\n:=]+?)\s*(=|≠|<)\s*([^\n:=]+?)\s*:=',
        san_src,
    ):
        _, lhs, op, rhs = m.groups()
        lhs, rhs = lhs.strip(), rhs.strip()
        val_l = eval_sanity_expr(lhs)
        val_r = eval_sanity_expr(rhs)
        if val_l is None or val_r is None:
            continue
        if op == '=':
            require(val_l == val_r, (lhs, val_l, val_r))
        elif op == '≠':
            require(val_l != val_r, (lhs, val_l, val_r))
        elif op == '<':
            require(val_l < val_r, (lhs, val_l, val_r))
        sanity_checked += 1
    require(sanity_checked >= 30, sanity_checked)
    return {
        'supplement_family_values_verified': fam_checked,
        'sanity_relations_verified': sanity_checked,
    }


def eval_sanity_expr(expr: str) -> Fraction | None:
    expr = expr.strip()
    try:
        return parse_lean_rat_rhs(expr)
    except ValueError:
        pass
    m = re.fullmatch(r'cycleClassCard\s+(\d+)\s+(\d+)', expr)
    if m:
        return cycle_class_card(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r'(chi(?:Sgn|B|T|Tc|H|Hc|A))\s+(\d+)\s+(\d+)', expr)
    if m:
        return closed_chi(m.group(1), int(m.group(2)), int(m.group(3)))
    m = re.fullmatch(r'cayleyEig\s+\(fun\s+_\s+_\s*=>\s*1\)\s+(\d+)\s+\{([\d,\s]+)\}', expr)
    if m:
        n = int(m.group(1))
        ks = tuple(int(x.strip()) for x in m.group(2).split(','))
        return sum((cycle_class_card(n, k) for k in ks), Fraction(0))
    m = re.fullmatch(r'cayleyEig\s+(chi(?:Sgn|B|T|Tc|H|Hc|A))\s+(\d+)\s+\{([\d,\s]+)\}', expr)
    if m:
        ks = tuple(int(x.strip()) for x in m.group(3).split(','))
        return cayley_eig_closed(m.group(1), int(m.group(2)), ks)
    m = re.fullmatch(r'tau41\s+(\d+)', expr)
    if m:
        n = Fraction(int(m.group(1)))
        return (2 * n - 5) * (n - 5) / (3 * (n - 3))
    m = re.fullmatch(r'F41\s+(\d+)\s+(\d+)', expr)
    if m:
        n, k = int(m.group(1)), int(m.group(2))
        tau = eval_sanity_expr(f'tau41 {n}')
        require(tau is not None, (n, k))
        return (
            tau * closed_chi('chiB', n, k)
            - (tau + 1) * closed_chi('chiA', n, k)
            + closed_chi('chiTc', n, k)
        )
    m = re.fullmatch(r'max61\s+(\d+)\s+\{([\d,\s]+)\}', expr)
    if m:
        n = int(m.group(1))
        ks = tuple(int(x.strip()) for x in m.group(2).split(','))
        return max(
            cayley_eig_closed('chiSgn', n, ks),
            cayley_eig_closed('chiH', n, ks),
            cayley_eig_closed('chiTc', n, ks),
        )
    m = re.fullmatch(r'tieTerm\s+(\d+)\s+(\d+)', expr)
    if m:
        n, k = int(m.group(1)), int(m.group(2))
        return Fraction(2 * n - k - 3, factorial(n - k))
    m = re.fullmatch(r'tieSum\s+(\d+)\s+\{([\d,\s]+)\}', expr)
    if m:
        n = int(m.group(1))
        ks = [int(x.strip()) for x in m.group(2).split(',')]
        return sum((Fraction(2 * n - k - 3, factorial(n - k)) for k in ks), Fraction(0))
    m = re.fullmatch(r'V61\s+(\d+)\s+\{([\d,\s]+)\}', expr)
    if m:
        n = int(m.group(1))
        ks = [int(x.strip()) for x in m.group(2).split(',')]
        odd_s = sum(
            (Fraction(2 * n - k - 3, factorial(n - k)) for k in ks if k % 2 == 1 and 3 <= k <= n - 2),
            Fraction(0),
        )
        even_s = sum(
            (Fraction(2 * n - k - 3, factorial(n - k)) for k in ks if k % 2 == 0 and 4 <= k <= n - 3),
            Fraction(0),
        )
        return Fraction(factorial(n - 4)) * (1 - odd_s + even_s)
    m = re.fullmatch(r'P61\s+(\d+)\s+\{([\d,\s]+)\}', expr)
    if m:
        n = int(m.group(1))
        ks = [int(x.strip()) for x in m.group(2).split(',')]
        return sum(
            (cycle_class_card(n, k) * closed_chi('chiH', n, k) for k in ks if k % 2 == 0 and 2 <= k <= n - 3),
            Fraction(0),
        )
    m = re.fullmatch(r'familyN\s+(\d+)', expr)
    if m:
        a = int(m.group(1))
        return Fraction(factorial(a) - a + 3)
    return None


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description='Repeat finite checks of the Lean 4 certificates and sanity relations directly from .lean sources.'
    )
    p.add_argument(
        '-l', '--lean-dir',
        type=Path,
        default=DEFAULT_LEAN_DIR,
        help='Directory containing Spectrum.lean, Supplement.lean, and Sanity.lean.',
    )
    p.add_argument(
        '-o', '--out',
        type=Path,
        default=None,
        help='Optional path to write verification summary.',
    )
    p.add_argument(
        '-j', '--json',
        action='store_true',
        help='Emit machine-readable JSON output.',
    )
    p.add_argument(
        '-q', '--quiet',
        action='store_true',
        help='Suppress human-readable status lines.',
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    spec_res = verify_spectrum_lean(args.lean_dir)
    sup_res = verify_supplement_and_sanity(args.lean_dir)
    report = {
        'status': 'PASS',
        'lean_module': args.lean_dir.name,
        **spec_res,
        **sup_res,
    }
    if args.json:
        text = json.dumps(report, indent=2) + '\n'
    else:
        text = (
            f"certificate.py: PASS ({report['lean_module']})\n"
            f"  Spectrum.table1_window: {report['table1_pairs_verified']} (n, k) character tuples matched across odd n in {report['table1_window_range']}\n"
            f"  Spectrum.spectrum23_certificate: {report['partitions_verified']} partitions of {report['spectrum_order']} at I = {report['spectrum_cycles']} verified (4-way tie, multiplicity {report['multiplicity_second']})\n"
            f"  Spectrum ground/mutant checks: {report['ground_theorems_verified']} theorems verified\n"
            f"  Supplement.familyN_values: {report['supplement_family_values_verified']} orders + admissible count verified\n"
            f"  Sanity.lean closed relations: {report['sanity_relations_verified']} verified\n"
        )
    if args.out is not None:
        args.out.write_text(text, encoding='utf-8')
    if not args.quiet:
        sys.stdout.write(text)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
