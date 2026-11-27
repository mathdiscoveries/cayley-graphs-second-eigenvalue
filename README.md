# Li–Xia–Zhou (JCTA 2024) Cayley Spectral Conjectures (`cayley-graphs-second-eigenvalue`)

Lean 4.35 + Mathlib formalization resolving Conjecture 4.1 (proved for every odd $n \ge 7$) and refuting strict Conjecture 6.1 (counterexample at $n = 23, I = \{19, 22, 23\}$, exact tie criterion $S(O) = \sum_{k \in O} (2n-k-3)/(n-k)! = 1$, uniqueness among all $2^{20} = 1{,}048{,}576$ admissible sets at $n = 23$, infinite factorial family $n_a = a! - a + 3$ for even $a \ge 4$, and pure-kernel Murnaghan–Nakayama verification over all 1,255 partitions of 23) of Li, Xia, and Zhou (*J. Combin. Theory Ser. A* 206 (2024) 105885, arXiv:2302.04022v1), packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/cayley-graphs-second-eigenvalue
- **Repository:** https://github.com/mathdiscoveries/cayley-graphs-second-eigenvalue
- **License:** Apache-2.0

## Coverage & Trust Boundary

- **Companion paper claim share:** Main results: 8 of 9 in Lean (89%) + 1 by written proof (Proposition 9, whose finite 1,255-partition Murnaghan–Nakayama computation is checked in Lean by `Spectrum.spectrum23_certificate` while textbook $S_n$ representation theory stays external). Abstract claims: 7 of 8 in Lean (88%) + 1 by written proof. All 8 Lean-proved main results and all 8 Lean-proved supporting results of the companion paper are compared directly in `Challenge.lean` / `Solution.lean` / `comparator.json`.
- **Lean kernel surface:** All 27 compared theorems over 30 compared definitions in `Challenge.lean` / `Solution.lean` (`comparator.json`) and all 116 public declarations in `CayleyGraphsSecondEigenvalue/Verify.lean` across `Basic.lean`, `Supplement.lean`, and `Spectrum.lean` build with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Specification correspondence:** `Challenge.lean` is the public copy of the companion paper's frozen `CayleyGraphsSecondEigenvalue/Spec.lean`: its 23 theorems and 19 definitions are verbatim up to namespace, extended with 2 `Supplement` theorems, 2 `Spectrum` theorems, and 11 `Spectrum` definitions (27 compared theorems and 30 definitions total). `Spec.lean` itself, which holds `sorry` stubs, is not shipped in this repository; `CayleyGraphsSecondEigenvalue/Sanity.lean` imports `CayleyGraphsSecondEigenvalue.Basic` rather than `Spec`.
- **Scope boundary:** Eigenvalues are defined directly by the Frobenius sum over $k \in I$ using the normalized character formulas of Li, Xia, and Zhou Table 2 and Lemma 2.3 (arXiv:2302.04022v1). `Spectrum.lean` checks those closed forms against the Murnaghan–Nakayama rule for odd $7 \le n \le 25$ (`table1_window`) and checks the 1,255-partition Murnaghan–Nakayama spectrum at $n = 23, I = \{19, 22, 23\}$ in the kernel via `decide +kernel` (`spectrum23_certificate`). General $S_n$ representation theory (Specht modules, the hook length formula, the Murnaghan–Nakayama rule, the Frobenius eigenvalue formula) and the external four-candidate reduction Theorem 6.3(b) of Li, Xia, and Zhou lie outside the Lean kernel.

## Build and Check

```bash
lake build
lake env lean CayleyGraphsSecondEigenvalue/Verify.lean
lake env lean CayleyGraphsSecondEigenvalue/Sanity.lean
```

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
