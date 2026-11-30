# Li–Xia–Zhou (JCTA 2024) Cayley Spectral Conjectures (`cayley-graphs-second-eigenvalue`)

Lean 4.35 + Mathlib formalization resolving Conjecture 4.1 (proved for every odd $n \ge 7$) and refuting strict Conjecture 6.1 (counterexample at $n = 23, I = \{19, 22, 23\}$, exact tie criterion $S(O) = \sum_{k \in O} (2n-k-3)/(n-k)! = 1$, uniqueness among all $2^{20} = 1{,}048{,}576$ admissible sets at $n = 23$, infinite factorial family $n_a = a! - a + 3$ for even $a \ge 4$, and pure-kernel Murnaghan–Nakayama verification over all 1,255 partitions of 23) of Li, Xia, and Zhou (*J. Combin. Theory Ser. A* 206 (2024) 105885, arXiv:2302.04022v1), packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/cayley-graphs-second-eigenvalue
- **Repository:** https://github.com/mathdiscoveries/cayley-graphs-second-eigenvalue
- **License:** Apache-2.0

## Coverage & Trust Boundary

- **Companion paper claim share:** Main results: **9 of 9 in Lean (100%)**; abstract claims: **8 of 8 in Lean (100%)**; all 17 numbered claims proved in Lean. All 9 main results and all 8 supporting results of the companion version 4 paper are compared directly in `Challenge.lean` / `Solution.lean` / `comparator.json`.
- **Lean kernel surface:** All **28 compared theorems over 34 compared definitions** in `Challenge.lean` / `Solution.lean` (`comparator.json`) and all **228/228 public declarations** in `CayleyGraphsSecondEigenvalue/VerifyDraft4.lean` across eight library modules (`Basic`, `Supplement`, `Spectrum`, `CauchyFrobenius`, `CayleySpectrum`, `SymmetricGroupCharacters`, `MaxLeanProp9`, `PaperMaxLean`) build with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Unconditional Proposition 9 (`paper_proposition_9`):** Proved directly on Mathlib's `SimpleGraph.mulCayley` for $\mathrm{Cay}(S_{23}, C(23, \{19, 22, 23\}))$ on `Equiv.Perm (Fin 23)` and its real and complex adjacency matrices via formalized Maschke, Wedderburn–Artin, Frobenius character, hook-length, and Murnaghan–Nakayama ($k$-cycle) theorems.
- **Scope boundary for general $n$:** General-$n$ theorems (Theorems 1–7, Corollary 8) are proved on rational Frobenius sums `cayleyEig` using the normalized character formulas of Li, Xia, and Zhou Table 2 and Lemma 2.3 (arXiv:2302.04022v1). `Spectrum.table1_window` and `MaxLeanProp9.table1_irreducible_characters_window` verify all seven closed forms as true normalized irreducible characters of $S_n$ for odd $7 \le n \le 25$; for $n > 25$, Table 2 and Lemma 2.3 of Li, Xia, and Zhou remain external input, and the four-candidate reduction Theorem 6.3(b) (and background Theorem 4.6(c)) remains outside Lean.

## Build and Check

```bash
lake build
lake env lean CayleyGraphsSecondEigenvalue/VerifyDraft4.lean
lake env lean CayleyGraphsSecondEigenvalue/Sanity.lean
```

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
