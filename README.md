# Li–Xia–Zhou (JCTA 2024) Cayley Spectral Conjectures (`cayley-graphs-second-eigenvalue`)

Lean 4.35 + Mathlib formalization resolving Conjecture 4.1 (proved for every odd $n \ge 7$) and refuting strict Conjecture 6.1 (counterexample at $n = 23, I = \{19, 22, 23\}$, exact tie criterion $S(O) = \sum_{k \in O} (2n-k-3)/(n-k)! = 1$, uniqueness for odd $n \le 23$, and infinite family $n = a! - a + 3$ for even $a \ge 4$) of Li, Xia, and Zhou (*J. Combin. Theory Ser. A* 206 (2024) 105885, arXiv:2302.04022v1), packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/cayley-graphs-second-eigenvalue
- **Repository:** https://github.com/mathdiscoveries/cayley-graphs-second-eigenvalue
- **License:** Apache-2.0

## Coverage & Trust Boundary

- **Companion paper claim share:** Main results: 8 of 9 in Lean (89%) + 1 by exact certificate (`spectrum23.py` verifying all 1,255 partitions of 23 via Murnaghan–Nakayama). Abstract claims: 7 of 8 in Lean (88%) + 1 by exact certificate.
- **Lean kernel surface:** All 23 compared theorems in `Challenge.lean` / `Solution.lean` (`comparator.json`, 19 definitions + 23 theorems) and all 83 public declarations in `CayleyGraphsSecondEigenvalue/Verify.lean` build with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Scope boundary:** Eigenvalues are defined directly by the Frobenius sum over $k \in I$ using the normalized character formulas of Li, Xia, and Zhou Table 2 and Lemma 2.3 (arXiv:2302.04022v1). Representation theory of $S_n$, the four-candidate spectral reductions (Theorems 4.6(c) and 6.3(b)), and the full 1,255-partition spectrum check at $n = 23$ lie outside the Lean kernel.

## Build and Check

```bash
lake build
lake env lean CayleyGraphsSecondEigenvalue/Verify.lean
```

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
