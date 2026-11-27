/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI research agents built and directed by Tyler B. Hughes.
-/
module

public import CayleyGraphsSecondEigenvalue.Basic
import Mathlib.Tactic

/-!
# The Murnaghan–Nakayama certificate, checked by the kernel

Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI research agents built and directed by Tyler B. Hughes.

This module moves two finite computations of the paper into the Lean kernel. Each of
its theorems is proved by `decide +kernel`, so the kernel itself evaluates the
combinatorics; no `native_decide` and no compiled code is trusted.

* `table1_window`: the closed forms `chiSgn … chiA` of the frozen specification (Table 2
  and Lemma 2.3 of Li, Xia and Zhou) agree with the Murnaghan–Nakayama value
  `mnChi`, for every odd `n` with `7 ≤ n ≤ 25` and every `2 ≤ k ≤ n`.
* `spectrum23_certificate`: over the list `parts 23` of the 1255 partitions of `23`, the
  Murnaghan–Nakayama eigenvalues `cayleyEig (mnChi p) 23 {19, 22, 23}` have their largest
  value only at `(23)`, their second largest value `875 · 18!` exactly at the four tied
  partitions, and their third value only at `(20, 2, 1)`.

## What is defined here, and what stays outside Lean

* `parts n` lists the partitions of `n` as weakly decreasing lists of positive parts.
  `parts_valid`, `parts_nodup` and `parts_length` check the list at `n = 23`.
* `hookProd p` is the product of the hook lengths of `p`, and `dim p = |p|! / hookProd p`
  is the hook length formula for the degree `f^p`; `hook_exact` checks that the division
  is exact at `n = 23`.
* `mnCycle p k` is the Murnaghan–Nakayama rule at the cycle type `(k, 1^(n-k))`, written
  with beta-numbers: each removable rim hook of length `k` contributes
  `(-1)^height · f^(p minus the hook)`. `mnChi p _ k = mnCycle p k / dim p` is the
  normalized value.

That `dim p` is the degree of the irreducible character indexed by `p` (hook length
formula), that `mnCycle p k` is its value at a `k`-cycle (Murnaghan–Nakayama rule), that
the irreducible characters of `S_n` are indexed by the partitions of `n`, and that the
eigenvalues of the normal Cayley graph are the sums `cayleyEig` (Frobenius formula) are
standard theorems that this library does NOT formalize (Mathlib has no Specht modules,
hook length formula or Murnaghan–Nakayama rule). `dim_sq_sum` checks the consequence
`∑ (f^p)^2 = 23!`, which shows that the list misses no partition once those theorems are
granted.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.Spectrum

/-- Partitions of `n` into parts at most `m`, as weakly decreasing lists of positive
parts, listed in increasing lexicographic order; `fuel` must exceed `n`. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | fuel + 1, n, m =>
    if n = 0 then [[]]
    else (List.range (min n m)).flatMap fun i =>
      (partsAux fuel (n - (i + 1)) (i + 1)).map fun l => (i + 1) :: l

/-- All partitions of `n`. -/
def parts (n : ℕ) : List (List ℕ) :=
  partsAux (n + 1) n n

/-- The conjugate partition: its `j`-th part counts the parts of `l` larger than `j`. -/
def conjP (l : List ℕ) : List ℕ :=
  (List.range (l.headD 0)).map fun j => (l.filter fun x => j < x).length

/-- Product of the hook lengths `l_i - j + l'_j - i - 1` over the cells `(i, j)` of `l`
(rows and columns counted from `0`). -/
def hookProd (l : List ℕ) : ℕ :=
  ((List.range l.length).map fun i =>
    ((List.range (l.getD i 0)).map fun j =>
      (l.getD i 0 - j) + ((conjP l).getD j 0 - i) - 1).prod).prod

/-- Hook length formula: `f^l = |l|! / ∏ hooks`. -/
def dim (l : List ℕ) : ℕ :=
  (l.sum).factorial / hookProd l

/-- Beta-numbers `l_i + (r - 1 - i)` of a partition with `r` parts (strictly decreasing). -/
def beta (l : List ℕ) : List ℕ :=
  (List.range l.length).map fun i => l.getD i 0 + (l.length - 1 - i)

/-- The partition of a strictly decreasing list of beta-numbers (zero parts dropped). -/
def unbeta (b : List ℕ) : List ℕ :=
  ((List.range b.length).map fun i => b.getD i 0 - (b.length - 1 - i)).filter (· ≠ 0)

/-- Insert `x` into a strictly decreasing list, keeping it decreasing. -/
def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y < x then x :: y :: ys else y :: insertDesc x ys

/-- Murnaghan–Nakayama rule at the cycle type `(k, 1^(n-k))`, `1 ≤ k ≤ n = |l|`: a
beta-number `x ≥ k` with `x - k` free is a rim hook of length `k`; its height is the number
of beta-numbers strictly between `x - k` and `x`, and removing it leaves a partition of
`n - k`, on whose identity class the character is its degree `dim`. -/
def mnCycle (l : List ℕ) (k : ℕ) : ℤ :=
  let b := beta l
  (b.map fun x =>
    if k ≤ x ∧ x - k ∉ b then
      (if (b.filter fun y => x - k < y ∧ y < x).length % 2 = 0 then (1 : ℤ) else -1) *
        (dim (unbeta (insertDesc (x - k) (b.erase x))) : ℤ)
    else 0).sum

/-- Normalized Murnaghan–Nakayama value `χ_l(k-cycle) / f^l`, in the shape `ℕ → ℕ → ℚ` that
`cayleyEig` takes (its first argument, the order `n`, is not used). -/
def mnChi (l : List ℕ) : ℕ → ℕ → ℚ :=
  fun _ k => (mnCycle l k : ℚ) / (dim l : ℚ)

/-- The four partitions tied at `n = 23`, in the order `(1^23)`, `(21, 1^2)`, `(3, 1^20)`,
`(2^2, 1^19)`. -/
def tied23 : List (List ℕ) :=
  [List.replicate 23 1, [21, 1, 1], 3 :: List.replicate 20 1, 2 :: 2 :: List.replicate 19 1]

/-! ## Table 1 against the Murnaghan–Nakayama rule -/

/-- The seven closed forms of the specification equal the Murnaghan–Nakayama values of
`(n-1,1)`, `(n-3,2,1)`, `(n-2,2)`, `(n-2,1^2)`, `(1^n)`, `(2^2,1^(n-4))` and `(3,1^(n-3))`
at every `k`-cycle, `2 ≤ k ≤ n`, for every odd `n` from `7` to `25`. -/
theorem table1_window : ∀ n, 7 ≤ n → n ≤ 25 → Odd n → ∀ k, 2 ≤ k → k ≤ n →
    chiB n k = mnChi [n - 1, 1] n k ∧ chiA n k = mnChi [n - 3, 2, 1] n k ∧
      chiT n k = mnChi [n - 2, 2] n k ∧ chiH n k = mnChi [n - 2, 1, 1] n k ∧
      chiSgn n k = mnChi (List.replicate n 1) n k ∧
      chiTc n k = mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k ∧
      chiHc n k = mnChi (3 :: List.replicate (n - 3) 1) n k := by
  decide +kernel

/-- Non-vacuity of `table1_window`: its premises hold at `n = 7`, `k = 2`. -/
theorem table1_window_nonvacuous :
    ∃ (n : ℕ) (_ : 7 ≤ n) (_ : n ≤ 25) (_ : Odd n) (k : ℕ) (_ : 2 ≤ k) (_ : k ≤ n), True :=
  ⟨7, le_refl 7, by decide, by decide, 2, le_refl 2, by decide, trivial⟩

/-! ## The list of partitions of 23 -/

/-- Every entry of `parts 23` is a partition of `23`. -/
theorem parts_valid : ∀ p ∈ parts 23,
    p.sum = 23 ∧ (∀ x ∈ p, 0 < x) ∧ p.Pairwise (· ≥ ·) := by
  decide +kernel

/-- `parts 23` is strictly increasing in lexicographic order. -/
theorem parts_chain : (parts 23).IsChain (· < ·) := by
  decide +kernel

/-- `parts 23` has no repeated entry. -/
theorem parts_nodup : (parts 23).Nodup :=
  (List.isChain_iff_pairwise.mp parts_chain).imp ne_of_lt

/-- `parts 23` has `1255` entries. -/
theorem parts_length : (parts 23).length = 1255 := by
  decide +kernel

/-- The hook product divides `23!` exactly for every partition of `23`. -/
theorem hook_exact : ∀ p ∈ parts 23, hookProd p * dim p = Nat.factorial 23 := by
  decide +kernel

/-- The squared degrees sum to `23!`. -/
theorem dim_sq_sum : ((parts 23).map fun p => dim p ^ 2).sum = Nat.factorial 23 := by
  decide +kernel

/-! ## The spectrum of `Cay(S_23, C(23, {19, 22, 23}))` -/

/-- The trivial partition `(23)` gives the degree `w_19 + w_22 + w_23`. -/
theorem eig_top :
    cayleyEig (mnChi [23]) 23 {19, 22, 23} = 2355785416891146240000 ∧
      cycleClassCard 23 19 + cycleClassCard 23 22 + cycleClassCard 23 23 =
        2355785416891146240000 := by
  decide +kernel

/-- Every other partition gives a value below the degree. -/
theorem eig_lt_top : ∀ p ∈ parts 23, p ≠ [23] →
    cayleyEig (mnChi p) 23 {19, 22, 23} < 2355785416891146240000 := by
  decide +kernel

/-- Every partition other than `(23)` gives at most `875 · 18!`. -/
theorem eig_le_second : ∀ p ∈ parts 23, p ≠ [23] →
    cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 875 * (Nat.factorial 18 : ℚ) := by
  decide +kernel

/-- The value `875 · 18!` is attained exactly at the four tied partitions. -/
theorem eig_eq_second : ∀ p ∈ parts 23,
    (cayleyEig (mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ↔ p ∈ tied23) := by
  decide +kernel

/-- The tied partitions are partitions of `23`, of degrees `1, 231, 231, 230`, with total
multiplicity `1 + 231² + 231² + 230² = 159623`. -/
theorem tied23_facts : (∀ p ∈ tied23, p ∈ parts 23) ∧ tied23.map dim = [1, 231, 231, 230] ∧
    (tied23.map fun p => dim p ^ 2).sum = 159623 := by
  decide +kernel

/-- Below the tie, every value is at most `384142422343680000`, attained only at
`(20, 2, 1)`; the ratio of `875 · 18!` to it is `175 / 12`. -/
theorem eig_third : (∀ p ∈ parts 23, p ≠ [23] → p ∉ tied23 →
      cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 384142422343680000 ∧
        (cayleyEig (mnChi p) 23 {19, 22, 23} = 384142422343680000 ↔ p = [20, 2, 1])) ∧
    875 * (Nat.factorial 18 : ℚ) / 384142422343680000 = 175 / 12 := by
  decide +kernel

/-- At the four tied partitions the Murnaghan–Nakayama eigenvalue equals the closed-form
eigenvalue of the specification. -/
theorem tied23_closed_forms :
    cayleyEig (mnChi (List.replicate 23 1)) 23 {19, 22, 23} = cayleyEig chiSgn 23 {19, 22, 23} ∧
      cayleyEig (mnChi [21, 1, 1]) 23 {19, 22, 23} = cayleyEig chiH 23 {19, 22, 23} ∧
      cayleyEig (mnChi (3 :: List.replicate 20 1)) 23 {19, 22, 23} =
        cayleyEig chiHc 23 {19, 22, 23} ∧
      cayleyEig (mnChi (2 :: 2 :: List.replicate 19 1)) 23 {19, 22, 23} =
        cayleyEig chiTc 23 {19, 22, 23} := by
  decide +kernel

/-- **Proposition 9, its finite computation.** Over the `1255` distinct partitions of `23`,
with degrees from the hook length formula (squares summing to `23!`) and characters from
the Murnaghan–Nakayama rule, the values `∑_{k ∈ {19,22,23}} w_k χ_p(k) / f^p` have the
degree `2355785416891146240000` as their maximum, attained only at `(23)`; the second
value `875 · 18!`, attained exactly at the four tied partitions, of total multiplicity
`159623`; and the third value `384142422343680000`, attained only at `(20, 2, 1)`. -/
theorem spectrum23_certificate :
    (∀ p ∈ parts 23, p.sum = 23 ∧ (∀ x ∈ p, 0 < x) ∧ p.Pairwise (· ≥ ·)) ∧
      (parts 23).Nodup ∧ (parts 23).length = 1255 ∧
      (∀ p ∈ parts 23, hookProd p * dim p = Nat.factorial 23) ∧
      ((parts 23).map fun p => dim p ^ 2).sum = Nat.factorial 23 ∧
      cayleyEig (mnChi [23]) 23 {19, 22, 23} = 2355785416891146240000 ∧
      (∀ p ∈ parts 23, p ≠ [23] →
        cayleyEig (mnChi p) 23 {19, 22, 23} < 2355785416891146240000) ∧
      (∀ p ∈ parts 23, p ≠ [23] →
        cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 875 * (Nat.factorial 18 : ℚ)) ∧
      (∀ p ∈ parts 23,
        (cayleyEig (mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ↔ p ∈ tied23)) ∧
      (tied23.map fun p => dim p ^ 2).sum = 159623 ∧
      (∀ p ∈ parts 23, p ≠ [23] → p ∉ tied23 →
        cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 384142422343680000 ∧
          (cayleyEig (mnChi p) 23 {19, 22, 23} = 384142422343680000 ↔ p = [20, 2, 1])) :=
  ⟨parts_valid, parts_nodup, parts_length, hook_exact, dim_sq_sum, eig_top.1, eig_lt_top,
    eig_le_second, eig_eq_second, tied23_facts.2.2, eig_third.1⟩

/-! ## Ground tests of the definitions (values checked by hand) -/

/-- There are `7` partitions of `5`, listed in increasing lexicographic order. -/
theorem parts_ground : parts 5 = [[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2],
    [4, 1], [5]] := by
  decide +kernel

/-- `f^(5,2,1) = 64`, `f^(3,1,1) = 6` and `f^(2,2) = 2` by the hook length formula. -/
theorem dim_ground : dim [5, 2, 1] = 64 ∧ dim [3, 1, 1] = 6 ∧ dim [2, 2] = 2 := by
  decide +kernel

/-- Characters of `(5,2,1) ⊢ 8` at the cycle types `(k, 1^(8-k))`, `k = 1, …, 8`:
`64, 16, 4, 0, -1, 0, 1, 0`; and of `(2,2) ⊢ 4`: `2, 0, -1, 0`. -/
theorem mnCycle_ground : (List.range 8).map (fun k => mnCycle [5, 2, 1] (k + 1)) =
      [64, 16, 4, 0, -1, 0, 1, 0] ∧
    (List.range 4).map (fun k => mnCycle [2, 2] (k + 1)) = [2, 0, -1, 0] := by
  decide +kernel

/-- A planted mutant: dropping the sign of the rim hook height changes the character of
`(2,2)` at a `3`-cycle from `-1` to `1`, so the sign matters. -/
theorem mnCycle_mutant : mnCycle [2, 2] 3 ≠ 1 := by
  decide +kernel

end CayleyGraphsSecondEigenvalue.Spectrum
