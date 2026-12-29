/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Complex.Basic
import CayleyGraphsSecondEigenvalue
import Mathlib.Tactic.SplitIfs

/-!
# Palomar Solution Module for `CayleyGraphsSecondEigenvalueChallenge`

Exports all 30 theorems of `CayleyGraphsSecondEigenvalue` against the
identical challenge definitions, with zero `sorry`, zero `native_decide`, and
standard axioms `[propext, Classical.choice, Quot.sound]` only.

Attribution: AI systems built and directed by Tyler B. Hughes.
No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalueChallenge


/-! ## Cycle classes and Table 2 normalized characters -/

/-- Number of `k`-cycles in `S_n`: `n(n-1)⋯(n-k+1) / k = n! / (k (n-k)!)`
(`= binom n k (k-1)!`). Used only for `2 ≤ k ≤ n`. -/
def cycleClassCard (n k : ℕ) : ℚ :=
  (Nat.descFactorial n k : ℚ) / (k : ℚ)

/-- Normalized character of the sign representation `(1^n)` at a `k`-cycle:
`ε_k = (-1)^(k-1)`, i.e. `-1` for even `k` and `+1` for odd `k`. -/
def chiSgn (_n k : ℕ) : ℚ :=
  if Even k then -1 else 1

/-- Normalized character of `(n-1, 1)` at a `k`-cycle: `b_k = (j - 1)/(n - 1)`, `j = n - k`. -/
def chiB (n k : ℕ) : ℚ :=
  (((n : ℚ) - k) - 1) / ((n : ℚ) - 1)

/-- Normalized character of `(n-2, 2)` at a `k`-cycle:
`t_k = (j(j-3) + 2[k=2]) / (n(n-3))`, `j = n - k`. -/
def chiT (n k : ℕ) : ℚ :=
  (((n : ℚ) - k) * (((n : ℚ) - k) - 3) + (if k = 2 then 2 else 0)) /
    ((n : ℚ) * ((n : ℚ) - 3))

/-- Normalized character of `(2^2, 1^(n-4)) = (n-2, 2)'` at a `k`-cycle: `ε_k t_k`. -/
def chiTc (n k : ℕ) : ℚ :=
  chiSgn n k * chiT n k

/-- Normalized character of `(n-2, 1^2)` at a `k`-cycle:
`e_k = ((j-1)(j-2) - 2[k=2]) / ((n-1)(n-2))`, `j = n - k`. -/
def chiH (n k : ℕ) : ℚ :=
  ((((n : ℚ) - k) - 1) * (((n : ℚ) - k) - 2) - (if k = 2 then 2 else 0)) /
    (((n : ℚ) - 1) * ((n : ℚ) - 2))

/-- Normalized character of `(3, 1^(n-3)) = (n-2, 1^2)'` at a `k`-cycle: `ε_k e_k`. -/
def chiHc (n k : ℕ) : ℚ :=
  chiSgn n k * chiH n k

/-- Normalized character of `(n-3, 2, 1)` at a `k`-cycle:
`a_k = (j(j-2)(j-4) - 3[k=3]) / (n(n-2)(n-4))`, `j = n - k`. -/
def chiA (n k : ℕ) : ℚ :=
  (((n : ℚ) - k) * (((n : ℚ) - k) - 2) * (((n : ℚ) - k) - 4) - (if k = 3 then 3 else 0)) /
    ((n : ℚ) * ((n : ℚ) - 2) * ((n : ℚ) - 4))

/-- Eigenvalue of `Cay(S_n, C(n, I))` attached to the irreducible whose normalized
character at a `k`-cycle is `χ n k`: `λ^I = ∑_{k ∈ I} |C(n,k)| · χ n k`. -/
def cayleyEig (χ : ℕ → ℕ → ℚ) (n : ℕ) (I : Finset ℕ) : ℚ :=
  ∑ k ∈ I, cycleClassCard n k * χ n k

/-! ## Conjecture 4.1 -/

/-- Hypotheses of Conjecture 4.1: `n ≥ 7` odd and `{n-1} ⊆ I ⊆ {2, 3, …, n-1}`. -/
def Admissible41 (n : ℕ) (I : Finset ℕ) : Prop :=
  Odd n ∧ 7 ≤ n ∧ n - 1 ∈ I ∧ I ⊆ Finset.Icc 2 (n - 1)

/-- The positive weight `τ = (2n-5)(n-5) / (3(n-3))`. -/
def tau41 (n : ℕ) : ℚ :=
  (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) / (3 * ((n : ℚ) - 3))

/-- The signed term `F_k = τ b_k - (τ + 1) a_k + ε_k t_k`. -/
def F41 (n k : ℕ) : ℚ :=
  tau41 n * chiB n k - (tau41 n + 1) * chiA n k + chiTc n k

/-- **Conjecture 4.1 (Li–Xia–Zhou), proved.** "Suppose `n ≥ 7` is odd and
`{n-1} ⊆ I ⊆ {2, 3, …, n-1}`. Then
`λ_{(n-3,2,1)}^I < max{λ_{(n-1,1)}^I, λ_{(2^2,1^{n-4})}^I}`." -/
theorem conjecture_4_1 (n : ℕ) (I : Finset ℕ) (h : Admissible41 n I) :
    cayleyEig chiA n I < max (cayleyEig chiB n I) (cayleyEig chiTc n I) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_4_1 n I h

/-- Theorem 1, Part 1 (exact signed identity), with `D₁ = λ_A - λ_B`, `D₂ = λ_A - λ_{Tc}`:
`(2n-5)(n-5) D₁ + 3(n-3) D₂ = -3(n-3) ∑_{k ∈ I, k ≤ n-2} w_k F_k`. -/
theorem conjecture_4_1_identity (n : ℕ) (I : Finset ℕ) (h : Admissible41 n I) :
    (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * (cayleyEig chiA n I - cayleyEig chiB n I) +
        3 * ((n : ℚ) - 3) * (cayleyEig chiA n I - cayleyEig chiTc n I) =
      -(3 * ((n : ℚ) - 3)) *
        ∑ k ∈ I.filter (fun k => k ≤ n - 2), cycleClassCard n k * F41 n k := by
  exact CayleyGraphsSecondEigenvalue.conjecture_4_1_identity n I h

/-- Theorem 1, Part 2 (boundary cancellation): `F_{n-1} = 0` for odd `n ≥ 7`. -/
theorem F41_boundary (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) : F41 n (n - 1) = 0 := by
  exact CayleyGraphsSecondEigenvalue.F41_boundary n hn h7

/-- Theorem 1, Part 2 (strict positivity): `F_k > 0` for odd `n ≥ 7` and `2 ≤ k ≤ n-2`. -/
theorem F41_pos (n k : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ n - 2) :
    0 < F41 n k := by
  exact CayleyGraphsSecondEigenvalue.F41_pos n k hn h7 hk2 hk

/-- Theorem 1, Part 3 (singleton case `I = {n-1}`):
`D₁ = 3(n-3)(n-5)!` and `D₂ = -(2n-5)(n-5)(n-5)!`. -/
theorem conjecture_4_1_singleton (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    cayleyEig chiA n {n - 1} - cayleyEig chiB n {n - 1} =
        3 * ((n : ℚ) - 3) * ((n - 5).factorial : ℚ) ∧
      cayleyEig chiA n {n - 1} - cayleyEig chiTc n {n - 1} =
        -((2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * ((n - 5).factorial : ℚ)) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_4_1_singleton n hn h7

/-! ## Conjecture 6.1 -/

/-- Hypotheses of Conjecture 6.1: `n ≥ 7` odd and `{n-1, n} ⊆ I ⊆ {2, 3, …, n}`. -/
def Admissible61 (n : ℕ) (I : Finset ℕ) : Prop :=
  Odd n ∧ 7 ≤ n ∧ n - 1 ∈ I ∧ n ∈ I ∧ I ⊆ Finset.Icc 2 n

/-- The right-hand side of Conjecture 6.1:
`max{λ_{(1^n)}^I, λ_{(n-2,1^2)}^I, λ_{(2^2,1^{n-4})}^I}`. -/
def max61 (n : ℕ) (I : Finset ℕ) : ℚ :=
  max (max (cayleyEig chiSgn n I) (cayleyEig chiH n I)) (cayleyEig chiTc n I)

/-- `s_k = (2n - k - 3) / (n - k)!` (used for `3 ≤ k ≤ n - 2`). -/
def tieTerm (n k : ℕ) : ℚ :=
  (2 * (n : ℚ) - k - 3) / ((n - k).factorial : ℚ)

/-- `S(O) = ∑_{k ∈ O} (2n - k - 3) / (n - k)!`. -/
def tieSum (n : ℕ) (O : Finset ℕ) : ℚ :=
  ∑ k ∈ O, tieTerm n k

/-- `V = (n-4)! (1 - ∑_{k ∈ I odd, 3 ≤ k ≤ n-2} s_k + ∑_{k ∈ I even, 4 ≤ k ≤ n-3} s_k)`. -/
def V61 (n : ℕ) (I : Finset ℕ) : ℚ :=
  ((n - 4).factorial : ℚ) *
    (1 - ∑ k ∈ I.filter (fun k => Odd k ∧ 3 ≤ k ∧ k ≤ n - 2), tieTerm n k +
      ∑ k ∈ I.filter (fun k => Even k ∧ 4 ≤ k ∧ k ≤ n - 3), tieTerm n k)

/-- `P = ∑_{k ∈ I even, 2 ≤ k ≤ n-3} w_k e_k`. -/
def P61 (n : ℕ) (I : Finset ℕ) : ℚ :=
  ∑ k ∈ I.filter (fun k => Even k ∧ 2 ≤ k ∧ k ≤ n - 3), cycleClassCard n k * chiH n k

/-- **Conjecture 6.1 (Li–Xia–Zhou) as printed, refuted.** The statement "Suppose `n ≥ 7` is
odd and `{n-1, n} ⊆ I ⊆ {2, 3, …, n}`. Then
`λ_{(3,1^{n-3})}^I < max{λ_{(1^n)}^I, λ_{(n-2,1^2)}^I, λ_{(2^2,1^{n-4})}^I}`" is false. -/
theorem conjecture_6_1_false :
    ¬ ∀ (n : ℕ) (I : Finset ℕ), Admissible61 n I → cayleyEig chiHc n I < max61 n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_false

/-- Theorem 2, Part 1 (integrality): `V ∈ ℤ`, `P ∈ ℤ_{≥0}`, and `P = 0` iff `I` contains no
even integer `≤ n - 3`. -/
theorem conjecture_6_1_integrality (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    (∃ z : ℤ, V61 n I = z) ∧ (∃ m : ℕ, P61 n I = m) ∧
      (P61 n I = 0 ↔ ∀ k ∈ I, Even k → n - 3 < k) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_integrality n I h

/-- Theorem 2, Part 2 (exact differences (B-i), (B-ii), (B-iii)), `δ = [2 ∈ I]`:
`λ_{Hc} - λ_{sgn} = n(n-3)V + 2nδ`, `λ_{Hc} - λ_H = -2P`, `λ_{Hc} - λ_{Tc} = -2V + 2δ`. -/
theorem conjecture_6_1_differences (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I - cayleyEig chiSgn n I =
        (n : ℚ) * ((n : ℚ) - 3) * V61 n I + 2 * (n : ℚ) * (if 2 ∈ I then 1 else 0) ∧
      cayleyEig chiHc n I - cayleyEig chiH n I = -2 * P61 n I ∧
      cayleyEig chiHc n I - cayleyEig chiTc n I =
        -2 * V61 n I + 2 * (if 2 ∈ I then 1 else 0) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_differences n I h

/-- Theorem 2, Part 3 (weighted average): if `2 ∉ I` then
`(n-1)(n-2) λ_{Hc} = n(n-3) λ_{Tc} + 2 λ_{sgn}`. -/
theorem conjecture_6_1_weighted_average (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (h2 : 2 ∉ I) :
    ((n : ℚ) - 1) * ((n : ℚ) - 2) * cayleyEig chiHc n I =
      (n : ℚ) * ((n : ℚ) - 3) * cayleyEig chiTc n I + 2 * cayleyEig chiSgn n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_weighted_average n I h h2

/-- Theorem 2, Part 4 (weakened Conjecture 6.1 with `≤`). -/
theorem conjecture_6_1_weak (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I ≤ max61 n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_weak n I h

/-- Theorem 2, Part 4 (exact tie criterion): equality holds iff
`I = O ∪ {n-1, n}` with `O ⊆ {3, 5, …, n-2}` and `S(O) = 1`. -/
theorem conjecture_6_1_tie_iff (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I = max61 n I ↔
      (I ⊆ insert (n - 1) (insert n ((Finset.Icc 3 (n - 2)).filter (fun k => Odd k))) ∧
        tieSum n (I.filter (fun k => k ≤ n - 2)) = 1) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_tie_iff n I h

/-- Theorem 2, Part 4 (four-way tie): at equality all four candidate eigenvalues coincide. -/
theorem conjecture_6_1_tie_four_way (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (htie : cayleyEig chiHc n I = max61 n I) :
    cayleyEig chiSgn n I = cayleyEig chiHc n I ∧ cayleyEig chiH n I = cayleyEig chiHc n I ∧
      cayleyEig chiTc n I = cayleyEig chiHc n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_tie_four_way n I h htie

/-- Theorem 2, Part 4 (even gap): when the inequality is strict, the gap is a positive
even integer. -/
theorem conjecture_6_1_even_gap (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hlt : cayleyEig chiHc n I < max61 n I) :
    ∃ m : ℕ, 1 ≤ m ∧ max61 n I - cayleyEig chiHc n I = 2 * (m : ℚ) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_even_gap n I h hlt

/-- Theorem 2, Part 5 (classification, even case): if `I` contains an even integer
`≤ n - 3` then `λ_{(3,1^{n-3})}^I < λ_{(n-2,1^2)}^I`. -/
theorem conjecture_6_1_classify_even (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (he : ∃ k ∈ I, Even k ∧ k ≤ n - 3) :
    cayleyEig chiHc n I < cayleyEig chiH n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_even n I h he

/-- Theorem 2, Part 5 (classification, `S(O) < 1`):
`λ_{Tc} > λ_{Hc} = λ_H > λ_{sgn}`. -/
theorem conjecture_6_1_classify_lt (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : tieSum n (I.filter (fun k => k ≤ n - 2)) < 1) :
    cayleyEig chiSgn n I < cayleyEig chiHc n I ∧ cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiH n I < cayleyEig chiTc n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_lt n I h hno hS

/-- Theorem 2, Part 5 (classification, `S(O) > 1`):
`λ_{sgn} > λ_{Hc} = λ_H > λ_{Tc}`. -/
theorem conjecture_6_1_classify_gt (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : 1 < tieSum n (I.filter (fun k => k ≤ n - 2))) :
    cayleyEig chiTc n I < cayleyEig chiHc n I ∧ cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiH n I < cayleyEig chiSgn n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_gt n I h hno hS

/-- Theorem 2, Part 5 (classification, `S(O) = 1`): all four candidates are equal. -/
theorem conjecture_6_1_classify_eq (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : tieSum n (I.filter (fun k => k ≤ n - 2)) = 1) :
    cayleyEig chiSgn n I = cayleyEig chiHc n I ∧ cayleyEig chiH n I = cayleyEig chiHc n I ∧
      cayleyEig chiTc n I = cayleyEig chiHc n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_eq n I h hno hS

/-- Theorem 3, Part 1 (counterexample): at `n = 23`, `I = {19, 22, 23}` is admissible and all
four candidate eigenvalues equal `875 · 18! = 5602076992512000000`, so the strict
inequality of Conjecture 6.1 fails. -/
theorem conjecture_6_1_counterexample_23 :
    Admissible61 23 {19, 22, 23} ∧
      cayleyEig chiSgn 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiH 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiHc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiTc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      875 * (Nat.factorial 18 : ℚ) = 5602076992512000000 ∧
      ¬ (cayleyEig chiHc 23 {19, 22, 23} < max61 23 {19, 22, 23}) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_counterexample_23

/-- Theorem 3, Part 2 (no tie below 23): for odd `7 ≤ n ≤ 21` the strict inequality of
Conjecture 6.1 holds for every admissible `I`. -/
theorem conjecture_6_1_strict_le_21 (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (h21 : n ≤ 21) :
    cayleyEig chiHc n I < max61 n I := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_strict_le_21 n I h h21

/-- Theorem 3, Part 2 (uniqueness at 23): among admissible `I` at `n = 23`, equality in
Conjecture 6.1 holds exactly for `I = {19, 22, 23}`. -/
theorem conjecture_6_1_unique_23 (I : Finset ℕ) (h : Admissible61 23 I) :
    cayleyEig chiHc 23 I = max61 23 I ↔ I = {19, 22, 23} := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_unique_23 I h

/-- Construction B3: `n_a = a! - a + 3`. -/
def familyN (a : ℕ) : ℕ :=
  a.factorial - a + 3

/-- Theorem 3, Part 3 (infinite family): for every even `a ≥ 4`, `n_a = a! - a + 3 ≥ 23` is
odd, `I_a = {n_a - a, n_a - 1, n_a}` is admissible, `S({n_a - a}) = 1`, all four candidate
eigenvalues are equal, and the strict inequality of Conjecture 6.1 fails. -/
theorem conjecture_6_1_family (a : ℕ) (ha : Even a) (h4 : 4 ≤ a) :
    Odd (familyN a) ∧ 23 ≤ familyN a ∧
      Admissible61 (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      tieSum (familyN a) {familyN a - a} = 1 ∧
      cayleyEig chiSgn (familyN a) {familyN a - a, familyN a - 1, familyN a} =
        cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      cayleyEig chiH (familyN a) {familyN a - a, familyN a - 1, familyN a} =
        cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      cayleyEig chiTc (familyN a) {familyN a - a, familyN a - 1, familyN a} =
        cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      ¬ (cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} <
        max61 (familyN a) {familyN a - a, familyN a - 1, familyN a}) := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_family a ha h4

/-- Theorem 3, Part 3 (the family is strictly increasing): `n_a < n_{a+2}` for `a ≥ 4`. -/
theorem familyN_strictMono (a : ℕ) (h4 : 4 ≤ a) : familyN a < familyN (a + 2) := by
  exact CayleyGraphsSecondEigenvalue.familyN_strictMono a h4

/-- Theorem 3 (headline): the strict inequality of Conjecture 6.1 fails for infinitely many
odd `n`. -/
theorem conjecture_6_1_fails_infinitely_often :
    Set.Infinite {n : ℕ | ∃ I : Finset ℕ, Admissible61 n I ∧
      ¬ (cayleyEig chiHc n I < max61 n I)} := by
  exact CayleyGraphsSecondEigenvalue.conjecture_6_1_fails_infinitely_often



/-! ## Supplement theorems (`Supplement.lean`) -/

/-- Theorem 6 (uniqueness and count at `n = 23`): among all `2^20 = 1048576` admissible
sets at `n = 23`, equality in Conjecture 6.1 holds if and only if `I = {19, 22, 23}`. -/
theorem conjecture_6_1_unique_23_count :
    (∀ I : Finset ℕ, Admissible61 23 I →
        (cayleyEig chiHc 23 I = max61 23 I ↔ I = {19, 22, 23})) ∧
      ∃ s : Finset (Finset ℕ), (∀ I : Finset ℕ, I ∈ s ↔ Admissible61 23 I) ∧
        s.card = 2 ^ 20 ∧ (2 : ℕ) ^ 20 = 1048576 := by
  exact CayleyGraphsSecondEigenvalue.Supplement.conjecture_6_1_unique_23_count

/-- Theorem 7 (infinite factorial family, full specification): for even `a ≥ 4`, with
`n_a = a! - a + 3` and `k_a = n_a - a = a! - 2a + 3`, every stated parity, range,
admissibility, tie-sum, four-way tie, strict-failure, and strict-growth property holds. -/
theorem conjecture_6_1_family_full (a : ℕ) (ha : Even a) (h4 : 4 ≤ a) :
    familyN a - a = a.factorial - 2 * a + 3 ∧
      Odd (familyN a) ∧ 23 ≤ familyN a ∧
      Odd (familyN a - a) ∧ 3 ≤ familyN a - a ∧ familyN a - a ≤ familyN a - 4 ∧
      Admissible61 (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      familyN a - (familyN a - a) = a ∧ familyN a + a - 3 = a.factorial ∧
      tieSum (familyN a) {familyN a - a} = 1 ∧
      cayleyEig chiSgn (familyN a) {familyN a - a, familyN a - 1, familyN a} =
        cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      cayleyEig chiH (familyN a) {familyN a - a, familyN a - 1, familyN a} =
        cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      cayleyEig chiTc (familyN a) {familyN a - a, familyN a - 1, familyN a} =
        cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} ∧
      ¬ (cayleyEig chiHc (familyN a) {familyN a - a, familyN a - 1, familyN a} <
        max61 (familyN a) {familyN a - a, familyN a - 1, familyN a}) ∧
      familyN a < familyN (a + 2) := by
  exact CayleyGraphsSecondEigenvalue.Supplement.conjecture_6_1_family_full a ha h4

/-! ## Pure-kernel Murnaghan–Nakayama definitions and theorems (`Spectrum.lean`) -/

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

/-- Murnaghan–Nakayama rule at the cycle type `(k, 1^(n-k))`, `1 ≤ k ≤ n = |l|`. -/
def mnCycle (l : List ℕ) (k : ℕ) : ℤ :=
  let b := beta l
  (b.map fun x =>
    if k ≤ x ∧ x - k ∉ b then
      (if (b.filter fun y => x - k < y ∧ y < x).length % 2 = 0 then (1 : ℤ) else -1) *
        (dim (unbeta (insertDesc (x - k) (b.erase x))) : ℤ)
    else 0).sum

/-- Normalized Murnaghan–Nakayama value `χ_l(k-cycle) / f^l`. -/
def mnChi (l : List ℕ) : ℕ → ℕ → ℚ :=
  fun _ k => (mnCycle l k : ℚ) / (dim l : ℚ)

/-- The four partitions tied at `n = 23`, in the order `(1^23)`, `(21, 1^2)`, `(3, 1^20)`,
`(2^2, 1^19)`. -/
def tied23 : List (List ℕ) :=
  [List.replicate 23 1, [21, 1, 1], 3 :: List.replicate 20 1, 2 :: 2 :: List.replicate 19 1]

private theorem partsAux_eq :
    ∀ fuel n m, partsAux fuel n m = CayleyGraphsSecondEigenvalue.Spectrum.partsAux fuel n m
  | 0, _, _ => rfl
  | fuel + 1, n, m => by
    simp only [partsAux, CayleyGraphsSecondEigenvalue.Spectrum.partsAux]
    split_ifs
    · rfl
    · congr 1
      ext i
      rw [partsAux_eq fuel]

private theorem parts_eq (n : ℕ) : parts n = CayleyGraphsSecondEigenvalue.Spectrum.parts n :=
  partsAux_eq (n + 1) n n

private theorem insertDesc_eq (x : ℕ) :
    ∀ l, insertDesc x l = CayleyGraphsSecondEigenvalue.Spectrum.insertDesc x l
  | [] => rfl
  | y :: ys => by
    simp only [insertDesc, CayleyGraphsSecondEigenvalue.Spectrum.insertDesc]
    split_ifs
    · rfl
    · rw [insertDesc_eq x ys]

private theorem mnCycle_eq (l : List ℕ) (k : ℕ) :
    mnCycle l k = CayleyGraphsSecondEigenvalue.Spectrum.mnCycle l k := by
  simp only [mnCycle, CayleyGraphsSecondEigenvalue.Spectrum.mnCycle]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [insertDesc_eq]
  rfl

private theorem mnChi_eq (l : List ℕ) :
    mnChi l = CayleyGraphsSecondEigenvalue.Spectrum.mnChi l := by
  funext n k
  simp only [mnChi, CayleyGraphsSecondEigenvalue.Spectrum.mnChi, mnCycle_eq]
  rfl

/-- Proposition 14 (Table 1 against Murnaghan–Nakayama): the seven closed forms equal
the Murnaghan–Nakayama values of their partitions for every odd `7 ≤ n ≤ 25` and
every `2 ≤ k ≤ n`. -/
theorem table1_window : ∀ n, 7 ≤ n → n ≤ 25 → Odd n → ∀ k, 2 ≤ k → k ≤ n →
    chiB n k = mnChi [n - 1, 1] n k ∧ chiA n k = mnChi [n - 3, 2, 1] n k ∧
      chiT n k = mnChi [n - 2, 2] n k ∧ chiH n k = mnChi [n - 2, 1, 1] n k ∧
      chiSgn n k = mnChi (List.replicate n 1) n k ∧
      chiTc n k = mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k ∧
      chiHc n k = mnChi (3 :: List.replicate (n - 3) 1) n k := by
  intro n h7 h25 hn k hk2 hkn
  simp only [mnChi_eq]
  exact CayleyGraphsSecondEigenvalue.Spectrum.table1_window n h7 h25 hn k hk2 hkn

/-- Proposition 15 (pure-kernel Murnaghan–Nakayama certificate at `n = 23`): over the
`1255` distinct partitions of `23`, checks partition validity, `Nodup`, `length = 1255`,
exact hook-length divisibility, `∑ (f^p)^2 = 23!`, top degree only at `(23)`, second value
`875 · 18!` exactly at the four tied partitions (total multiplicity `159623`), and third
value `384142422343680000` only at `(20, 2, 1)`. -/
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
          (cayleyEig (mnChi p) 23 {19, 22, 23} = 384142422343680000 ↔ p = [20, 2, 1])) := by
  simp only [parts_eq, mnChi_eq]
  exact CayleyGraphsSecondEigenvalue.Spectrum.spectrum23_certificate

/-! ## Unconditional Cayley Graph Spectrum at `n = 23` (`PaperMaxLean.lean`) -/

/-- Validity predicate for a partition `l` of `n`. -/
def IsPartition (n : ℕ) (l : List ℕ) : Prop :=
  l.sum = n ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≥ ·)

/-- The union `C(n, I)` of conjugacy classes of `k`-cycles in `Equiv.Perm (Fin n)` for `k ∈ I`. -/
def cycleUnionFinset (n : ℕ) (I : Finset ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun g => ∃ k ∈ I, g.cycleType = {k}

/-- The normal Cayley graph `Cay(S_n, C(n, I))` on `Equiv.Perm (Fin n)`. -/
def cayleyCycleGraph (n : ℕ) (I : Finset ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.mulCayley (cycleUnionFinset n I : Set (Equiv.Perm (Fin n)))

/-- The counterexample Cayley graph `Cay(S_23, C(23, {19, 22, 23}))` of Proposition 9. -/
def cayley23Graph : SimpleGraph (Equiv.Perm (Fin 23)) :=
  cayleyCycleGraph 23 {19, 22, 23}

/-- **Proposition 9 (unconditional full spectrum on `Cay(S_23, C(23, {19, 22, 23}))`):**
The actual normal Cayley graph `cayley23Graph` on `Equiv.Perm (Fin 23)` is regular of degree
`2355785416891146240000`; its full complex adjacency spectrum is indexed by all valid
partitions `p` of `23`; its largest real eigenvalue is its degree (multiplicity `1`, attained
uniquely by `[23]`); its exact second largest real eigenvalue is `875 * 18!` (multiplicity
`159623`, attained by exactly the four tied partitions in `tied23`); and its exact third
largest real eigenvalue is `384142422343680000` (multiplicity `(dim [20, 2, 1])^2`, attained
uniquely by `[20, 2, 1]`, with ratio `175 / 12`). -/
theorem paper_proposition_9 [DecidableRel cayley23Graph.Adj] :
    cayley23Graph.IsRegularOfDegree 2355785416891146240000 ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' μ ↔
      ∃ p : List ℕ, IsPartition 23 p ∧
        (cayleyEig (mnChi p) 23 {19, 22, 23} : ℂ) = μ) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ ≤ 2355785416891146240000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' 2355785416891146240000 ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      2355785416891146240000) = 1 ∧
    (∀ p : List ℕ, IsPartition 23 p →
      (cayleyEig (mnChi p) 23 {19, 22, 23} = 2355785416891146240000 ↔ p = [23])) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ < 2355785416891146240000 → μ ≤ 875 * (Nat.factorial 18 : ℝ)) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' (875 * (Nat.factorial 18 : ℝ)) ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      (875 * (Nat.factorial 18 : ℝ))) = 159623 ∧
    (∀ p : List ℕ, IsPartition 23 p →
      (cayleyEig (mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ↔
        p ∈ tied23)) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ < 875 * (Nat.factorial 18 : ℝ) → μ ≤ 384142422343680000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' 384142422343680000 ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      384142422343680000) = (dim [20, 2, 1]) ^ 2 ∧
    (∀ p : List ℕ, IsPartition 23 p → p ≠ [23] → p ∉ tied23 →
      (cayleyEig (mnChi p) 23 {19, 22, 23} = 384142422343680000 ↔ p = [20, 2, 1])) ∧
    (875 * (Nat.factorial 18 : ℝ)) / 384142422343680000 = 175 / 12 := by
  simp only [mnChi_eq]
  exact @CayleyGraphsSecondEigenvalue.PaperMaxLean.paper_proposition_9 ‹DecidableRel cayley23Graph.Adj›

/-! ## Uniform Table 1 Character and Eigenvalue Realization for All `n ≥ 5` -/

/-- **Uniform Table 1 Murnaghan–Nakayama Theorem (all `n ≥ 5`):** for every `n ≥ 5` and
every `2 ≤ k ≤ n`, all seven closed-form normalized characters (`chiB`, `chiA`, `chiT`,
`chiH`, `chiSgn`, `chiTc`, `chiHc`) equal the normalized Murnaghan–Nakayama values `mnChi`
of their respective partitions `[n - 1, 1]`, `[n - 3, 2, 1]`, `[n - 2, 2]`, `[n - 2, 1, 1]`,
`List.replicate n 1`, `2 :: 2 :: List.replicate (n - 4) 1`, and
`3 :: List.replicate (n - 3) 1`. -/
theorem table1_all (n : ℕ) (h5 : 5 ≤ n) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    chiB n k = mnChi [n - 1, 1] n k ∧
      chiA n k = mnChi [n - 3, 2, 1] n k ∧
      chiT n k = mnChi [n - 2, 2] n k ∧
      chiH n k = mnChi [n - 2, 1, 1] n k ∧
      chiSgn n k = mnChi (List.replicate n 1) n k ∧
      chiTc n k = mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k ∧
      chiHc n k = mnChi (3 :: List.replicate (n - 3) 1) n k := by
  simp only [mnChi_eq]
  exact CayleyGraphsSecondEigenvalue.Table1Uniform.table1_all n h5 k hk2 hkn

/-- **Uniform Table 1 Cayley Graph Eigenvalue Realization (all `n ≥ 5`, `I ⊆ [2, n]`):**
for every `n ≥ 5`, every `I ⊆ Finset.Icc 2 n`, and any `DecidableRel (cayleyCycleGraph n I).Adj`,
the actual normal Cayley graph `cayleyCycleGraph n I` on `Equiv.Perm (Fin n)` is regular of
degree `(cycleUnionFinset n I).card`, and all seven closed-form Frobenius sums `cayleyEig`
equal their partition Murnaghan–Nakayama sums and are actual real eigenvalues of
`((cayleyCycleGraph n I).adjMatrix ℝ).toLin'`. -/
theorem cayleyCycleGraph_table1_eigenvalues (n : ℕ) (h5 : 5 ≤ n) (I : Finset ℕ)
    (hI : I ⊆ Finset.Icc 2 n) [DecidableRel (cayleyCycleGraph n I).Adj] :
    (cayleyCycleGraph n I).IsRegularOfDegree (cycleUnionFinset n I).card ∧
    (cayleyEig chiB n I = cayleyEig (mnChi [n - 1, 1]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiB n I : ℝ)) ∧
    (cayleyEig chiA n I = cayleyEig (mnChi [n - 3, 2, 1]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiA n I : ℝ)) ∧
    (cayleyEig chiT n I = cayleyEig (mnChi [n - 2, 2]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiT n I : ℝ)) ∧
    (cayleyEig chiH n I = cayleyEig (mnChi [n - 2, 1, 1]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiH n I : ℝ)) ∧
    (cayleyEig chiSgn n I = cayleyEig (mnChi (List.replicate n 1)) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiSgn n I : ℝ)) ∧
    (cayleyEig chiTc n I =
        cayleyEig (mnChi (2 :: 2 :: List.replicate (n - 4) 1)) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiTc n I : ℝ)) ∧
    (cayleyEig chiHc n I =
        cayleyEig (mnChi (3 :: List.replicate (n - 3) 1)) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiHc n I : ℝ)) := by
  simp only [mnChi_eq]
  exact @CayleyGraphsSecondEigenvalue.MaxLeanProp9.cayleyCycleGraph_table1_eigenvalues
    n h5 I hI ‹DecidableRel (cayleyCycleGraph n I).Adj›

end CayleyGraphsSecondEigenvalueChallenge
