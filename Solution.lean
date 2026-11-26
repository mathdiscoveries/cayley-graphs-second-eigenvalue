module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
import CayleyGraphsSecondEigenvalue

/-!
# Palomar Verified Solution: `CayleyGraphsSecondEigenvalueChallenge`

Exports all 23 verified theorems of `CayleyGraphsSecondEigenvalue` against the
identical challenge definitions, with zero `sorry`, zero `native_decide`, and
standard axioms `[propext, Classical.choice, Quot.sound]` only.

Attribution: AI research agents built and directed by Tyler B. Hughes.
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


end CayleyGraphsSecondEigenvalueChallenge
