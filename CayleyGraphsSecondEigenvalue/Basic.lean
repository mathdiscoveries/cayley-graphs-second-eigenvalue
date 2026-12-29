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
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Proved library: `CayleyGraphsSecondEigenvalue`

This module proves 23 of the 30 theorems selected in `comparator.json` (exported via
`Solution.lean` against `Challenge.lean`), and defines 19 of the 34 compared definitions.
The other theorems and lemmas below are supporting results that `Challenge.lean` does not
state. The remaining seven selected theorems are proved in `Supplement`
(`conjecture_6_1_unique_23_count`, `conjecture_6_1_family_full`), `Spectrum` (`table1_window`,
`spectrum23_certificate`), `Table1Uniform` (`table1_all`), `MaxLeanProp9`
(`cayleyCycleGraph_table1_eigenvalues`), and `PaperMaxLean` (`paper_proposition_9`).

Li, Xia and Zhou (J. Combin. Theory Ser. A 206 (2024) 105885, arXiv:2302.04022v1),
Conjectures 4.1 and 6.1 on the second largest eigenvalue of the normal Cayley graph
`Cay(S_n, C(n, I))`, where `C(n, I)` is the union of the conjugacy classes of `k`-cycles
of `S_n` with `k ∈ I ⊆ {2, …, n}`.

Attribution: AI systems built and directed by Tyler B. Hughes.

## Modelling choices (trust boundary)

* `cycleClassCard n k` is the size `n! / (k (n-k)!) = n(n-1)⋯(n-k+1) / k` of the class of
  `k`-cycles, written with `Nat.descFactorial` so that no truncated subtraction occurs.
* By the Frobenius / Babai / Diaconis–Shahshahani formula (arXiv:2302.04022v1, eq. (2)) the
  eigenvalue attached to `ζ ⊢ n` is `λ_ζ^I = ∑_{k ∈ I} |C(n,k)| χ_ζ(k-cycle) / χ_ζ(1)`.
  `cayleyEig χ n I` is exactly that sum for a normalized-character function `χ n k`.
* The normalized characters `chiSgn … chiA` are the closed forms of Li–Xia–Zhou Table 2
  (citing Parzanchevski–Puder 2020) together with Lemma 2.3 (`χ_{ζ'} = sgn · χ_ζ`), with
  `j = n - k` fixed points, evaluated in `ℚ`. This module takes them as definitions and
  proves nothing about representations of `S_n`. For every `n ≥ 5`,
  `Table1Uniform.table1_all`, `MaxLeanProp9.table1_irreducible_characters`, and
  `MaxLeanProp9.cayleyCycleGraph_table1_eigenvalues` prove unconditionally that all seven are
  normalized irreducible characters of `Equiv.Perm (Fin n)` at every `k`-cycle (`2 ≤ k ≤ n`)
  and that their Frobenius sums `cayleyEig` are actual real adjacency eigenvalues of
  `cayleyCycleGraph n I` for every `I ⊆ Finset.Icc 2 n`.
* The reduction of the second largest eigenvalue to the four candidate
  partitions (Li–Xia–Zhou Theorem 4.6(c), Theorem 6.3(b)) is NOT formalized; the
  conjectures as printed compare only the candidate eigenvalues, and that comparison is
  what is stated below.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue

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

/-! ## Arithmetic helpers -/

/-- `n ≥ 7` makes every denominator of the Table 2 closed forms nonzero. -/
lemma nz_facts {n : ℕ} (h7 : 7 ≤ n) :
    (n : ℚ) ≠ 0 ∧ (n : ℚ) - 1 ≠ 0 ∧ (n : ℚ) - 2 ≠ 0 ∧ (n : ℚ) - 3 ≠ 0 ∧
      (n : ℚ) - 4 ≠ 0 := by
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h7
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- `|C(n,k)| = n! / ((n-k)! k)` in `ℚ` for `k ≤ n`. -/
lemma cycleClassCard_eq {n k : ℕ} (hk : k ≤ n) :
    cycleClassCard n k = (n.factorial : ℚ) / (((n - k).factorial : ℚ) * k) := by
  unfold cycleClassCard
  have hpos : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  rw [← Nat.factorial_mul_descFactorial hk, Nat.cast_mul, mul_div_mul_left _ _ hpos]

lemma cycleClassCard_pos {n k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) : 0 < cycleClassCard n k := by
  rw [cycleClassCard_eq hk]
  have : (0 : ℚ) < k := by exact_mod_cast hk0
  exact div_pos (by positivity) (mul_pos (by positivity) this)

lemma factorial_four {n : ℕ} (h : 4 ≤ n) :
    (n.factorial : ℚ) = n * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) *
      ((n - 4).factorial : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
  rw [show m + 1 + 1 + 1 + 1 - 4 = m by omega]
  simp only [Nat.factorial_succ]
  push_cast
  ring

lemma factorial_five {n : ℕ} (h : 5 ≤ n) :
    (n.factorial : ℚ) = n * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) *
      ((n - 5).factorial : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
  rw [show m + 1 + 1 + 1 + 1 + 1 - 5 = m by omega]
  simp only [Nat.factorial_succ]
  push_cast
  ring

lemma cast_pred {n : ℕ} (h : 1 ≤ n) : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
  rw [Nat.cast_sub h, Nat.cast_one]

lemma even_pred_of_odd {n : ℕ} (hn : Odd n) : Even (n - 1) := by
  obtain ⟨r, hr⟩ := hn
  exact ⟨r, by omega⟩

/-- `|C(n, n-1)| = n! / (n - 1)`. -/
lemma cycleClassCard_pred {n : ℕ} (h : 2 ≤ n) :
    cycleClassCard n (n - 1) = (n.factorial : ℚ) / ((n : ℚ) - 1) := by
  rw [cycleClassCard_eq (by omega), show n - (n - 1) = 1 by omega, Nat.factorial_one,
    Nat.cast_one, one_mul, cast_pred (by omega)]

/-- `|C(n, n)| = n! / n`. -/
lemma cycleClassCard_self (n : ℕ) : cycleClassCard n n = (n.factorial : ℚ) / (n : ℚ) := by
  rw [cycleClassCard_eq le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]

/-! ## Conjecture 4.1: the signed identity and the sign of each term -/

lemma aux_F41_boundary (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) : F41 n (n - 1) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  unfold F41 tau41 chiB chiA chiTc chiSgn chiT
  rw [ite_eq_left (even_pred_of_odd hn), ite_eq_right (by omega : n - 1 ≠ 2),
    ite_eq_right (by omega : n - 1 ≠ 3), cast_pred (by omega)]
  field_simp
  ring

/-- `3n(n-1)(n-3) F_k` as a polynomial, with the sign and the Iverson brackets left open. -/
lemma F41_eq (n k : ℕ) (h7 : 7 ≤ n) :
    F41 n k = ((n : ℚ) * (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * (((n : ℚ) - k) - 1)
      - 2 * ((n : ℚ) - 1) * (((n : ℚ) - k) * (((n : ℚ) - k) - 2) * (((n : ℚ) - k) - 4)
          - (if k = 3 then 3 else 0))
      + 3 * ((n : ℚ) - 1) * chiSgn n k * (((n : ℚ) - k) * (((n : ℚ) - k) - 3)
          + (if k = 2 then 2 else 0))) /
      (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  unfold F41 tau41 chiB chiA chiTc chiT
  field_simp
  ring

lemma aux_F41_pos (n k : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ n - 2) :
    0 < F41 n k := by
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h7
  have hD : (0 : ℚ) < 3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  rw [F41_eq n k h7]
  apply div_pos _ hD
  obtain ⟨s, hs⟩ := hn
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
  · rw [chiSgn, ite_eq_left (by decide : Even 2), ite_eq_right (by decide : (2 : ℕ) ≠ 3),
      ite_eq_left (rfl : (2 : ℕ) = 2)]
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 7 := ⟨n - 7, by omega⟩
    push_cast
    ring_nf
    positivity
  · rw [chiSgn, ite_eq_right (by decide : ¬ Even 3), ite_eq_left (rfl : (3 : ℕ) = 3),
      ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 7 := ⟨n - 7, by omega⟩
    push_cast
    ring_nf
    positivity
  · rw [ite_eq_right (by omega : k ≠ 3), ite_eq_right (by omega : k ≠ 2), chiSgn]
    rcases Nat.even_or_odd k with he | ho
    · rw [ite_eq_left he]
      obtain ⟨r, hr⟩ := he
      obtain ⟨u, rfl⟩ : ∃ u, k = u + 4 := ⟨k - 4, by omega⟩
      obtain ⟨p, rfl⟩ : ∃ p, n = u + 4 + 3 + p := ⟨n - (u + 4) - 3, by omega⟩
      push_cast
      ring_nf
      positivity
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      obtain ⟨r, hr⟩ := ho
      obtain ⟨u, rfl⟩ : ∃ u, k = u + 5 := ⟨k - 5, by omega⟩
      obtain ⟨p, rfl⟩ : ∃ p, n = u + 5 + 2 + p := ⟨n - (u + 5) - 2, by omega⟩
      push_cast
      ring_nf
      positivity

lemma aux_identity41 (n : ℕ) (I : Finset ℕ) (h : Admissible41 n I) :
    (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * (cayleyEig chiA n I - cayleyEig chiB n I) +
        3 * ((n : ℚ) - 3) * (cayleyEig chiA n I - cayleyEig chiTc n I) =
      -(3 * ((n : ℚ) - 3)) *
        ∑ k ∈ I.filter (fun k => k ≤ n - 2), cycleClassCard n k * F41 n k := by
  obtain ⟨hn, h7, hmem, hsub⟩ := h
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  have hsplit : ∑ k ∈ I, cycleClassCard n k * F41 n k =
      ∑ k ∈ I.filter (fun k => k ≤ n - 2), cycleClassCard n k * F41 n k := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun k => k ≤ n - 2)]
    rw [Finset.sum_eq_zero (s := I.filter (fun k => ¬ k ≤ n - 2)), add_zero]
    intro k hk
    rw [Finset.mem_filter] at hk
    have := Finset.mem_Icc.mp (hsub hk.1)
    rw [show k = n - 1 by omega, aux_F41_boundary n hn h7, mul_zero]
  rw [← hsplit]
  unfold cayleyEig
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold F41 tau41
  field_simp
  ring

lemma aux_singleton41 (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    cayleyEig chiA n {n - 1} - cayleyEig chiB n {n - 1} =
        3 * ((n : ℚ) - 3) * ((n - 5).factorial : ℚ) ∧
      cayleyEig chiA n {n - 1} - cayleyEig chiTc n {n - 1} =
        -((2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * ((n - 5).factorial : ℚ)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  simp only [cayleyEig, Finset.sum_singleton]
  rw [cycleClassCard_pred (by omega)]
  unfold chiA chiB chiTc chiSgn chiT
  rw [ite_eq_left (even_pred_of_odd hn), ite_eq_right (by omega : n - 1 ≠ 2),
    ite_eq_right (by omega : n - 1 ≠ 3), cast_pred (by omega), factorial_five (by omega)]
  constructor <;> field_simp <;> ring

/-- **Conjecture 4.1 (Li–Xia–Zhou), proved.** "Suppose `n ≥ 7` is odd and
`{n-1} ⊆ I ⊆ {2, 3, …, n-1}`. Then
`λ_{(n-3,2,1)}^I < max{λ_{(n-1,1)}^I, λ_{(2^2,1^{n-4})}^I}`." -/
theorem conjecture_4_1 (n : ℕ) (I : Finset ℕ) (h : Admissible41 n I) :
    cayleyEig chiA n I < max (cayleyEig chiB n I) (cayleyEig chiTc n I) := by
  have hid := aux_identity41 n I h
  obtain ⟨hn, h7, hmem, hsub⟩ := h
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h7
  have hc1 : (0 : ℚ) < (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) :=
    mul_pos (by linarith) (by linarith)
  have hc2 : (0 : ℚ) < 3 * ((n : ℚ) - 3) := by linarith
  rw [lt_max_iff]
  by_cases hne : (I.filter (fun k => k ≤ n - 2)).Nonempty
  · have hpos : 0 < ∑ k ∈ I.filter (fun k => k ≤ n - 2), cycleClassCard n k * F41 n k := by
      apply Finset.sum_pos _ hne
      intro k hk
      rw [Finset.mem_filter] at hk
      have := Finset.mem_Icc.mp (hsub hk.1)
      exact mul_pos (cycleClassCard_pos (by omega) (by omega))
        (aux_F41_pos n k hn h7 (by omega) hk.2)
    by_contra hcon
    push Not at hcon
    obtain ⟨hb, ht⟩ := hcon
    nlinarith [mul_nonneg hc1.le (sub_nonneg.mpr hb), mul_nonneg hc2.le (sub_nonneg.mpr ht),
      mul_pos hc2 hpos]
  · have hI : I = {n - 1} := by
      ext k
      rw [Finset.mem_singleton]
      constructor
      · intro hk
        have := Finset.mem_Icc.mp (hsub hk)
        by_contra hk1
        exact hne ⟨k, Finset.mem_filter.mpr ⟨hk, by omega⟩⟩
      · rintro rfl
        exact hmem
    subst hI
    right
    have h2 := (aux_singleton41 n hn h7).2
    have hf : (0 : ℚ) < ((n - 5).factorial : ℚ) := by positivity
    nlinarith [mul_pos hc1 hf]

/-- Theorem 1, Part 1 (exact signed identity), with `D₁ = λ_A - λ_B`, `D₂ = λ_A - λ_{Tc}`:
`(2n-5)(n-5) D₁ + 3(n-3) D₂ = -3(n-3) ∑_{k ∈ I, k ≤ n-2} w_k F_k`. -/
theorem conjecture_4_1_identity (n : ℕ) (I : Finset ℕ) (h : Admissible41 n I) :
    (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * (cayleyEig chiA n I - cayleyEig chiB n I) +
        3 * ((n : ℚ) - 3) * (cayleyEig chiA n I - cayleyEig chiTc n I) =
      -(3 * ((n : ℚ) - 3)) *
        ∑ k ∈ I.filter (fun k => k ≤ n - 2), cycleClassCard n k * F41 n k := by
  exact aux_identity41 n I h

/-- Theorem 1, Part 2 (boundary cancellation): `F_{n-1} = 0` for odd `n ≥ 7`. -/
theorem F41_boundary (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) : F41 n (n - 1) = 0 := by
  exact aux_F41_boundary n hn h7

/-- Theorem 1, Part 2 (strict positivity): `F_k > 0` for odd `n ≥ 7` and `2 ≤ k ≤ n-2`. -/
theorem F41_pos (n k : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ n - 2) :
    0 < F41 n k := by
  exact aux_F41_pos n k hn h7 hk2 hk

/-- Theorem 1, Part 3 (singleton case `I = {n-1}`):
`D₁ = 3(n-3)(n-5)!` and `D₂ = -(2n-5)(n-5)(n-5)!`. -/
theorem conjecture_4_1_singleton (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    cayleyEig chiA n {n - 1} - cayleyEig chiB n {n - 1} =
        3 * ((n : ℚ) - 3) * ((n - 5).factorial : ℚ) ∧
      cayleyEig chiA n {n - 1} - cayleyEig chiTc n {n - 1} =
        -((2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * ((n - 5).factorial : ℚ)) := by
  exact aux_singleton41 n hn h7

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

/-! ## Conjecture 6.1: termwise identities -/

/-- `|C(n, 2)| = n(n-1)/2`. -/
lemma cycleClassCard_two {n : ℕ} (h : 2 ≤ n) :
    cycleClassCard n 2 = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have e : Nat.descFactorial n 2 = n * (n - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
    simp only [Nat.sub_zero, mul_one]
    ring
  unfold cycleClassCard
  rw [e, Nat.cast_mul, cast_pred (by omega)]
  norm_num

/-- `|C(n,k)| (1 - e_k) = n(n-3)(n-4)! s_k` for `3 ≤ k ≤ n - 2`. -/
lemma mid_one_sub {n k : ℕ} (h7 : 7 ≤ n) (hk3 : 3 ≤ k) (hk : k ≤ n - 2) :
    cycleClassCard n k * (1 - chiH n k) =
      (n : ℚ) * ((n : ℚ) - 3) * (((n - 4).factorial : ℚ) * tieTerm n k) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  have hf : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [cycleClassCard_eq (by omega), factorial_four (by omega)]
  unfold chiH tieTerm
  rw [ite_eq_right (by omega : k ≠ 2)]
  field_simp
  ring

/-- `|C(n,k)| (e_k - t_k) = 2 (n-4)! s_k` for `3 ≤ k ≤ n - 2`. -/
lemma mid_H_sub_T {n k : ℕ} (h7 : 7 ≤ n) (hk3 : 3 ≤ k) (hk : k ≤ n - 2) :
    cycleClassCard n k * (chiH n k - chiT n k) =
      2 * (((n - 4).factorial : ℚ) * tieTerm n k) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  have hf : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [cycleClassCard_eq (by omega), factorial_four (by omega)]
  unfold chiH chiT tieTerm
  rw [ite_eq_right (by omega : k ≠ 2)]
  field_simp
  ring

lemma two_one_sub {n : ℕ} (h7 : 7 ≤ n) : cycleClassCard n 2 * (1 - chiH n 2) = 2 * n := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  rw [cycleClassCard_two (by omega)]
  unfold chiH
  rw [ite_eq_left rfl]
  push_cast
  field_simp
  ring

lemma two_T_sub_H {n : ℕ} (h7 : 7 ≤ n) : cycleClassCard n 2 * (chiT n 2 - chiH n 2) = 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  rw [cycleClassCard_two (by omega)]
  unfold chiH chiT
  rw [ite_eq_left rfl]
  push_cast
  field_simp
  ring

/-- The three candidate differences, term by term, for `2 ≤ k ≤ n - 2`. -/
lemma term61 {n k : ℕ} (hn : Odd n) (h7 : 7 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ n - 2) :
    (cycleClassCard n k * chiHc n k - cycleClassCard n k * chiSgn n k =
        (n : ℚ) * ((n : ℚ) - 3) * ((n - 4).factorial : ℚ) *
            ((if Even k ∧ 4 ≤ k ∧ k ≤ n - 3 then tieTerm n k else 0) -
              (if Odd k ∧ 3 ≤ k ∧ k ≤ n - 2 then tieTerm n k else 0)) +
          2 * (n : ℚ) * (if k = 2 then 1 else 0)) ∧
      (cycleClassCard n k * chiHc n k - cycleClassCard n k * chiH n k =
        -2 * (if Even k ∧ 2 ≤ k ∧ k ≤ n - 3 then cycleClassCard n k * chiH n k else 0)) ∧
      (cycleClassCard n k * chiHc n k - cycleClassCard n k * chiTc n k =
        -2 * ((n - 4).factorial : ℚ) *
            ((if Even k ∧ 4 ≤ k ∧ k ≤ n - 3 then tieTerm n k else 0) -
              (if Odd k ∧ 3 ≤ k ∧ k ≤ n - 2 then tieTerm n k else 0)) +
          2 * (if k = 2 then 1 else 0)) := by
  obtain ⟨s, hs⟩ := hn
  unfold chiHc chiTc chiSgn
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
  · have ha := two_one_sub h7
    have hb := two_T_sub_H h7
    rw [ite_eq_right (show ¬ (Even 2 ∧ 4 ≤ 2 ∧ 2 ≤ n - 3) from fun h => absurd h.2.1 (by norm_num)),
      ite_eq_right (show ¬ (Odd 2 ∧ 3 ≤ 2 ∧ 2 ≤ n - 2) from fun h => absurd h.2.1 (by norm_num)),
      ite_eq_left (rfl : (2 : ℕ) = 2),
      ite_eq_left (show Even 2 ∧ 2 ≤ 2 ∧ 2 ≤ n - 3 from ⟨even_two, le_rfl, by omega⟩),
      ite_eq_left even_two]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ha
    · ring
    · linear_combination hb
  · have ha := mid_one_sub h7 hk3 hk
    have hb := mid_H_sub_T h7 hk3 hk
    rw [ite_eq_right (by omega : k ≠ 2)]
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨r, hr⟩ := id he
      have hk' : k ≤ n - 3 := by omega
      rw [ite_eq_left he, ite_eq_left ⟨he, by omega, hk'⟩, ite_eq_right (fun h => Nat.not_odd_iff_even.mpr he h.1),
        ite_eq_left ⟨he, by omega, hk'⟩]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination ha
      · ring
      · linear_combination (-1 : ℚ) * hb
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      rw [ite_eq_right hne, ite_eq_right (fun h => hne h.1), ite_eq_left ⟨ho, hk3, hk⟩,
        ite_eq_right (fun h => hne h.1)]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (-1 : ℚ) * ha
      · ring
      · linear_combination hb

/-- The contribution of the two forced classes `k = n - 1` and `k = n`. -/
lemma bdry61 {n : ℕ} (hn : Odd n) (h7 : 7 ≤ n) :
    (cycleClassCard n (n - 1) * chiHc n (n - 1) - cycleClassCard n (n - 1) * chiSgn n (n - 1)) +
        (cycleClassCard n n * chiHc n n - cycleClassCard n n * chiSgn n n) =
      (n : ℚ) * ((n : ℚ) - 3) * ((n - 4).factorial : ℚ) ∧
    (cycleClassCard n (n - 1) * chiHc n (n - 1) - cycleClassCard n (n - 1) * chiH n (n - 1)) +
        (cycleClassCard n n * chiHc n n - cycleClassCard n n * chiH n n) = 0 ∧
    (cycleClassCard n (n - 1) * chiHc n (n - 1) - cycleClassCard n (n - 1) * chiTc n (n - 1)) +
        (cycleClassCard n n * chiHc n n - cycleClassCard n n * chiTc n n) =
      -2 * ((n - 4).factorial : ℚ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nz_facts h7
  rw [cycleClassCard_pred (by omega), cycleClassCard_self, factorial_four (by omega)]
  unfold chiHc chiTc chiSgn chiH chiT
  rw [ite_eq_left (even_pred_of_odd hn), ite_eq_right (Nat.not_even_iff_odd.mpr hn),
    ite_eq_right (by omega : n - 1 ≠ 2), ite_eq_right (by omega : n ≠ 2), cast_pred (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## Conjecture 6.1: assembling the sums over `I` -/

lemma sum_split61 {n : ℕ} {I : Finset ℕ} (h7 : 7 ≤ n) (hn1 : n - 1 ∈ I) (hn : n ∈ I)
    (hsub : I ⊆ Finset.Icc 2 n) (f : ℕ → ℚ) :
    ∑ k ∈ I, f k = f (n - 1) + f n + ∑ k ∈ I.filter (fun k => k ≤ n - 2), f k := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun k => k ≤ n - 2)]
  have e : I.filter (fun k => ¬ k ≤ n - 2) = {n - 1, n} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hk2⟩
      have := Finset.mem_Icc.mp (hsub hk)
      omega
    · rintro (rfl | rfl)
      · exact ⟨hn1, by omega⟩
      · exact ⟨hn, by omega⟩
  rw [e, Finset.sum_pair (by omega)]
  ring

lemma assemble61 {n : ℕ} {I : Finset ℕ} (h7 : 7 ≤ n) (hn1 : n - 1 ∈ I) (hn : n ∈ I)
    (hsub : I ⊆ Finset.Icc 2 n) (g t : ℕ → ℚ) (c : ℚ) (hb : g (n - 1) + g n = c)
    (ht : ∀ k, 2 ≤ k → k ≤ n - 2 → g k = t k) :
    ∑ k ∈ I, g k = c + ∑ k ∈ I.filter (fun k => k ≤ n - 2), t k := by
  rw [sum_split61 h7 hn1 hn hsub g, hb]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_filter] at hk
  exact ht k (Finset.mem_Icc.mp (hsub hk.1)).1 hk.2

lemma sum_filter_J {n : ℕ} {I : Finset ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ k, p k → k ≤ n - 2) (f : ℕ → ℚ) :
    ∑ k ∈ I.filter p, f k =
      ∑ k ∈ I.filter (fun k => k ≤ n - 2), (if p k then f k else 0) := by
  rw [← Finset.sum_filter, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro k _
  exact ⟨fun h => ⟨hp k h, h⟩, fun h => h.2⟩

lemma delta_J {n : ℕ} {I : Finset ℕ} (h7 : 7 ≤ n) :
    (if 2 ∈ I then (1 : ℚ) else 0) =
      ∑ k ∈ I.filter (fun k => k ≤ n - 2), (if k = 2 then (1 : ℚ) else 0) := by
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, show 2 ≤ n - 2 by omega, and_true]

lemma aux_differences (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I - cayleyEig chiSgn n I =
        (n : ℚ) * ((n : ℚ) - 3) * V61 n I + 2 * (n : ℚ) * (if 2 ∈ I then 1 else 0) ∧
      cayleyEig chiHc n I - cayleyEig chiH n I = -2 * P61 n I ∧
      cayleyEig chiHc n I - cayleyEig chiTc n I =
        -2 * V61 n I + 2 * (if 2 ∈ I then 1 else 0) := by
  obtain ⟨hn, h7, hn1, hnI, hsub⟩ := h
  have hO := sum_filter_J (n := n) (I := I) (fun k => Odd k ∧ 3 ≤ k ∧ k ≤ n - 2)
    (fun k hk => hk.2.2) (tieTerm n)
  have hE := sum_filter_J (n := n) (I := I) (fun k => Even k ∧ 4 ≤ k ∧ k ≤ n - 3)
    (fun k hk => by omega) (tieTerm n)
  have hP := sum_filter_J (n := n) (I := I) (fun k => Even k ∧ 2 ≤ k ∧ k ≤ n - 3)
    (fun k hk => by omega) (fun k => cycleClassCard n k * chiH n k)
  have hδ := delta_J (I := I) h7
  have hb := bdry61 hn h7
  unfold V61 P61 cayleyEig
  rw [hO, hE, hP, hδ]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib, assemble61 h7 hn1 hnI hsub _ _ _ hb.1
      (fun k hk2 hk => (term61 hn h7 hk2 hk).1)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rw [← Finset.sum_sub_distrib, assemble61 h7 hn1 hnI hsub _ _ _ hb.2.1
      (fun k hk2 hk => (term61 hn h7 hk2 hk).2.1)]
    simp only [← Finset.mul_sum]
    ring
  · rw [← Finset.sum_sub_distrib, assemble61 h7 hn1 hnI hsub _ _ _ hb.2.2
      (fun k hk2 hk => (term61 hn h7 hk2 hk).2.2)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

/-! ## Conjecture 6.1: integrality and signs -/

lemma sum_int (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ k ∈ s, ∃ z : ℤ, f k = z) :
    ∃ z : ℤ, ∑ k ∈ s, f k = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z1, hz1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨z2, hz2⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    exact ⟨z1 + z2, by rw [Finset.sum_insert ha, hz1, hz2]; push_cast; ring⟩

lemma nat_of_int_nonneg {x : ℚ} (z : ℤ) (hz : x = z) (h0 : 0 ≤ x) : ∃ m : ℕ, x = m := by
  have hz0 : (0 : ℚ) ≤ z := hz ▸ h0
  have hz0' : 0 ≤ z := by exact_mod_cast hz0
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hz0').symm

lemma cycleClassCard_int {n k : ℕ} (hk : 1 ≤ k) : ∃ z : ℤ, cycleClassCard n k = z := by
  refine ⟨((k - 1).factorial * n.choose k : ℕ), ?_⟩
  unfold cycleClassCard
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp

/-- `(n-4)! s_k ∈ ℤ` for `3 ≤ k ≤ n - 2`. -/
lemma W_tie_int {n k : ℕ} (h7 : 7 ≤ n) (hk3 : 3 ≤ k) (hk : k ≤ n - 2) :
    ∃ z : ℤ, ((n - 4).factorial : ℚ) * tieTerm n k = z := by
  unfold tieTerm
  rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
  · refine ⟨2, ?_⟩
    have e : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
      rw [show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ]
    have h3 : (n : ℚ) - 3 ≠ 0 := (nz_facts h7).2.2.2.1
    have hf : ((n - 4).factorial : ℚ) ≠ 0 := by positivity
    rw [e, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  · refine ⟨(2 * (n : ℤ) - k - 3) * ((n - 4).descFactorial (k - 4) : ℕ), ?_⟩
    have e : (n - k).factorial * (n - 4).descFactorial (k - 4) = (n - 4).factorial := by
      rw [show n - k = (n - 4) - (k - 4) by omega]
      exact Nat.factorial_mul_descFactorial (by omega)
    have e' : ((n - k).factorial : ℚ) * ((n - 4).descFactorial (k - 4) : ℚ) =
        ((n - 4).factorial : ℚ) := by exact_mod_cast e
    have hf : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    rw [← e']
    push_cast
    field_simp

lemma chiH_pos {n k : ℕ} (h7 : 7 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ n - 3) : 0 < chiH n k := by
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h7
  have hK : (k : ℚ) + 3 ≤ n := by exact_mod_cast (by omega : k + 3 ≤ n)
  unfold chiH
  apply div_pos _ (mul_pos (by linarith) (by linarith))
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
  · rw [ite_eq_left rfl]
    push_cast
    nlinarith
  · rw [ite_eq_right (by omega : k ≠ 2)]
    have a : (2 : ℚ) ≤ (n : ℚ) - k - 1 := by linarith
    nlinarith

/-- Each summand of `P` is a positive integer. -/
lemma P_term {n k : ℕ} (h7 : 7 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ n - 3)
    (he : Even k) :
    0 < cycleClassCard n k * chiH n k ∧ ∃ z : ℤ, cycleClassCard n k * chiH n k = z := by
  refine ⟨mul_pos (cycleClassCard_pos (by omega) (by omega)) (chiH_pos h7 hk2 hk), ?_⟩
  obtain ⟨zw, hzw⟩ := cycleClassCard_int (n := n) (k := k) (by omega)
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
  · refine ⟨zw - 2 * n, ?_⟩
    have := two_one_sub h7
    push_cast
    linear_combination hzw - this
  · obtain ⟨zs, hzs⟩ := W_tie_int h7 hk3 (by omega)
    have := mid_one_sub h7 hk3 (by omega)
    refine ⟨zw - n * (n - 3) * zs, ?_⟩
    push_cast
    rw [hzs] at this
    linear_combination hzw - this

lemma aux_integrality (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    (∃ z : ℤ, V61 n I = z) ∧ (∃ m : ℕ, P61 n I = m) ∧
      (P61 n I = 0 ↔ ∀ k ∈ I, Even k → n - 3 < k) := by
  obtain ⟨hn, h7, hn1, hnI, hsub⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨zo, hzo⟩ := sum_int (I.filter (fun k => Odd k ∧ 3 ≤ k ∧ k ≤ n - 2))
      (fun k => ((n - 4).factorial : ℚ) * tieTerm n k) (by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact W_tie_int h7 hk.2.2.1 hk.2.2.2)
    obtain ⟨ze, hze⟩ := sum_int (I.filter (fun k => Even k ∧ 4 ≤ k ∧ k ≤ n - 3))
      (fun k => ((n - 4).factorial : ℚ) * tieTerm n k) (by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact W_tie_int h7 (by omega) (by omega))
    refine ⟨((n - 4).factorial : ℤ) - zo + ze, ?_⟩
    unfold V61
    rw [← Finset.mul_sum] at hzo hze
    push_cast
    linear_combination hzo * (-1 : ℚ) + hze
  · obtain ⟨z, hz⟩ := sum_int (I.filter (fun k => Even k ∧ 2 ≤ k ∧ k ≤ n - 3))
      (fun k => cycleClassCard n k * chiH n k) (by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact (P_term h7 hk.2.2.1 hk.2.2.2 hk.2.1).2)
    refine nat_of_int_nonneg z hz ?_
    apply Finset.sum_nonneg
    intro k hk
    rw [Finset.mem_filter] at hk
    exact (P_term h7 hk.2.2.1 hk.2.2.2 hk.2.1).1.le
  · unfold P61
    rw [Finset.sum_eq_zero_iff_of_nonneg (by
      intro k hk
      rw [Finset.mem_filter] at hk
      exact (P_term h7 hk.2.2.1 hk.2.2.2 hk.2.1).1.le)]
    constructor
    · intro h0 k hk he
      by_contra hle
      have hk2 := (Finset.mem_Icc.mp (hsub hk)).1
      have hmem : k ∈ I.filter (fun k => Even k ∧ 2 ≤ k ∧ k ≤ n - 3) :=
        Finset.mem_filter.mpr ⟨hk, he, hk2, by omega⟩
      exact (P_term h7 hk2 (by omega) he).1.ne' (h0 k hmem)
    · intro hall k hk
      rw [Finset.mem_filter] at hk
      exact absurd (hall k hk.1 hk.2.1) (by omega)

/-! ## Conjecture 6.1: consequences of the exact differences -/

lemma aux_weighted_average (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) (h2 : 2 ∉ I) :
    ((n : ℚ) - 1) * ((n : ℚ) - 2) * cayleyEig chiHc n I =
      (n : ℚ) * ((n : ℚ) - 3) * cayleyEig chiTc n I + 2 * cayleyEig chiSgn n I := by
  obtain ⟨h0, h1, h2', h3, h4⟩ := nz_facts h.2.1
  unfold cayleyEig
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk2 : k ≠ 2 := fun e => h2 (e ▸ hk)
  unfold chiHc chiTc chiH chiT
  rw [ite_eq_right hk2]
  field_simp
  ring

lemma aux_weak (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I ≤ max61 n I := by
  obtain ⟨-, ⟨m, hm⟩, -⟩ := aux_integrality n I h
  have d := (aux_differences n I h).2.1
  have hle : cayleyEig chiHc n I ≤ cayleyEig chiH n I := by
    have : (0 : ℚ) ≤ m := by positivity
    linarith
  unfold max61
  exact le_max_of_le_left (le_max_of_le_right hle)

lemma noeven_two {n : ℕ} {I : Finset ℕ} (h7 : 7 ≤ n) (hno : ∀ k ∈ I, Even k → n - 3 < k) :
    2 ∉ I :=
  fun h2 => absurd (hno 2 h2 even_two) (by omega)

lemma noeven_odd {n : ℕ} {I : Finset ℕ} (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k) {k : ℕ} (hk : k ∈ I) (hkn : k ≤ n - 2) :
    Odd k ∧ 3 ≤ k := by
  have hk2 := (Finset.mem_Icc.mp (h.2.2.2.2 hk)).1
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    have := hno k hk he
    obtain ⟨r, hr⟩ := he
    obtain ⟨s, hs⟩ := h.1
    omega
  · refine ⟨ho, ?_⟩
    obtain ⟨r, hr⟩ := ho
    omega

lemma V_noeven {n : ℕ} {I : Finset ℕ} (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k) :
    V61 n I = ((n - 4).factorial : ℚ) * (1 - tieSum n (I.filter (fun k => k ≤ n - 2))) := by
  have he : I.filter (fun k => Even k ∧ 4 ≤ k ∧ k ≤ n - 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk hke
    have := hno k hk hke.1
    obtain ⟨-, -, h3⟩ := hke
    omega
  have ho : I.filter (fun k => Odd k ∧ 3 ≤ k ∧ k ≤ n - 2) = I.filter (fun k => k ≤ n - 2) := by
    apply Finset.filter_congr
    intro k hk
    constructor
    · exact fun h' => h'.2.2
    · intro hkn
      obtain ⟨h1, h2⟩ := noeven_odd h hno hk hkn
      exact ⟨h1, h2, hkn⟩
  unfold V61 tieSum
  rw [he, ho, Finset.sum_empty, add_zero]

lemma noeven_eigs {n : ℕ} {I : Finset ℕ} (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k) :
    cayleyEig chiHc n I - cayleyEig chiSgn n I = (n : ℚ) * ((n : ℚ) - 3) *
        (((n - 4).factorial : ℚ) * (1 - tieSum n (I.filter (fun k => k ≤ n - 2)))) ∧
      cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiHc n I - cayleyEig chiTc n I =
        -2 * (((n - 4).factorial : ℚ) * (1 - tieSum n (I.filter (fun k => k ≤ n - 2)))) := by
  obtain ⟨d1, d2, d3⟩ := aux_differences n I h
  have h2 : 2 ∉ I := noeven_two h.2.1 hno
  have hP : P61 n I = 0 := (aux_integrality n I h).2.2.mpr hno
  rw [ite_eq_right h2, V_noeven h hno] at d1 d3
  rw [hP] at d2
  refine ⟨by linear_combination d1, by linear_combination d2, by linear_combination d3⟩

lemma sub_iff_noeven {n : ℕ} {I : Finset ℕ} (h : Admissible61 n I) :
    I ⊆ insert (n - 1) (insert n ((Finset.Icc 3 (n - 2)).filter (fun k => Odd k))) ↔
      ∀ k ∈ I, Even k → n - 3 < k := by
  have h7 := h.2.1
  constructor
  · intro hs k hk he
    have hk' := hs hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hk'
    rcases hk' with e | e | ⟨-, ho⟩
    · omega
    · omega
    · exact absurd ho (Nat.not_odd_iff_even.mpr he)
  · intro hno k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    have hk' := Finset.mem_Icc.mp (h.2.2.2.2 hk)
    by_cases hkn : k ≤ n - 2
    · obtain ⟨ho, h3⟩ := noeven_odd h hno hk hkn
      exact Or.inr (Or.inr ⟨⟨h3, hkn⟩, ho⟩)
    · rcases (by omega : k = n - 1 ∨ k = n) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)

/-- With no even class `≤ n - 3` and `S(O) = 1`, the four candidates coincide. -/
lemma tie_of_S1 {n : ℕ} {I : Finset ℕ} (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k) (hS : tieSum n (I.filter (fun k => k ≤ n - 2)) = 1) :
    cayleyEig chiSgn n I = cayleyEig chiHc n I ∧ cayleyEig chiH n I = cayleyEig chiHc n I ∧
      cayleyEig chiTc n I = cayleyEig chiHc n I := by
  obtain ⟨e1, e2, e3⟩ := noeven_eigs h hno
  rw [hS, sub_self, mul_zero, mul_zero] at e1 e3
  exact ⟨by linarith, e2.symm, by linarith⟩

lemma aux_tie_iff (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I = max61 n I ↔
      (I ⊆ insert (n - 1) (insert n ((Finset.Icc 3 (n - 2)).filter (fun k => Odd k))) ∧
        tieSum n (I.filter (fun k => k ≤ n - 2)) = 1) := by
  rw [sub_iff_noeven h]
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h.2.1
  have hc : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 3) := mul_pos (by linarith) (by linarith)
  have hW : (0 : ℚ) < ((n - 4).factorial : ℚ) := by positivity
  constructor
  · intro htie
    have hsgn : cayleyEig chiSgn n I ≤ cayleyEig chiHc n I := by
      rw [htie]; unfold max61; exact le_max_of_le_left (le_max_left _ _)
    have hT : cayleyEig chiTc n I ≤ cayleyEig chiHc n I := by
      rw [htie]; unfold max61; exact le_max_right _ _
    have hH : cayleyEig chiH n I ≤ cayleyEig chiHc n I := by
      rw [htie]; unfold max61; exact le_max_of_le_left (le_max_right _ _)
    have d2 := (aux_differences n I h).2.1
    obtain ⟨-, ⟨m, hm⟩, hP0⟩ := aux_integrality n I h
    have hm0 : P61 n I = 0 := by
      have : (0 : ℚ) ≤ m := by positivity
      linarith
    have hno : ∀ k ∈ I, Even k → n - 3 < k := hP0.mp hm0
    refine ⟨hno, ?_⟩
    obtain ⟨e1, -, e3⟩ := noeven_eigs h hno
    have hV : ((n - 4).factorial : ℚ) * (1 - tieSum n (I.filter (fun k => k ≤ n - 2))) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hV with h0 | h0
    · linarith
    · linarith
  · rintro ⟨hno, hS⟩
    obtain ⟨e1, e2, e3⟩ := tie_of_S1 h hno hS
    unfold max61
    rw [e1, e2, e3]
    simp

lemma aux_classify_even (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (he : ∃ k ∈ I, Even k ∧ k ≤ n - 3) :
    cayleyEig chiHc n I < cayleyEig chiH n I := by
  obtain ⟨k, hk, hev, hle⟩ := he
  have d2 := (aux_differences n I h).2.1
  have hk2 := (Finset.mem_Icc.mp (h.2.2.2.2 hk)).1
  have hP : 0 < P61 n I := by
    unfold P61
    apply Finset.sum_pos
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact (P_term h.2.1 hj.2.2.1 hj.2.2.2 hj.2.1).1
    · exact ⟨k, Finset.mem_filter.mpr ⟨hk, hev, hk2, hle⟩⟩
  linarith

lemma aux_classify_lt (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : tieSum n (I.filter (fun k => k ≤ n - 2)) < 1) :
    cayleyEig chiSgn n I < cayleyEig chiHc n I ∧ cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiH n I < cayleyEig chiTc n I := by
  obtain ⟨e1, e2, e3⟩ := noeven_eigs h hno
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h.2.1
  have hc : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 3) := mul_pos (by linarith) (by linarith)
  have hW : (0 : ℚ) < ((n - 4).factorial : ℚ) := by positivity
  have hV : (0 : ℚ) < ((n - 4).factorial : ℚ) * (1 - tieSum n (I.filter (fun k => k ≤ n - 2))) :=
    mul_pos hW (by linarith)
  have := mul_pos hc hV
  refine ⟨by linarith, e2, by rw [← e2]; linarith⟩

lemma aux_classify_gt (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : 1 < tieSum n (I.filter (fun k => k ≤ n - 2))) :
    cayleyEig chiTc n I < cayleyEig chiHc n I ∧ cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiH n I < cayleyEig chiSgn n I := by
  obtain ⟨e1, e2, e3⟩ := noeven_eigs h hno
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h.2.1
  have hc : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 3) := mul_pos (by linarith) (by linarith)
  have hW : (0 : ℚ) < ((n - 4).factorial : ℚ) := by positivity
  have hV : ((n - 4).factorial : ℚ) * (1 - tieSum n (I.filter (fun k => k ≤ n - 2))) < 0 :=
    mul_neg_of_pos_of_neg hW (by linarith)
  have := mul_neg_of_pos_of_neg hc hV
  refine ⟨by linarith, e2, by rw [← e2]; linarith⟩

lemma aux_even_gap (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hlt : cayleyEig chiHc n I < max61 n I) :
    ∃ m : ℕ, 1 ≤ m ∧ max61 n I - cayleyEig chiHc n I = 2 * (m : ℚ) := by
  obtain ⟨d1, d2, d3⟩ := aux_differences n I h
  obtain ⟨⟨zV, hzV⟩, ⟨mP, hmP⟩, -⟩ := aux_integrality n I h
  obtain ⟨s, hs⟩ := h.1
  have hn : (n : ℚ) = 2 * s + 1 := by rw [hs]; push_cast; ring
  rw [hzV] at d1 d3
  rw [hmP] at d2
  rw [hn] at d1
  have key : ∃ z : ℤ, max61 n I - cayleyEig chiHc n I = 2 * z := by
    unfold max61
    have hδ : ∃ δ : ℤ, (if 2 ∈ I then (1 : ℚ) else 0) = δ := by
      by_cases h2 : 2 ∈ I
      · exact ⟨1, by rw [ite_eq_left h2]; norm_num⟩
      · exact ⟨0, by rw [ite_eq_right h2]; norm_num⟩
    obtain ⟨δ, hδ⟩ := hδ
    rw [hδ] at d1 d3
    rcases max_choice (max (cayleyEig chiSgn n I) (cayleyEig chiH n I)) (cayleyEig chiTc n I)
      with e | e
    · rw [e]
      rcases max_choice (cayleyEig chiSgn n I) (cayleyEig chiH n I) with e' | e'
      · rw [e']
        refine ⟨-((2 * s + 1) * (s - 1) * zV) - (2 * s + 1) * δ, ?_⟩
        push_cast
        linear_combination -d1
      · rw [e']
        refine ⟨mP, ?_⟩
        push_cast
        linear_combination -d2
    · rw [e]
      refine ⟨zV - δ, ?_⟩
      push_cast
      linear_combination -d3
  obtain ⟨z, hz⟩ := key
  have hz1 : 1 ≤ z := by
    have h1 : (0 : ℚ) < 2 * z := by rw [← hz]; linarith
    have h2 : (0 : ℚ) < z := by linarith
    have h3 : 0 < z := by exact_mod_cast h2
    omega
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hz]
  have : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [this]

/-! ## Conjecture 6.1: the counterexample at `n = 23` -/

lemma eig23_sgn : cayleyEig chiSgn 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiSgn, Nat.descFactorial_succ, Nat.factorial]
  norm_num

lemma eig23_H : cayleyEig chiH 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiH, Nat.descFactorial_succ, Nat.factorial]
  norm_num

lemma eig23_Hc : cayleyEig chiHc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiHc, chiSgn, chiH, Nat.descFactorial_succ,
    Nat.factorial]
  norm_num

lemma eig23_Tc : cayleyEig chiTc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiTc, chiSgn, chiT, Nat.descFactorial_succ,
    Nat.factorial]
  norm_num

lemma aux_counterexample_23 :
    Admissible61 23 {19, 22, 23} ∧
      cayleyEig chiSgn 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiH 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiHc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiTc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      875 * (Nat.factorial 18 : ℚ) = 5602076992512000000 ∧
      ¬ (cayleyEig chiHc 23 {19, 22, 23} < max61 23 {19, 22, 23}) := by
  refine ⟨by unfold Admissible61; decide, eig23_sgn, eig23_H, eig23_Hc, eig23_Tc,
    by norm_num [Nat.factorial], ?_⟩
  unfold max61
  rw [eig23_sgn, eig23_H, eig23_Hc, eig23_Tc]
  simp

/-! ## Conjecture 6.1: no tie for `n ≤ 21`, a unique tie at `n = 23` -/

lemma tieTerm_pos {n k : ℕ} (hk : k + 2 ≤ n) : 0 < tieTerm n k := by
  unfold tieTerm
  have : (k : ℚ) + 2 ≤ n := by exact_mod_cast hk
  exact div_pos (by linarith) (by positivity)

/-- `S` over every odd `k ∈ [3, n-4]` stays below `1` for odd `7 ≤ n ≤ 21` (exact rationals). -/
lemma tail21 (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (h21 : n ≤ 21) :
    tieSum n ((Finset.Icc 3 (n - 4)).filter (fun k => Odd k)) < 1 := by
  interval_cases n <;> first
    | (exfalso; revert hn; decide)
    | (simp [tieSum, tieTerm, Finset.sum_filter, Finset.sum_Icc_succ_top, Nat.factorial]; norm_num)

/-- At `n = 23`, `S` over every odd `k ∈ [3, 17]` stays below `1` (exact rationals). -/
lemma tail23 : tieSum 23 ((Finset.Icc 3 17).filter (fun k => Odd k)) < 1 := by
  rw [show (Finset.Icc 3 17).filter (fun k => Odd k) = {3, 5, 7, 9, 11, 13, 15, 17} by decide]
  simp [tieSum, tieTerm, Nat.factorial]
  norm_num

lemma O_sub {n : ℕ} {I : Finset ℕ} (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k) (hm : n - 2 ∉ I) :
    I.filter (fun k => k ≤ n - 2) ⊆ (Finset.Icc 3 (n - 4)).filter (fun k => Odd k) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  obtain ⟨ho, h3⟩ := noeven_odd h hno hk.1 hk.2
  have hkn : k ≠ n - 2 := fun e => hm (e ▸ hk.1)
  refine ⟨Finset.mem_Icc.mpr ⟨h3, ?_⟩, ho⟩
  obtain ⟨r, hr⟩ := ho
  obtain ⟨s, hs⟩ := h.1
  omega

lemma aux_strict_le_21 (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) (h21 : n ≤ 21) :
    cayleyEig chiHc n I < max61 n I := by
  rcases lt_or_eq_of_le (aux_weak n I h) with hlt | heq
  · exact hlt
  exfalso
  obtain ⟨hs, hS⟩ := (aux_tie_iff n I h).mp heq
  have hno := (sub_iff_noeven h).mp hs
  have h7 := h.2.1
  unfold tieSum at hS
  by_cases hm : n - 2 ∈ I
  · have hmem : n - 2 ∈ I.filter (fun k => k ≤ n - 2) := Finset.mem_filter.mpr ⟨hm, le_rfl⟩
    have hle := Finset.single_le_sum (f := tieTerm n)
      (fun k hk => (tieTerm_pos (by have := (Finset.mem_filter.mp hk).2; omega)).le) hmem
    have hval : tieTerm n (n - 2) = (2 * (n : ℚ) - ((n : ℚ) - 2) - 3) / 2 := by
      unfold tieTerm
      rw [show n - (n - 2) = 2 by omega, Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num [Nat.factorial]
    have hN : (7 : ℚ) ≤ n := by exact_mod_cast h7
    linarith
  · have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := tieTerm n) (O_sub h hno hm)
      (fun k hk _ => (tieTerm_pos
        (by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1; omega)).le)
    have ht := tail21 n h.1 h7 h21
    unfold tieSum at ht
    linarith

lemma aux_unique_23 (I : Finset ℕ) (h : Admissible61 23 I) :
    cayleyEig chiHc 23 I = max61 23 I ↔ I = {19, 22, 23} := by
  constructor
  · intro heq
    obtain ⟨hs, hS⟩ := (aux_tie_iff 23 I h).mp heq
    have hno := (sub_iff_noeven h).mp hs
    have hO : ∀ k ∈ I.filter (fun k => k ≤ 23 - 2), Odd k ∧ 3 ≤ k ∧ k ≤ 21 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨a, b⟩ := noeven_odd h hno hk.1 hk.2
      exact ⟨a, b, by omega⟩
    have hpos : ∀ k ∈ I.filter (fun k => k ≤ 23 - 2), 0 ≤ tieTerm 23 k :=
      fun k hk => (tieTerm_pos (by have := (hO k hk).2.2; omega)).le
    unfold tieSum at hS
    have h21 : 21 ∉ I.filter (fun k => k ≤ 23 - 2) := by
      intro hm
      have := Finset.single_le_sum hpos hm
      have hv : tieTerm 23 21 = 11 := by unfold tieTerm; norm_num [Nat.factorial]
      linarith
    have h19 : 19 ∈ I.filter (fun k => k ≤ 23 - 2) := by
      by_contra hm
      have hsub : I.filter (fun k => k ≤ 23 - 2) ⊆ (Finset.Icc 3 17).filter (fun k => Odd k) := by
        intro k hk
        obtain ⟨a, b, c⟩ := hO k hk
        have h1 : k ≠ 19 := fun e => hm (e ▸ hk)
        have h2 : k ≠ 21 := fun e => h21 (e ▸ hk)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨b, ?_⟩, a⟩
        obtain ⟨r, hr⟩ := a
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := tieTerm 23) hsub
        (fun k hk _ => (tieTerm_pos
          (by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1; omega)).le)
      have ht := tail23
      unfold tieSum at ht
      linarith
    have hOeq : I.filter (fun k => k ≤ 23 - 2) = {19} := by
      rw [← Finset.add_sum_erase _ _ h19] at hS
      have hv : tieTerm 23 19 = 1 := by unfold tieTerm; norm_num [Nat.factorial]
      rw [hv] at hS
      have hrest : ∑ k ∈ (I.filter (fun k => k ≤ 23 - 2)).erase 19, tieTerm 23 k = 0 := by
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun k hk => hpos k (Finset.mem_of_mem_erase hk))] at hrest
      ext k
      rw [Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hne
        have h0 := hrest k (Finset.mem_erase.mpr ⟨hne, hk⟩)
        have h1 := tieTerm_pos (n := 23) (k := k) (by have := (hO k hk).2.2; omega)
        linarith
      · rintro rfl
        exact h19
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      have hk' := Finset.mem_Icc.mp (h.2.2.2.2 hk)
      by_cases hkn : k ≤ 23 - 2
      · have hm : k ∈ I.filter (fun k => k ≤ 23 - 2) := Finset.mem_filter.mpr ⟨hk, hkn⟩
        rw [hOeq, Finset.mem_singleton] at hm
        exact Or.inl hm
      · omega
    · rintro (rfl | rfl | rfl)
      · exact (Finset.mem_filter.mp h19).1
      · exact h.2.2.1
      · exact h.2.2.2.1
  · rintro rfl
    unfold max61
    rw [eig23_sgn, eig23_H, eig23_Hc, eig23_Tc]
    simp

/-- **Conjecture 6.1 (Li–Xia–Zhou) as printed, refuted.** The statement "Suppose `n ≥ 7` is
odd and `{n-1, n} ⊆ I ⊆ {2, 3, …, n}`. Then
`λ_{(3,1^{n-3})}^I < max{λ_{(1^n)}^I, λ_{(n-2,1^2)}^I, λ_{(2^2,1^{n-4})}^I}`" is false. -/
theorem conjecture_6_1_false :
    ¬ ∀ (n : ℕ) (I : Finset ℕ), Admissible61 n I → cayleyEig chiHc n I < max61 n I := by
  intro hall
  exact aux_counterexample_23.2.2.2.2.2.2 (hall 23 {19, 22, 23} aux_counterexample_23.1)

/-- Theorem 2, Part 1 (integrality): `V ∈ ℤ`, `P ∈ ℤ_{≥0}`, and `P = 0` iff `I` contains no
even integer `≤ n - 3`. -/
theorem conjecture_6_1_integrality (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    (∃ z : ℤ, V61 n I = z) ∧ (∃ m : ℕ, P61 n I = m) ∧
      (P61 n I = 0 ↔ ∀ k ∈ I, Even k → n - 3 < k) := by
  exact aux_integrality n I h

/-- Theorem 2, Part 2 (exact differences (B-i), (B-ii), (B-iii)), `δ = [2 ∈ I]`:
`λ_{Hc} - λ_{sgn} = n(n-3)V + 2nδ`, `λ_{Hc} - λ_H = -2P`, `λ_{Hc} - λ_{Tc} = -2V + 2δ`. -/
theorem conjecture_6_1_differences (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I - cayleyEig chiSgn n I =
        (n : ℚ) * ((n : ℚ) - 3) * V61 n I + 2 * (n : ℚ) * (if 2 ∈ I then 1 else 0) ∧
      cayleyEig chiHc n I - cayleyEig chiH n I = -2 * P61 n I ∧
      cayleyEig chiHc n I - cayleyEig chiTc n I =
        -2 * V61 n I + 2 * (if 2 ∈ I then 1 else 0) := by
  exact aux_differences n I h

/-- Theorem 2, Part 3 (weighted average): if `2 ∉ I` then
`(n-1)(n-2) λ_{Hc} = n(n-3) λ_{Tc} + 2 λ_{sgn}`. -/
theorem conjecture_6_1_weighted_average (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (h2 : 2 ∉ I) :
    ((n : ℚ) - 1) * ((n : ℚ) - 2) * cayleyEig chiHc n I =
      (n : ℚ) * ((n : ℚ) - 3) * cayleyEig chiTc n I + 2 * cayleyEig chiSgn n I := by
  exact aux_weighted_average n I h h2

/-- Theorem 2, Part 4 (weakened Conjecture 6.1 with `≤`). -/
theorem conjecture_6_1_weak (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I ≤ max61 n I := by
  exact aux_weak n I h

/-- Theorem 2, Part 4 (exact tie criterion): equality holds iff
`I = O ∪ {n-1, n}` with `O ⊆ {3, 5, …, n-2}` and `S(O) = 1`. -/
theorem conjecture_6_1_tie_iff (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I) :
    cayleyEig chiHc n I = max61 n I ↔
      (I ⊆ insert (n - 1) (insert n ((Finset.Icc 3 (n - 2)).filter (fun k => Odd k))) ∧
        tieSum n (I.filter (fun k => k ≤ n - 2)) = 1) := by
  exact aux_tie_iff n I h

/-- Theorem 2, Part 4 (four-way tie): at equality all four candidate eigenvalues coincide. -/
theorem conjecture_6_1_tie_four_way (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (htie : cayleyEig chiHc n I = max61 n I) :
    cayleyEig chiSgn n I = cayleyEig chiHc n I ∧ cayleyEig chiH n I = cayleyEig chiHc n I ∧
      cayleyEig chiTc n I = cayleyEig chiHc n I := by
  obtain ⟨hs, hS⟩ := (aux_tie_iff n I h).mp htie
  exact tie_of_S1 h ((sub_iff_noeven h).mp hs) hS

/-- Theorem 2, Part 4 (even gap): when the inequality is strict, the gap is a positive
even integer. -/
theorem conjecture_6_1_even_gap (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hlt : cayleyEig chiHc n I < max61 n I) :
    ∃ m : ℕ, 1 ≤ m ∧ max61 n I - cayleyEig chiHc n I = 2 * (m : ℚ) := by
  exact aux_even_gap n I h hlt

/-- Theorem 2, Part 5 (classification, even case): if `I` contains an even integer
`≤ n - 3` then `λ_{(3,1^{n-3})}^I < λ_{(n-2,1^2)}^I`. -/
theorem conjecture_6_1_classify_even (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (he : ∃ k ∈ I, Even k ∧ k ≤ n - 3) :
    cayleyEig chiHc n I < cayleyEig chiH n I := by
  exact aux_classify_even n I h he

/-- Theorem 2, Part 5 (classification, `S(O) < 1`):
`λ_{Tc} > λ_{Hc} = λ_H > λ_{sgn}`. -/
theorem conjecture_6_1_classify_lt (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : tieSum n (I.filter (fun k => k ≤ n - 2)) < 1) :
    cayleyEig chiSgn n I < cayleyEig chiHc n I ∧ cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiH n I < cayleyEig chiTc n I := by
  exact aux_classify_lt n I h hno hS

/-- Theorem 2, Part 5 (classification, `S(O) > 1`):
`λ_{sgn} > λ_{Hc} = λ_H > λ_{Tc}`. -/
theorem conjecture_6_1_classify_gt (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : 1 < tieSum n (I.filter (fun k => k ≤ n - 2))) :
    cayleyEig chiTc n I < cayleyEig chiHc n I ∧ cayleyEig chiHc n I = cayleyEig chiH n I ∧
      cayleyEig chiH n I < cayleyEig chiSgn n I := by
  exact aux_classify_gt n I h hno hS

/-- Theorem 2, Part 5 (classification, `S(O) = 1`): all four candidates are equal. -/
theorem conjecture_6_1_classify_eq (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (hno : ∀ k ∈ I, Even k → n - 3 < k)
    (hS : tieSum n (I.filter (fun k => k ≤ n - 2)) = 1) :
    cayleyEig chiSgn n I = cayleyEig chiHc n I ∧ cayleyEig chiH n I = cayleyEig chiHc n I ∧
      cayleyEig chiTc n I = cayleyEig chiHc n I := by
  exact tie_of_S1 h hno hS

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
  exact aux_counterexample_23

/-- Theorem 3, Part 2 (no tie below 23): for odd `7 ≤ n ≤ 21` the strict inequality of
Conjecture 6.1 holds for every admissible `I`. -/
theorem conjecture_6_1_strict_le_21 (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (h21 : n ≤ 21) :
    cayleyEig chiHc n I < max61 n I := by
  exact aux_strict_le_21 n I h h21

/-- Theorem 3, Part 2 (uniqueness at 23): among admissible `I` at `n = 23`, equality in
Conjecture 6.1 holds exactly for `I = {19, 22, 23}`. -/
theorem conjecture_6_1_unique_23 (I : Finset ℕ) (h : Admissible61 23 I) :
    cayleyEig chiHc 23 I = max61 23 I ↔ I = {19, 22, 23} := by
  exact aux_unique_23 I h

/-- Construction B3: `n_a = a! - a + 3`. -/
def familyN (a : ℕ) : ℕ :=
  a.factorial - a + 3

/-! ## Conjecture 6.1: the infinite family `n_a = a! - a + 3` -/

lemma fact_ge {a : ℕ} (h4 : 4 ≤ a) : 6 * a ≤ a.factorial := by
  have e : a * (a - 1).factorial = a.factorial := Nat.mul_factorial_pred (by omega)
  have h3 : (3 : ℕ).factorial = 6 := rfl
  have h6 : 6 ≤ (a - 1).factorial := by
    have := Nat.factorial_le (show 3 ≤ a - 1 by omega)
    rw [h3] at this
    exact this
  rw [← e]
  nlinarith

lemma familyN_facts {a : ℕ} (ha : Even a) (h4 : 4 ≤ a) :
    Odd (familyN a) ∧ 23 ≤ familyN a ∧ familyN a + a = a.factorial + 3 := by
  have h6 := fact_ge h4
  obtain ⟨u, hu⟩ : 2 ∣ a.factorial := Nat.dvd_factorial (by norm_num) (by omega)
  obtain ⟨r, hr⟩ := ha
  unfold familyN
  exact ⟨⟨u - r + 1, by omega⟩, by omega, by omega⟩

lemma aux_family (a : ℕ) (ha : Even a) (h4 : 4 ≤ a) :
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
  obtain ⟨hodd, h23, hsum⟩ := familyN_facts ha h4
  have h6 := fact_ge h4
  set N := familyN a with hN
  have hadm : Admissible61 N {N - a, N - 1, N} := by
    refine ⟨hodd, by omega, by simp, by simp, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hfilt : ({N - a, N - 1, N} : Finset ℕ).filter (fun k => k ≤ N - 2) = {N - a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hS : tieSum N {N - a} = 1 := by
    unfold tieSum tieTerm
    rw [Finset.sum_singleton, show N - (N - a) = a by omega, Nat.cast_sub (by omega : a ≤ N)]
    have hq : (N : ℚ) + a = a.factorial + 3 := by exact_mod_cast hsum
    have hf : (a.factorial : ℚ) ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hf]
    linarith
  have hno : ∀ k ∈ ({N - a, N - 1, N} : Finset ℕ), Even k → N - 3 < k := by
    intro k hk he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    obtain ⟨r, hr⟩ := he
    obtain ⟨s, hs⟩ := hodd
    obtain ⟨t, ht⟩ := ha
    omega
  obtain ⟨e1, e2, e3⟩ := tie_of_S1 hadm hno (by rw [hfilt]; exact hS)
  refine ⟨hodd, h23, hadm, hS, e1, e2, e3, ?_⟩
  unfold max61
  rw [e1, e2, e3]
  simp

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
  exact aux_family a ha h4

/-- Theorem 3, Part 3 (the family is strictly increasing): `n_a < n_{a+2}` for `a ≥ 4`. -/
theorem familyN_strictMono (a : ℕ) (h4 : 4 ≤ a) : familyN a < familyN (a + 2) := by
  unfold familyN
  have h1 := Nat.self_le_factorial a
  have hF := Nat.factorial_pos a
  have h2 : (a + 2).factorial = (a + 2) * (a + 1) * a.factorial := by
    show (a + 1 + 1).factorial = _
    rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
  have h30 : 30 ≤ (a + 2) * (a + 1) := by nlinarith
  have h3 : 30 * a.factorial ≤ (a + 2) * (a + 1) * a.factorial := Nat.mul_le_mul_right _ h30
  have h4' : 2 * a.factorial + 2 ≤ (a + 2).factorial := by rw [h2]; linarith
  omega

/-- Theorem 3 (headline): the strict inequality of Conjecture 6.1 fails for infinitely many
odd `n`. -/
theorem conjecture_6_1_fails_infinitely_often :
    Set.Infinite {n : ℕ | ∃ I : Finset ℕ, Admissible61 n I ∧
      ¬ (cayleyEig chiHc n I < max61 n I)} := by
  have hmono : StrictMono (fun b : ℕ => familyN (2 * b + 4)) := by
    apply strictMono_nat_of_lt_succ
    intro b
    show familyN (2 * b + 4) < familyN (2 * (b + 1) + 4)
    rw [show 2 * (b + 1) + 4 = 2 * b + 4 + 2 by ring]
    exact familyN_strictMono _ (by omega)
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro b
  have hf := conjecture_6_1_family (2 * b + 4) ⟨b + 2, by ring⟩ (by omega)
  rw [Set.mem_ofPred_eq]
  exact ⟨_, hf.2.2.1, hf.2.2.2.2.2.2.2⟩

end CayleyGraphsSecondEigenvalue
