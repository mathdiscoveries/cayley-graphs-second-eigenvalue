/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.
-/
module

public import CayleyGraphsSecondEigenvalue.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Supplement: two compared theorems and eleven supporting results

Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.

Two of the thirteen theorems below are selected in `comparator.json` and stated in
`Challenge.lean`:

* `conjecture_6_1_unique_23_count`: at `n = 23`, the set `{19, 22, 23}` is the only equality
  case among exactly `2^20 = 1048576` admissible sets;
* `conjecture_6_1_family_full`: every listed property of the factorial family
  `n_a = a! - a + 3` for even `a ≥ 4`.

The other eleven are supporting results that `Challenge.lean` does not state: the four displayed
closed forms of `F_k` and their positivity (`F41_two`, `F41_even`, `F41_odd`, `F41_three`, and
`F41_closed_forms`, which joins them), the sign of the singleton difference for Conjecture 4.1
(`conjecture_4_1_singleton_neg`), the vanishing pattern behind the ties for Conjecture 6.1
(`conjecture_6_1_tie_zeros`), the smallest counterexample at `n = 23`
(`conjecture_6_1_smallest_counterexample_23`) and its count of admissible sets
(`admissible61_23_count`), and the listed values and growth of the family orders
(`familyN_values`, `familyN_strictMono_even`). They let the written argument cite a named
declaration for each step. All thirteen theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.Supplement

/-! ## Theorem 1, Part 2: the four displayed closed forms of `F_k` -/

/-- `φ(x) = x(2x-5)(x-5)` (report, Theorem 1, Part 2). -/
def phi41 (x : ℚ) : ℚ :=
  x * (2 * x - 5) * (x - 5)

/-- Claim `T1.2-A4` (`k = 2`): `F_2 = 2(n-5)(n²-4n+6) / (3n(n-1)(n-3)) > 0`. -/
theorem F41_two (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    F41 n 2 = 2 * ((n : ℚ) - 5) * ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) ∧
      0 < 2 * ((n : ℚ) - 5) * ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
  have key : F41 n 2 = 2 * ((n : ℚ) - 5) * ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) /
      (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
    rw [F41_eq n 2 h7, chiSgn, ite_eq_left (by decide : Even 2),
      ite_eq_right (by decide : ¬ (2 : ℕ) = 3), ite_eq_left (rfl : (2 : ℕ) = 2)]
    congr 1
    push_cast
    ring
  exact ⟨key, key ▸ aux_F41_pos n 2 hn h7 le_rfl (by omega)⟩

/-- Claim `T1.2-A6` (`k` even, `4 ≤ k ≤ n-3`, `j = n - k`):
`F_k = (j-1)[n(2n-5)(n-5) - (n-1)j(2j-7)] / (3n(n-1)(n-3)) > 0`. -/
theorem F41_even (n k : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (hke : Even k) (hk4 : 4 ≤ k)
    (hk : k ≤ n - 3) :
    F41 n k = ((((n : ℚ) - k) - 1) *
          ((n : ℚ) * (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) -
            ((n : ℚ) - 1) * ((n : ℚ) - k) * (2 * ((n : ℚ) - k) - 7))) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) ∧
      0 < ((((n : ℚ) - k) - 1) *
          ((n : ℚ) * (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) -
            ((n : ℚ) - 1) * ((n : ℚ) - k) * (2 * ((n : ℚ) - k) - 7))) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
  have key : F41 n k = ((((n : ℚ) - k) - 1) *
        ((n : ℚ) * (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) -
          ((n : ℚ) - 1) * ((n : ℚ) - k) * (2 * ((n : ℚ) - k) - 7))) /
      (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
    rw [F41_eq n k h7, chiSgn, ite_eq_left hke, ite_eq_right (by omega : ¬ k = 3),
      ite_eq_right (by omega : ¬ k = 2)]
    congr 1
    ring
  exact ⟨key, key ▸ aux_F41_pos n k hn h7 (by omega) (by omega)⟩

/-- Claim `T1.2-A7` (`k` odd, `5 ≤ k ≤ n-2`, `j = n - k`):
`F_k = (φ(n)(j-1) - φ(j)(n-1)) / (3n(n-1)(n-3)) > 0`. -/
theorem F41_odd (n k : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (hko : Odd k) (hk5 : 5 ≤ k)
    (hk : k ≤ n - 2) :
    F41 n k = (phi41 (n : ℚ) * (((n : ℚ) - k) - 1) - phi41 ((n : ℚ) - k) * ((n : ℚ) - 1)) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) ∧
      0 < (phi41 (n : ℚ) * (((n : ℚ) - k) - 1) - phi41 ((n : ℚ) - k) * ((n : ℚ) - 1)) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
  have key : F41 n k =
      (phi41 (n : ℚ) * (((n : ℚ) - k) - 1) - phi41 ((n : ℚ) - k) * ((n : ℚ) - 1)) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) := by
    rw [F41_eq n k h7, chiSgn, ite_eq_right (Nat.not_even_iff_odd.mpr hko),
      ite_eq_right (by omega : ¬ k = 3), ite_eq_right (by omega : ¬ k = 2)]
    unfold phi41
    congr 1
    ring
  exact ⟨key, key ▸ aux_F41_pos n k hn h7 (by omega) hk⟩

/-- Claim `T1.2-A8` (`k = 3`):
`F_3 = (φ(n)(n-4) - φ(n-3)(n-1)) / (3n(n-1)(n-3)) + 2 / (n(n-3)) > 0`. -/
theorem F41_three (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    F41 n 3 = (phi41 (n : ℚ) * ((n : ℚ) - 4) - phi41 ((n : ℚ) - 3) * ((n : ℚ) - 1)) /
          (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) +
        2 / ((n : ℚ) * ((n : ℚ) - 3)) ∧
      0 < (phi41 (n : ℚ) * ((n : ℚ) - 4) - phi41 ((n : ℚ) - 3) * ((n : ℚ) - 1)) /
          (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) +
        2 / ((n : ℚ) * ((n : ℚ) - 3)) := by
  obtain ⟨h0, h1, _, h3, _⟩ := nz_facts h7
  have key : F41 n 3 =
      (phi41 (n : ℚ) * ((n : ℚ) - 4) - phi41 ((n : ℚ) - 3) * ((n : ℚ) - 1)) /
          (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) +
        2 / ((n : ℚ) * ((n : ℚ) - 3)) := by
    rw [F41_eq n 3 h7, chiSgn, ite_eq_right (by decide : ¬ Even 3), ite_eq_left (rfl : (3 : ℕ) = 3),
      ite_eq_right (by decide : ¬ (3 : ℕ) = 2)]
    unfold phi41
    push_cast
    field_simp
    ring
  exact ⟨key, key ▸ aux_F41_pos n 3 hn h7 (by omega) (by omega)⟩

/-! ## Theorem 1, Part 3: the sign of `D₂` in the singleton case -/

/-- Claim `T1.3`: `D₁ = 3(n-3)(n-5)!` and `D₂ = -(2n-5)(n-5)(n-5)! < 0` at `I = {n-1}`. -/
theorem conjecture_4_1_singleton_neg (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    cayleyEig chiA n {n - 1} - cayleyEig chiB n {n - 1} =
        3 * ((n : ℚ) - 3) * ((n - 5).factorial : ℚ) ∧
      cayleyEig chiA n {n - 1} - cayleyEig chiTc n {n - 1} =
        -((2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * ((n - 5).factorial : ℚ)) ∧
      cayleyEig chiA n {n - 1} - cayleyEig chiTc n {n - 1} < 0 := by
  obtain ⟨h1, h2⟩ := conjecture_4_1_singleton n hn h7
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  have hN : (7 : ℚ) ≤ n := by exact_mod_cast h7
  have hf : (0 : ℚ) < ((n - 5).factorial : ℚ) := by positivity
  have : 0 < (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) * ((n - 5).factorial : ℚ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hf
  linarith

/-! ## Theorem 2, Part 4: `V = P = δ = 0` at a tie -/

/-- Claim `T2.4c`: at equality in the weakened Conjecture 6.1, `V = P = δ = 0` and all
four candidate eigenvalues are equal. -/
theorem conjecture_6_1_tie_zeros (n : ℕ) (I : Finset ℕ) (h : Admissible61 n I)
    (htie : cayleyEig chiHc n I = max61 n I) :
    V61 n I = 0 ∧ P61 n I = 0 ∧ (if 2 ∈ I then (1 : ℚ) else 0) = 0 ∧
      cayleyEig chiSgn n I = cayleyEig chiHc n I ∧ cayleyEig chiH n I = cayleyEig chiHc n I ∧
      cayleyEig chiTc n I = cayleyEig chiHc n I := by
  obtain ⟨e1, e2, e3⟩ := conjecture_6_1_tie_four_way n I h htie
  obtain ⟨d1, d2, d3⟩ := conjecture_6_1_differences n I h
  obtain ⟨h0, h1, _, _, _⟩ := nz_facts h.2.1
  rw [e1, sub_self] at d1
  rw [e2, sub_self] at d2
  rw [e3, sub_self] at d3
  have hVd : V61 n I = (if 2 ∈ I then (1 : ℚ) else 0) := by linarith
  have hV : V61 n I = 0 := by
    rw [← hVd] at d1
    have hfac : (n : ℚ) * ((n : ℚ) - 1) * V61 n I = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · exact absurd hz h0
      · exact absurd hz h1
    · exact hz
  exact ⟨hV, by linarith, by rw [← hVd]; exact hV, e1, e2, e3⟩

/-! ## Theorem 3, Part 1: the counterexample at `n = 23` is the smallest -/

/-- Claim `T3.1`: at `n = 23`, `I = {19, 22, 23}` has `O = {19}` and `S({19}) = 1`; all four
candidate eigenvalues equal `875 · 18! = 5602076992512000000`; the strict inequality of
Conjecture 6.1 fails there, and it holds for every admissible `I` at every `n < 23`. -/
theorem conjecture_6_1_smallest_counterexample_23 :
    ({19, 22, 23} : Finset ℕ).filter (fun k => k ≤ 23 - 2) = {19} ∧
      tieSum 23 {19} = 1 ∧
      Admissible61 23 {19, 22, 23} ∧
      cayleyEig chiSgn 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiH 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiHc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      cayleyEig chiTc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ∧
      875 * (Nat.factorial 18 : ℚ) = 5602076992512000000 ∧
      ¬ (cayleyEig chiHc 23 {19, 22, 23} < max61 23 {19, 22, 23}) ∧
      ∀ (n : ℕ) (I : Finset ℕ), Admissible61 n I → n < 23 →
        cayleyEig chiHc n I < max61 n I := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := conjecture_6_1_counterexample_23
  refine ⟨by decide, ?_, c1, c2, c3, c4, c5, c6, c7, ?_⟩
  · unfold tieSum tieTerm
    rw [Finset.sum_singleton]
    norm_num [Nat.factorial]
  · intro n I h hlt
    obtain ⟨r, hr⟩ := h.1
    exact conjecture_6_1_strict_le_21 n I h (by omega)

/-! ## Theorem 3, Part 2: the number of admissible sets at `n = 23` -/

/-- The admissible sets at `n = 23` are exactly the `2^20 = 1048576` sets `O ∪ {22, 23}` with
`O ⊆ {2, …, 21}`. -/
theorem admissible61_23_count :
    ∃ s : Finset (Finset ℕ), (∀ I : Finset ℕ, I ∈ s ↔ Admissible61 23 I) ∧
      s.card = 2 ^ 20 ∧ (2 : ℕ) ^ 20 = 1048576 := by
  refine ⟨(Finset.Icc 2 21).powerset.image (fun O => O ∪ {22, 23}), ?_, ?_, by norm_num⟩
  · intro I
    rw [Finset.mem_image]
    constructor
    · rintro ⟨O, hO, rfl⟩
      rw [Finset.mem_powerset] at hO
      refine ⟨by decide, by norm_num, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hx | hx
        · have := Finset.mem_Icc.mp (hO hx)
          exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact Finset.mem_Icc.mpr (by omega)
    · rintro ⟨-, -, h22, h23, hsub⟩
      refine ⟨I.filter (fun k => k ≤ 21), ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_filter] at hx
        have := Finset.mem_Icc.mp (hsub hx.1)
        exact Finset.mem_Icc.mpr ⟨this.1, hx.2⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨hx, -⟩ | rfl | rfl)
          · exact hx
          · exact h22
          · exact h23
        · intro hx
          have := Finset.mem_Icc.mp (hsub hx)
          by_cases hle : x ≤ 21
          · exact Or.inl ⟨hx, hle⟩
          · exact Or.inr (by omega)
  · rw [Finset.card_image_of_injOn, Finset.card_powerset, Nat.card_Icc]
    intro O₁ h₁ O₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
    have key : ∀ A B : Finset ℕ, A ⊆ Finset.Icc 2 21 → A ∪ {22, 23} = B ∪ {22, 23} →
        A ⊆ B := by
      intro A B hA hAB x hx
      have hmem : x ∈ B ∪ {22, 23} := hAB ▸ Finset.mem_union_left _ hx
      have hxr := Finset.mem_Icc.mp (hA hx)
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hB | h22 | h23
      · exact hB
      · omega
      · omega
    exact Finset.Subset.antisymm (key O₁ O₂ h₁ heq) (key O₂ O₁ h₂ heq.symm)

/-- Claim `T3.2b`: at `n = 23`, `I = {19, 22, 23}` is the unique admissible set, among all
`2^20 = 1048576`, with equality in Conjecture 6.1. -/
theorem conjecture_6_1_unique_23_count :
    (∀ I : Finset ℕ, Admissible61 23 I →
        (cayleyEig chiHc 23 I = max61 23 I ↔ I = {19, 22, 23})) ∧
      ∃ s : Finset (Finset ℕ), (∀ I : Finset ℕ, I ∈ s ↔ Admissible61 23 I) ∧
        s.card = 2 ^ 20 ∧ (2 : ℕ) ^ 20 = 1048576 :=
  ⟨fun I h => conjecture_6_1_unique_23 I h, admissible61_23_count⟩

/-! ## Theorem 3, Part 3: the remaining facts of Construction B3 -/

/-- The listed members `n_4 = 23`, `n_6 = 717`, `n_8 = 40315`, `n_10 = 3628793`,
`n_12 = 479001591`. -/
theorem familyN_values :
    familyN 4 = 23 ∧ familyN 6 = 717 ∧ familyN 8 = 40315 ∧ familyN 10 = 3628793 ∧
      familyN 12 = 479001591 := by
  unfold familyN
  norm_num [Nat.factorial]

/-- Claim `T3.3-mono`, on the report's own range (even `a ≥ 4`):
`(a+2)! - (a+2) > a! - a`, stated in `ℤ`, and `n_a < n_{a+2}`. -/
theorem familyN_strictMono_even (a : ℕ) (_ha : Even a) (h4 : 4 ≤ a) :
    ((a.factorial : ℤ) - a < ((a + 2).factorial : ℤ) - ((a + 2 : ℕ) : ℤ)) ∧
      familyN a < familyN (a + 2) := by
  have hlt := familyN_strictMono a h4
  have h1 := Nat.self_le_factorial a
  have h2 := Nat.self_le_factorial (a + 2)
  refine ⟨?_, hlt⟩
  unfold familyN at hlt
  omega

/-- Claim `T3.3` (Construction B3, every bullet): for even `a ≥ 4`, with `n_a = a! - a + 3` and
`k_a = n_a - a = a! - 2a + 3`: `n_a ≥ 23` is odd; `k_a` is odd with `3 ≤ k_a ≤ n_a - 4`;
`I_a = {k_a, n_a - 1, n_a}` is admissible; `n_a - k_a = a` and `n_a + a - 3 = a!`, so
`S({k_a}) = 1`; all four candidate eigenvalues are equal; the strict inequality fails; and
`n_a < n_{a+2}`. -/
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
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := conjecture_6_1_family a ha h4
  obtain ⟨hodd, h23, hsum⟩ := familyN_facts ha h4
  have h6 := fact_ge h4
  have hk : Odd (familyN a - a) := by
    obtain ⟨s, hs⟩ := hodd
    obtain ⟨t, ht⟩ := ha
    exact ⟨s - t, by omega⟩
  refine ⟨by omega, f1, f2, hk, by omega, by omega, f3, by omega, by omega, f4, f5, f6, f7,
    f8, familyN_strictMono a h4⟩

/-! ## The four closed forms as one statement -/

/-- Theorem 1, Part 2 of the written proof (Lemma "Closed forms of the terms" of the paper): for
odd `n ≥ 7`, with `j = n - k`, `φ = phi41` and `c_n = 3n(n-1)(n-3)`, the four closed forms of
`F_k` (for `k = 2`, even `k` from `4` to `n-3`, odd `k` from `5` to `n-2`, and `k = 3`) hold
and each right-hand side is positive. Stated as the conjunction of `F41_two`,
`F41_even`, `F41_odd` and `F41_three`. -/
theorem F41_closed_forms (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    (F41 n 2 = 2 * ((n : ℚ) - 5) * ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) ∧
      0 < 2 * ((n : ℚ) - 5) * ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3))) ∧
    (∀ k : ℕ, Even k → 4 ≤ k → k ≤ n - 3 →
      F41 n k = ((((n : ℚ) - k) - 1) *
          ((n : ℚ) * (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) -
            ((n : ℚ) - 1) * ((n : ℚ) - k) * (2 * ((n : ℚ) - k) - 7))) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) ∧
      0 < ((((n : ℚ) - k) - 1) *
          ((n : ℚ) * (2 * (n : ℚ) - 5) * ((n : ℚ) - 5) -
            ((n : ℚ) - 1) * ((n : ℚ) - k) * (2 * ((n : ℚ) - k) - 7))) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3))) ∧
    (∀ k : ℕ, Odd k → 5 ≤ k → k ≤ n - 2 →
      F41 n k = (phi41 (n : ℚ) * (((n : ℚ) - k) - 1) - phi41 ((n : ℚ) - k) * ((n : ℚ) - 1)) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) ∧
      0 < (phi41 (n : ℚ) * (((n : ℚ) - k) - 1) - phi41 ((n : ℚ) - k) * ((n : ℚ) - 1)) /
        (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3))) ∧
    (F41 n 3 = (phi41 (n : ℚ) * ((n : ℚ) - 4) - phi41 ((n : ℚ) - 3) * ((n : ℚ) - 1)) /
          (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) +
        2 / ((n : ℚ) * ((n : ℚ) - 3)) ∧
      0 < (phi41 (n : ℚ) * ((n : ℚ) - 4) - phi41 ((n : ℚ) - 3) * ((n : ℚ) - 1)) /
          (3 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3)) +
        2 / ((n : ℚ) * ((n : ℚ) - 3))) :=
  ⟨F41_two n hn h7, fun k hke hk4 hk => F41_even n k hn h7 hke hk4 hk,
    fun k hko hk5 hk => F41_odd n k hn h7 hko hk5 hk, F41_three n hn h7⟩

end CayleyGraphsSecondEigenvalue.Supplement
