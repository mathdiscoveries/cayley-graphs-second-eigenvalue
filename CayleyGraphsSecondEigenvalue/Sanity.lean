/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI research agents built and directed by Tyler B. Hughes.
-/
module

public import CayleyGraphsSecondEigenvalue.Basic
import Mathlib.Tactic

/-!
# Sanity checks for the core general-order theorems of `CayleyGraphsSecondEigenvalue`

Named theorems only (no `example`), zero `sorry`, standard axioms only.
Attribution: AI research agents built and directed by Tyler B. Hughes.

* `<thm>_nonvacuous`: for each core theorem with binders, a proof of its
  non-vacuity proposition `∃ b₁, …, ∃ bₙ, True` over every binder, hypotheses
  included, so no core theorem is vacuously true.
* `<def>_ground` / `<def>_mutant`: for every custom definition, a ground-truth
  value (checked by hand against the character table of `S_4`, `S_5`, `S_6`,
  `S_7` or a cycle count) and a planted mutant the definition rejects.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue

/-! ## Admissible index sets used as witnesses -/

theorem admissible41_7 : Admissible41 7 {6} := by
  unfold Admissible41; decide

theorem admissible61_7 : Admissible61 7 {6, 7} := by
  unfold Admissible61; decide

theorem admissible61_7_two : Admissible61 7 {2, 6, 7} := by
  unfold Admissible61; decide

theorem admissible61_7_five : Admissible61 7 {5, 6, 7} := by
  unfold Admissible61; decide

theorem admissible61_23 : Admissible61 23 {19, 22, 23} := by
  unfold Admissible61; decide

theorem admissible61_23_base : Admissible61 23 {22, 23} := by
  unfold Admissible61; decide

/-! ## Exact candidate eigenvalues at the witnesses -/

/-- At `n = 7`, `I = {6, 7}`: `λ_{sgn} = -120`, `λ_H = λ_{Hc} = 48`, `λ_{Tc} = 60`. -/
theorem eig_7_sgn : cayleyEig chiSgn 7 {6, 7} = -120 := by
  simp [cayleyEig, cycleClassCard, chiSgn, Nat.descFactorial_succ]
  norm_num

theorem eig_7_H : cayleyEig chiH 7 {6, 7} = 48 := by
  simp [cayleyEig, cycleClassCard, chiH, Nat.descFactorial_succ]
  norm_num

theorem eig_7_Hc : cayleyEig chiHc 7 {6, 7} = 48 := by
  simp [cayleyEig, cycleClassCard, chiHc, chiSgn, chiH, Nat.descFactorial_succ]
  norm_num

theorem eig_7_Tc : cayleyEig chiTc 7 {6, 7} = 60 := by
  simp [cayleyEig, cycleClassCard, chiTc, chiSgn, chiT, Nat.descFactorial_succ]
  norm_num

theorem eig_23_sgn : cayleyEig chiSgn 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiSgn, Nat.descFactorial_succ, Nat.factorial]
  norm_num

theorem eig_23_H : cayleyEig chiH 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiH, Nat.descFactorial_succ, Nat.factorial]
  norm_num

theorem eig_23_Hc : cayleyEig chiHc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiHc, chiSgn, chiH, Nat.descFactorial_succ,
    Nat.factorial]
  norm_num

theorem eig_23_Tc : cayleyEig chiTc 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) := by
  simp [cayleyEig, cycleClassCard, chiTc, chiSgn, chiT, Nat.descFactorial_succ,
    Nat.factorial]
  norm_num

theorem max61_7_eq : max61 7 {6, 7} = 60 := by
  rw [max61, eig_7_sgn, eig_7_H, eig_7_Tc]; norm_num

theorem tie_23 : cayleyEig chiHc 23 {19, 22, 23} = max61 23 {19, 22, 23} := by
  rw [max61, eig_23_sgn, eig_23_H, eig_23_Tc, eig_23_Hc]; simp

theorem strict_7 : cayleyEig chiHc 7 {6, 7} < max61 7 {6, 7} := by
  rw [max61_7_eq, eig_7_Hc]; norm_num

/-! ## Non-vacuity of every Spec theorem with binders -/

theorem conjecture_4_1_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible41 n I), True :=
  ⟨7, {6}, admissible41_7, trivial⟩

theorem conjecture_4_1_identity_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible41 n I), True :=
  ⟨7, {6}, admissible41_7, trivial⟩

theorem F41_boundary_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n) (_ : 7 ≤ n), True :=
  ⟨7, by decide, le_refl 7, trivial⟩

theorem F41_pos_nonvacuous :
    ∃ (n k : ℕ) (_ : Odd n) (_ : 7 ≤ n) (_ : 2 ≤ k) (_ : k ≤ n - 2), True :=
  ⟨7, 2, by decide, le_refl 7, le_refl 2, by decide, trivial⟩

theorem conjecture_4_1_singleton_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n) (_ : 7 ≤ n), True :=
  ⟨7, by decide, le_refl 7, trivial⟩

theorem conjecture_6_1_integrality_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I), True :=
  ⟨7, {6, 7}, admissible61_7, trivial⟩

theorem conjecture_6_1_differences_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I), True :=
  ⟨7, {6, 7}, admissible61_7, trivial⟩

theorem conjecture_6_1_weighted_average_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I) (_ : 2 ∉ I), True :=
  ⟨7, {6, 7}, admissible61_7, by decide, trivial⟩

theorem conjecture_6_1_weak_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I), True :=
  ⟨7, {6, 7}, admissible61_7, trivial⟩

theorem conjecture_6_1_tie_iff_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I), True :=
  ⟨7, {6, 7}, admissible61_7, trivial⟩

theorem conjecture_6_1_tie_four_way_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I)
      (_ : cayleyEig chiHc n I = max61 n I), True :=
  ⟨23, {19, 22, 23}, admissible61_23, tie_23, trivial⟩

theorem conjecture_6_1_even_gap_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I)
      (_ : cayleyEig chiHc n I < max61 n I), True :=
  ⟨7, {6, 7}, admissible61_7, strict_7, trivial⟩

theorem conjecture_6_1_classify_even_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I)
      (_ : ∃ k ∈ I, Even k ∧ k ≤ n - 3), True :=
  ⟨7, {2, 6, 7}, admissible61_7_two, ⟨2, by decide, by decide, by decide⟩, trivial⟩

theorem conjecture_6_1_classify_lt_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I) (_ : ∀ k ∈ I, Even k → n - 3 < k)
      (_ : tieSum n (I.filter (fun k => k ≤ n - 2)) < 1), True :=
  ⟨7, {6, 7}, admissible61_7, by decide,
    by
      rw [show ({6, 7} : Finset ℕ).filter (fun k => k ≤ 7 - 2) = ∅ by decide]
      simp [tieSum],
    trivial⟩

theorem conjecture_6_1_classify_gt_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I) (_ : ∀ k ∈ I, Even k → n - 3 < k)
      (_ : 1 < tieSum n (I.filter (fun k => k ≤ n - 2))), True :=
  ⟨7, {5, 6, 7}, admissible61_7_five, by decide,
    by
      rw [show ({5, 6, 7} : Finset ℕ).filter (fun k => k ≤ 7 - 2) = {5} by decide]
      simp [tieSum, tieTerm]
      norm_num,
    trivial⟩

theorem conjecture_6_1_classify_eq_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I) (_ : ∀ k ∈ I, Even k → n - 3 < k)
      (_ : tieSum n (I.filter (fun k => k ≤ n - 2)) = 1), True :=
  ⟨23, {19, 22, 23}, admissible61_23, by decide,
    by
      rw [show ({19, 22, 23} : Finset ℕ).filter (fun k => k ≤ 23 - 2) = {19} by decide]
      simp [tieSum, tieTerm, Nat.factorial]
      norm_num,
    trivial⟩

theorem conjecture_6_1_strict_le_21_nonvacuous :
    ∃ (n : ℕ) (I : Finset ℕ) (_ : Admissible61 n I) (_ : n ≤ 21), True :=
  ⟨7, {6, 7}, admissible61_7, by decide, trivial⟩

theorem conjecture_6_1_unique_23_nonvacuous :
    ∃ (I : Finset ℕ) (_ : Admissible61 23 I), True :=
  ⟨{22, 23}, admissible61_23_base, trivial⟩

theorem conjecture_6_1_family_nonvacuous :
    ∃ (a : ℕ) (_ : Even a) (_ : 4 ≤ a), True :=
  ⟨4, by decide, le_refl 4, trivial⟩

theorem familyN_strictMono_nonvacuous :
    ∃ (a : ℕ) (_ : 4 ≤ a), True :=
  ⟨4, le_refl 4, trivial⟩

/-! ## Definition tests: ground truth and planted mutants -/

/-- `S_4` has `6` transpositions. -/
theorem cycleClassCard_ground : cycleClassCard 4 2 = 6 := by
  simp [cycleClassCard, Nat.descFactorial_succ]; norm_num

/-- Mutant: forgetting the division by `k` (ordered tuples) would give `12`. -/
theorem cycleClassCard_mutant : cycleClassCard 4 2 ≠ 12 := by
  simp [cycleClassCard, Nat.descFactorial_succ]; norm_num

/-- `S_7` has `720` seven-cycles: `7!/7 = 6!`. -/
theorem cycleClassCard_ground_full : cycleClassCard 7 7 = 720 := by
  simp [cycleClassCard, Nat.descFactorial_succ]; norm_num

/-- The sign of a transposition is `-1`. -/
theorem chiSgn_ground : chiSgn 7 2 = -1 := by
  simp [chiSgn]

/-- Mutant: a `3`-cycle is even, so its sign is not `-1`. -/
theorem chiSgn_mutant : chiSgn 7 3 ≠ -1 := by
  simp [chiSgn]; decide

/-- `(3,1)` of `S_4` (dim 3) has character `1` at a transposition: `1/3`. -/
theorem chiB_ground : chiB 4 2 = 1 / 3 := by
  simp [chiB]; norm_num

/-- Mutant `j/(n-1)` (fixed points, not fixed points minus one) gives `2/3`. -/
theorem chiB_mutant : chiB 4 2 ≠ 2 / 3 := by
  simp [chiB]; norm_num

/-- `(3,2)` of `S_5` (dim 5) has character `1` at a transposition: `1/5`. -/
theorem chiT_ground : chiT 5 2 = 1 / 5 := by
  simp [chiT]; norm_num

/-- Mutant: dropping the `2[k=2]` correction gives `0`. -/
theorem chiT_mutant : chiT 5 2 ≠ 0 := by
  simp [chiT]; norm_num

/-- `(2,2,1) = (3,2)'` of `S_5` has character `-1` at a transposition: `-1/5`. -/
theorem chiTc_ground : chiTc 5 2 = -1 / 5 := by
  simp [chiTc, chiSgn, chiT]; norm_num

/-- Mutant: omitting the conjugate sign gives `+1/5`. -/
theorem chiTc_mutant : chiTc 5 2 ≠ 1 / 5 := by
  simp [chiTc, chiSgn, chiT]; norm_num

/-- `(4,1,1)` of `S_6` (dim 10) has character `2` at a transposition: `1/5`. -/
theorem chiH_ground : chiH 6 2 = 1 / 5 := by
  simp [chiH]; norm_num

/-- Mutant: dropping the `-2[k=2]` correction gives `3/10`. -/
theorem chiH_mutant : chiH 6 2 ≠ 3 / 10 := by
  simp [chiH]; norm_num

/-- `(3,1,1,1)` of `S_6` (dim 10) has character `-2` at a transposition: `-1/5`. -/
theorem chiHc_ground : chiHc 6 2 = -1 / 5 := by
  simp [chiHc, chiSgn, chiH]; norm_num

/-- Mutant: omitting the conjugate sign gives `+1/5`. -/
theorem chiHc_mutant : chiHc 6 2 ≠ 1 / 5 := by
  simp [chiHc, chiSgn, chiH]; norm_num

/-- `(3,2,1)` of `S_6` (dim 16) has character `-2` at a `3`-cycle: `-1/8`. -/
theorem chiA_ground : chiA 6 3 = -1 / 8 := by
  simp [chiA]; norm_num

/-- `(4,2,1)` of `S_7` (dim 35) has character `5` at a transposition: `1/7`. -/
theorem chiA_ground_transposition : chiA 7 2 = 1 / 7 := by
  simp [chiA]; norm_num

/-- Mutant: dropping the `-3[k=3]` correction gives `-1/16`. -/
theorem chiA_mutant : chiA 6 3 ≠ -1 / 16 := by
  simp [chiA]; norm_num

/-- With the trivial character, `λ^I` counts elements: `S_4` has `6 + 8 + 6 = 20`
cycles of length `2, 3, 4`. -/
theorem cayleyEig_ground : cayleyEig (fun _ _ => 1) 4 {2, 3, 4} = 20 := by
  simp [cayleyEig, cycleClassCard, Nat.descFactorial_succ]; norm_num

/-- Mutant: `20 ≠ 23 = |S_4| - 1` (the three double transpositions are not cycles). -/
theorem cayleyEig_mutant : cayleyEig (fun _ _ => 1) 4 {2, 3, 4} ≠ 23 := by
  rw [cayleyEig_ground]; norm_num

theorem Admissible41_ground : Admissible41 7 {2, 6} := by
  unfold Admissible41; decide

/-- Mutant: `n ∉ I` for Conjecture 4.1 (`I ⊆ {2, …, n-1}`). -/
theorem Admissible41_mutant : ¬ Admissible41 7 {6, 7} := by
  unfold Admissible41; decide

/-- Mutant: `n - 1 ∈ I` is required. -/
theorem Admissible41_mutant_missing : ¬ Admissible41 7 {2} := by
  unfold Admissible41; decide

/-- Mutant: even `n` is excluded. -/
theorem Admissible41_mutant_even : ¬ Admissible41 8 {7} := by
  unfold Admissible41; decide

theorem tau41_ground : tau41 7 = 3 / 2 := by
  simp [tau41]; norm_num

theorem tau41_mutant : tau41 7 ≠ 0 := by
  simp [tau41]; norm_num

/-- `F_2 = 2(n-5)(n²-4n+6)/(3n(n-1)(n-3)) = 3/14` at `n = 7`. -/
theorem F41_ground : F41 7 2 = 3 / 14 := by
  simp [F41, tau41, chiB, chiA, chiTc, chiSgn, chiT]; norm_num

theorem F41_ground_boundary : F41 7 6 = 0 := by
  simp [F41, tau41, chiB, chiA, chiTc, chiSgn, chiT]; norm_num

theorem F41_mutant : F41 7 2 ≠ 0 := by
  rw [F41_ground]; norm_num

theorem Admissible61_ground : Admissible61 7 {6, 7} := admissible61_7

/-- Mutant: `n ∈ I` is required for Conjecture 6.1. -/
theorem Admissible61_mutant : ¬ Admissible61 7 {6} := by
  unfold Admissible61; decide

/-- Mutant: `1 ∉ I` (`I ⊆ {2, …, n}`). -/
theorem Admissible61_mutant_one : ¬ Admissible61 7 {1, 6, 7} := by
  unfold Admissible61; decide

theorem max61_ground : max61 7 {6, 7} = 60 := max61_7_eq

theorem max61_mutant : max61 7 {6, 7} ≠ 48 := by
  rw [max61_7_eq]; norm_num

/-- `s_19 = (46 - 19 - 3)/4! = 1` at `n = 23`. -/
theorem tieTerm_ground : tieTerm 23 19 = 1 := by
  simp [tieTerm, Nat.factorial]; norm_num

/-- Mutant: without the factorial the term would be `24`. -/
theorem tieTerm_mutant : tieTerm 23 19 ≠ 24 := by
  rw [tieTerm_ground]; norm_num

theorem tieSum_ground : tieSum 23 {19} = 1 := by
  simp [tieSum, tieTerm_ground]

/-- `S({5}) = 3` at `n = 7`, so `{5, 6, 7}` is not a tie. -/
theorem tieSum_mutant : tieSum 7 {5} ≠ 1 := by
  simp [tieSum, tieTerm]; norm_num

/-- `V = 3! = 6` at `n = 7`, `I = {6, 7}` (matches `λ_{Hc} - λ_{Tc} = -2V = -12`). -/
theorem V61_ground : V61 7 {6, 7} = 6 := by
  rw [V61, show ({6, 7} : Finset ℕ).filter (fun k => Odd k ∧ 3 ≤ k ∧ k ≤ 7 - 2) = ∅ by decide,
    show ({6, 7} : Finset ℕ).filter (fun k => Even k ∧ 4 ≤ k ∧ k ≤ 7 - 3) = ∅ by decide]
  simp [Nat.factorial]

theorem V61_mutant : V61 7 {6, 7} ≠ 0 := by
  rw [V61_ground]; norm_num

/-- `P = w_2 e_2 = n(n-5)/2 = 7` at `n = 7`, `I = {2, 6, 7}`. -/
theorem P61_ground : P61 7 {2, 6, 7} = 7 := by
  rw [P61, show ({2, 6, 7} : Finset ℕ).filter (fun k => Even k ∧ 2 ≤ k ∧ k ≤ 7 - 3) = {2} by
    decide]
  simp [cycleClassCard, chiH, Nat.descFactorial_succ]; norm_num

theorem P61_mutant : P61 7 {2, 6, 7} ≠ 0 := by
  rw [P61_ground]; norm_num

theorem familyN_ground : familyN 4 = 23 := by
  decide

theorem familyN_mutant : familyN 4 ≠ 24 := by
  decide

end CayleyGraphsSecondEigenvalue
