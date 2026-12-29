/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.
-/
module

public import CayleyGraphsSecondEigenvalue.Basic
public import CayleyGraphsSecondEigenvalue.Spectrum
public import CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters
public import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Uniform Table 1 Normalized Character Identities for All `n ≥ 5`

Proves uniformly for every `n ≥ 5` and every `2 ≤ k ≤ n` (without upper bound on `n` and without
`native_decide`) that all seven Table 1 closed forms (`chiB`, `chiA`, `chiT`, `chiH`, `chiSgn`,
`chiTc`, `chiHc`) equal the normalized Murnaghan–Nakayama character values `Spectrum.mnChi` of
their respective partitions:

* For the one-, two- and three-row shapes `[n]`, `[n - 1, 1]`, `[n - 2, 2]`, `[n - 2, 1, 1]`, and
  `[n - 3, 2, 1]`, expands `frobChar` via `frobChar_eq_sum_permChar` and evaluates the permutation
  characters on a `k`-cycle and on `1` directly via `permPowerSum_cycle` and multinomial
  coefficients.
* For the conjugate shapes `(1^n) = [n]'`, `(2^2, 1^(n-4)) = [n - 2, 2]'`, and
  `(3, 1^(n-3)) = [n - 2, 1, 1]'`, proves general transposition symmetry of the hook-length degree
  (`dim_conjP`) and of the `k`-cycle Murnaghan–Nakayama rule (`mnCycle_conjP`) via the reflected
  complement of beta-sets in `{0, …, r + s - 1}`.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.Table1Uniform

open scoped BigOperators
open CayleyGraphsSecondEigenvalue.CauchyFrobenius
open CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters
open CayleyGraphsSecondEigenvalue.Spectrum

/-! ## Section 1: Existence of a `k`-cycle and permutation characters via multinomials -/

/-- For `2 ≤ k ≤ n`, there exists a `k`-cycle in `Equiv.Perm (Fin n)`. -/
theorem exists_perm_cycleType_singleton {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∃ g : Equiv.Perm (Fin n), g.cycleType = {k} := by
  have hcard :
      (Finset.univ.filter fun g : Equiv.Perm (Fin n) => g.cycleType = {k}).card =
        (k - 1).factorial * n.choose k := by
    simpa [Fintype.card_fin] using
      Equiv.Perm.card_of_cycleType_singleton (α := Fin n) hk2 (by simpa using hkn)
  have hpos : 0 < (Finset.univ.filter fun g : Equiv.Perm (Fin n) => g.cycleType = {k}).card := by
    rw [hcard]
    exact Nat.mul_pos (Nat.factorial_pos (k - 1)) (Nat.choose_pos hkn)
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  exact ⟨g, (Finset.mem_filter.mp hg).2⟩

/-- Coefficient of `X^γ` in `(∑ i : Fin m, X i)^j` is `Nat.multinomial Finset.univ γ` when
`∑ i, γ i = j` and `0` otherwise. -/
theorem coeff_psum_one_pow {m j : ℕ} (γ : Fin m → ℕ) :
    ((MvPolynomial.psum (Fin m) ℚ 1) ^ j).coeff (Finsupp.equivFunOnFinite.symm γ) =
      if ∑ i : Fin m, γ i = j then (Nat.multinomial Finset.univ γ : ℚ) else 0 := by
  have hpsum : MvPolynomial.psum (Fin m) ℚ 1 =
      ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) := by
    simp [MvPolynomial.psum]
  rw [hpsum, Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hcoeff : ∀ f ∈ Finset.piAntidiag Finset.univ j,
      ((Nat.multinomial Finset.univ f : MvPolynomial (Fin m) ℚ) *
        ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ f i).coeff
          (Finsupp.equivFunOnFinite.symm γ) =
      if f = γ then (Nat.multinomial Finset.univ γ : ℚ) else 0 := by
    intro f _
    rw [← nsmul_eq_mul, MvPolynomial.coeff_smul, nsmul_eq_mul]
    have hprod : (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ f i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : ℚ) := by
      have h' : ∀ i : Fin m,
          (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ f i =
          MvPolynomial.monomial (Finsupp.single i (f i)) (1 : ℚ) := fun i =>
        MvPolynomial.X_pow_eq_monomial
      simp_rw [h', prod_monomial, Finset.prod_const_one]
      refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℚ)) ?_
      ext i
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hprod, MvPolynomial.coeff_monomial]
    by_cases hfeq : f = γ
    · subst hfeq; simp
    · have hne : Finsupp.equivFunOnFinite.symm f ≠ Finsupp.equivFunOnFinite.symm γ :=
        fun h => hfeq (Finsupp.equivFunOnFinite.symm.injective h)
      rw [ite_eq_right hne, ite_eq_right hfeq, mul_zero]
  rw [Finset.sum_congr rfl hcoeff]
  by_cases hsum : ∑ i : Fin m, γ i = j
  · rw [ite_eq_left hsum]
    have hmem : γ ∈ Finset.piAntidiag Finset.univ j :=
      Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ => Finset.mem_univ _⟩
    rw [Finset.sum_eq_single γ (fun _ _ h => ite_eq_right h) (fun h => absurd hmem h),
      ite_eq_left rfl]
  · rw [ite_eq_right hsum]
    apply Finset.sum_eq_zero
    intro f hf
    have hne : f ≠ γ := fun heq => hsum (heq ▸ (Finset.mem_piAntidiag.mp hf).1)
    rw [ite_eq_right hne]

/-- Value of `permChar` at the identity permutation. -/
theorem permChar_one_eq_multinomial {m n : ℕ} (α : Fin m → ℕ) (hα : ∑ i : Fin m, α i = n) :
    (permChar (Fin m) n α 1 : ℚ) = (Nat.multinomial Finset.univ α : ℚ) := by
  rw [← coeff_permPowerSum, permPowerSum_one, coeff_psum_one_pow, ite_eq_left hα]

/-- Value of `permChar` at any `k`-cycle (`k ≤ n`) as a sum of multinomial coefficients. -/
theorem permChar_cycle_eq_sum_multinomial {m n k : ℕ} (hkn : k ≤ n) (α : Fin m → ℕ)
    (hα : ∑ i : Fin m, α i = n) {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin m) n α g : ℚ) =
      ∑ a : Fin m, if k ≤ α a then
        (Nat.multinomial Finset.univ (Function.update α a (α a - k)) : ℚ)
      else 0 := by
  rw [← coeff_permPowerSum, permPowerSum_cycle (Fin m) hg, MvPolynomial.psum, Finset.sum_mul,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]
  have hle_iff : Finsupp.single a k ≤ Finsupp.equivFunOnFinite.symm α ↔ k ≤ α a := by
    constructor
    · intro h; simpa using h a
    · intro h i; by_cases hia : i = a <;> simp [hia, h]
  by_cases hka : k ≤ α a
  · rw [ite_eq_left (hle_iff.mpr hka), ite_eq_left hka]
    have hsub : Finsupp.equivFunOnFinite.symm α - Finsupp.single a k =
        Finsupp.equivFunOnFinite.symm (Function.update α a (α a - k)) := by
      ext i; by_cases hia : i = a <;> simp [hia]
    rw [hsub, coeff_psum_one_pow]
    have hsum : ∑ i : Fin m, Function.update α a (α a - k) i = n - k := by
      have h1 : ∑ i : Fin m, Function.update α a (α a - k) i + k = ∑ i : Fin m, α i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hcongr : ∑ i ∈ Finset.univ.erase a, Function.update α a (α a - k) i =
            ∑ i ∈ Finset.univ.erase a, α i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [hcongr]
        omega
      omega
    rw [ite_eq_left hsum]
  · rw [ite_eq_right (fun hc => hka (hle_iff.mp hc)), ite_eq_right hka]

/-! ## Section 2: Multinomial closed forms for `m = 1, 2, 3` -/

private lemma multinomial_fin1 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a] : ℚ) = 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a])
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_mul] at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  exact mul_left_cancel₀ hpos (by rw [mul_one]; exact h)

private lemma multinomial_fin2_0 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 0] : ℚ) = 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 0])
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.factorial_zero, mul_one, add_zero, Nat.cast_mul] at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  exact mul_left_cancel₀ hpos (by simpa using h)

private lemma multinomial_fin2_0' (a : ℕ) :
    (Nat.multinomial Finset.univ ![0, a] : ℚ) = 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![0, a])
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.factorial_zero, one_mul, zero_add, Nat.cast_mul] at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  exact mul_left_cancel₀ hpos (by simpa using h)

private lemma multinomial_fin2_1 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 1] : ℚ) = (a : ℚ) + 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 1])
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.factorial_one, mul_one] at h
  rw [Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin2_2 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 2] : ℚ) = ((a : ℚ) + 2) * ((a : ℚ) + 1) / 2 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 2])
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.factorial_two] at h
  rw [Nat.factorial_succ (a + 1), Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin3_00 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 0, 0] : ℚ) = 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 0, 0])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, mul_one, add_zero,
    Nat.cast_mul] at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  exact mul_left_cancel₀ hpos (by simpa using h)

private lemma multinomial_fin3_10 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 1, 0] : ℚ) = (a : ℚ) + 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 1, 0])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, Nat.factorial_one,
    mul_one, add_zero] at h
  rw [Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin3_01 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 0, 1] : ℚ) = (a : ℚ) + 1 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 0, 1])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, Nat.factorial_one,
    mul_one, add_zero] at h
  rw [Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin3_20 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 2, 0] : ℚ) = ((a : ℚ) + 2) * ((a : ℚ) + 1) / 2 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 2, 0])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, Nat.factorial_two,
    mul_one, add_zero] at h
  rw [Nat.factorial_succ (a + 1), Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin3_11 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 1, 1] : ℚ) = ((a : ℚ) + 2) * ((a : ℚ) + 1) := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 1, 1])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_one, mul_one] at h
  have hsum : a + 1 + 1 = a + 2 := by omega
  rw [hsum, Nat.factorial_succ (a + 1), Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin3_30 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 3, 0] : ℚ) =
      ((a : ℚ) + 3) * ((a : ℚ) + 2) * ((a : ℚ) + 1) / 6 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 3, 0])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, mul_one,
    add_zero] at h
  have h3 : Nat.factorial 3 = 6 := by decide
  rw [h3, Nat.factorial_succ (a + 2), Nat.factorial_succ (a + 1), Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_fin3_21 (a : ℕ) :
    (Nat.multinomial Finset.univ ![a, 2, 1] : ℚ) =
      ((a : ℚ) + 3) * ((a : ℚ) + 2) * ((a : ℚ) + 1) / 2 := by
  have h := congr_arg (Nat.cast (R := ℚ)) (Nat.multinomial_spec Finset.univ ![a, 2, 1])
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_one, Nat.factorial_two,
    mul_one] at h
  have hsum : a + 2 + 1 = a + 3 := by omega
  rw [hsum, Nat.factorial_succ (a + 2), Nat.factorial_succ (a + 1), Nat.factorial_succ a] at h
  push_cast at h
  have hpos : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  apply mul_left_cancel₀ hpos
  linarith

private lemma multinomial_eq_of_fun {m : ℕ} {f g : Fin m → ℕ} (h : ∀ i, f i = g i) :
    Nat.multinomial Finset.univ f = Nat.multinomial Finset.univ g := by
  congr 1; exact funext h

/-! ## Section 3: Explicit permutation-character counts on a `k`-cycle -/

private lemma permChar_fin2_n_0 {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 2) n ![n, 0] g : ℚ) = 1 := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n, 0] (by simp [Fin.sum_univ_two]) hg,
    Fin.sum_univ_two]
  have h0 : k ≤ ![n, 0] 0 := by simpa using hkn
  have h1 : ¬ k ≤ ![n, 0] 1 := by simp; omega
  rw [ite_eq_left h0, ite_eq_right h1, add_zero]
  rw [multinomial_eq_of_fun (g := ![n - k, 0]) (by intro i; fin_cases i <;> simp)]
  exact multinomial_fin2_0 (n - k)

private lemma permChar_fin2_n1_1 {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 2) n ![n - 1, 1] g : ℚ) = (n : ℚ) - (k : ℚ) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 1, 1] (by simp [Fin.sum_univ_two]; omega) hg,
    Fin.sum_univ_two]
  have h1 : ¬ k ≤ ![n - 1, 1] 1 := by simp; omega
  rw [ite_eq_right h1, add_zero]
  by_cases h0 : k ≤ n - 1
  · have h0' : k ≤ ![n - 1, 1] 0 := by simpa using h0
    rw [ite_eq_left h0']
    rw [multinomial_eq_of_fun (g := ![n - 1 - k, 1]) (by intro i; fin_cases i <;> simp)]
    rw [multinomial_fin2_1 (n - 1 - k)]
    have hsub : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - 1 - (k : ℚ) := by
      have : n - 1 - k + 1 + k = n := by omega
      have hq : ((n - 1 - k : ℕ) : ℚ) + 1 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
      linarith
    linarith
  · have h0' : ¬ k ≤ ![n - 1, 1] 0 := by simpa using h0
    rw [ite_eq_right h0']
    have hkn_eq : k = n := by omega
    subst hkn_eq; ring

private lemma permChar_fin2_n2_2 {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 2) n ![n - 2, 2] g : ℚ) =
      ((n : ℚ) - k) * (((n : ℚ) - k) - 1) / 2 + (if k = 2 then 1 else 0) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 2, 2] (by simp [Fin.sum_univ_two]; omega) hg,
    Fin.sum_univ_two]
  have hterm0 : (if k ≤ ![n - 2, 2] 0 then
      (Nat.multinomial Finset.univ (Function.update ![n - 2, 2] 0 (![n - 2, 2] 0 - k)) : ℚ) else 0) =
      ((n : ℚ) - k) * (((n : ℚ) - k) - 1) / 2 := by
    by_cases h0 : k ≤ n - 2
    · have h0' : k ≤ ![n - 2, 2] 0 := by simpa using h0
      rw [ite_eq_left h0']
      rw [multinomial_eq_of_fun (g := ![n - 2 - k, 2]) (by intro i; fin_cases i <;> simp)]
      rw [multinomial_fin2_2 (n - 2 - k)]
      have hsub : ((n - 2 - k : ℕ) : ℚ) = (n : ℚ) - 2 - (k : ℚ) := by
        have : n - 2 - k + 2 + k = n := by omega
        have hq : ((n - 2 - k : ℕ) : ℚ) + 2 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
        linarith
      rw [hsub]; ring
    · have h0' : ¬ k ≤ ![n - 2, 2] 0 := by simpa using h0
      rw [ite_eq_right h0']
      have hcases : k = n - 1 ∨ k = n := by omega
      rcases hcases with rfl | rfl
      · have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [this]; ring
      · ring
  have hterm1 : (if k ≤ ![n - 2, 2] 1 then
      (Nat.multinomial Finset.univ (Function.update ![n - 2, 2] 1 (![n - 2, 2] 1 - k)) : ℚ) else 0) =
      if k = 2 then 1 else 0 := by
    by_cases hk : k = 2
    · subst hk
      have h1' : 2 ≤ ![n - 2, 2] 1 := by simp
      rw [ite_eq_left h1', ite_eq_left rfl]
      rw [multinomial_eq_of_fun (g := ![n - 2, 0]) (by intro i; fin_cases i <;> simp)]
      exact multinomial_fin2_0 (n - 2)
    · have hnot : ¬ k ≤ ![n - 2, 2] 1 := by simp; omega
      rw [ite_eq_right hnot, ite_eq_right hk]
  rw [hterm0, hterm1]

private lemma permChar_fin3_n_0_0 {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n, 0, 0] g : ℚ) = 1 := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n, 0, 0] (by simp [Fin.sum_univ_three]) hg,
    Fin.sum_univ_three]
  have h0 : k ≤ ![n, 0, 0] 0 := by simpa using hkn
  have h1 : ¬ k ≤ ![n, 0, 0] 1 := by simp; omega
  have h2 : ¬ k ≤ ![n, 0, 0] 2 := by simp; omega
  rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
  rw [multinomial_eq_of_fun (g := ![n - k, 0, 0]) (by intro i; fin_cases i <;> simp)]
  exact multinomial_fin3_00 (n - k)

private lemma permChar_fin3_n1_1_0 {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n - 1, 1, 0] g : ℚ) = (n : ℚ) - (k : ℚ) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 1, 1, 0]
    (by simp [Fin.sum_univ_three]; omega) hg, Fin.sum_univ_three]
  rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 1, 1, 0] 1),
    ite_eq_right (by simp; omega : ¬ k ≤ ![n - 1, 1, 0] 2), add_zero, add_zero]
  by_cases h0 : k ≤ n - 1
  · rw [ite_eq_left (by simpa using h0 : k ≤ ![n - 1, 1, 0] 0)]
    rw [multinomial_eq_of_fun (g := ![n - 1 - k, 1, 0]) (by intro i; fin_cases i <;> simp)]
    rw [multinomial_fin3_10 (n - 1 - k)]
    have : n - 1 - k + 1 + k = n := by omega
    have hq : ((n - 1 - k : ℕ) : ℚ) + 1 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
    linarith
  · rw [ite_eq_right (by simpa using h0 : ¬ k ≤ ![n - 1, 1, 0] 0)]
    have : k = n := by omega
    subst this; ring

private lemma permChar_fin3_n1_0_1 {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n - 1, 0, 1] g : ℚ) = (n : ℚ) - (k : ℚ) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 1, 0, 1]
    (by simp [Fin.sum_univ_three]; omega) hg, Fin.sum_univ_three]
  rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 1, 0, 1] 1),
    ite_eq_right (by simp; omega : ¬ k ≤ ![n - 1, 0, 1] 2), add_zero, add_zero]
  by_cases h0 : k ≤ n - 1
  · rw [ite_eq_left (by simpa using h0 : k ≤ ![n - 1, 0, 1] 0)]
    rw [multinomial_eq_of_fun (g := ![n - 1 - k, 0, 1]) (by intro i; fin_cases i <;> simp)]
    rw [multinomial_fin3_01 (n - 1 - k)]
    have : n - 1 - k + 1 + k = n := by omega
    have hq : ((n - 1 - k : ℕ) : ℚ) + 1 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
    linarith
  · rw [ite_eq_right (by simpa using h0 : ¬ k ≤ ![n - 1, 0, 1] 0)]
    have : k = n := by omega
    subst this; ring

private lemma permChar_fin3_n2_2_0 {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n - 2, 2, 0] g : ℚ) =
      ((n : ℚ) - k) * (((n : ℚ) - k) - 1) / 2 + (if k = 2 then 1 else 0) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 2, 2, 0]
    (by simp [Fin.sum_univ_three]; omega) hg, Fin.sum_univ_three]
  rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 2, 2, 0] 2), add_zero]
  have hterm0 : (if k ≤ ![n - 2, 2, 0] 0 then
      (Nat.multinomial Finset.univ (Function.update ![n - 2, 2, 0] 0 (![n - 2, 2, 0] 0 - k)) : ℚ)
      else 0) = ((n : ℚ) - k) * (((n : ℚ) - k) - 1) / 2 := by
    by_cases h0 : k ≤ n - 2
    · rw [ite_eq_left (by simpa using h0 : k ≤ ![n - 2, 2, 0] 0)]
      rw [multinomial_eq_of_fun (g := ![n - 2 - k, 2, 0]) (by intro i; fin_cases i <;> simp)]
      rw [multinomial_fin3_20 (n - 2 - k)]
      have : n - 2 - k + 2 + k = n := by omega
      have hq : ((n - 2 - k : ℕ) : ℚ) + 2 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
      have hsub : ((n - 2 - k : ℕ) : ℚ) = (n : ℚ) - 2 - (k : ℚ) := by linarith
      rw [hsub]; ring
    · rw [ite_eq_right (by simpa using h0 : ¬ k ≤ ![n - 2, 2, 0] 0)]
      have hcases : k = n - 1 ∨ k = n := by omega
      rcases hcases with rfl | rfl
      · have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [this]; ring
      · ring
  have hterm1 : (if k ≤ ![n - 2, 2, 0] 1 then
      (Nat.multinomial Finset.univ (Function.update ![n - 2, 2, 0] 1 (![n - 2, 2, 0] 1 - k)) : ℚ)
      else 0) = if k = 2 then 1 else 0 := by
    by_cases hk : k = 2
    · subst hk
      rw [ite_eq_left (by simp : 2 ≤ ![n - 2, 2, 0] 1), ite_eq_left rfl]
      rw [multinomial_eq_of_fun (g := ![n - 2, 0, 0]) (by intro i; fin_cases i <;> simp)]
      exact multinomial_fin3_00 (n - 2)
    · rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 2, 2, 0] 1), ite_eq_right hk]
  rw [hterm0, hterm1]

private lemma permChar_fin3_n2_1_1 {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n - 2, 1, 1] g : ℚ) = ((n : ℚ) - k) * (((n : ℚ) - k) - 1) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 2, 1, 1]
    (by simp [Fin.sum_univ_three]; omega) hg, Fin.sum_univ_three]
  rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 2, 1, 1] 1),
    ite_eq_right (by simp; omega : ¬ k ≤ ![n - 2, 1, 1] 2), add_zero, add_zero]
  by_cases h0 : k ≤ n - 2
  · rw [ite_eq_left (by simpa using h0 : k ≤ ![n - 2, 1, 1] 0)]
    rw [multinomial_eq_of_fun (g := ![n - 2 - k, 1, 1]) (by intro i; fin_cases i <;> simp)]
    rw [multinomial_fin3_11 (n - 2 - k)]
    have : n - 2 - k + 2 + k = n := by omega
    have hq : ((n - 2 - k : ℕ) : ℚ) + 2 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
    have hsub : ((n - 2 - k : ℕ) : ℚ) = (n : ℚ) - 2 - (k : ℚ) := by linarith
    rw [hsub]; ring
  · rw [ite_eq_right (by simpa using h0 : ¬ k ≤ ![n - 2, 1, 1] 0)]
    have hcases : k = n - 1 ∨ k = n := by omega
    rcases hcases with rfl | rfl
    · have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      rw [this]; ring
    · ring

private lemma permChar_fin3_n3_3_0 {n k : ℕ} (hn : 5 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n - 3, 3, 0] g : ℚ) =
      ((n : ℚ) - k) * (((n : ℚ) - k) - 1) * (((n : ℚ) - k) - 2) / 6 +
        (if k = 2 then (n : ℚ) - 2 else 0) + (if k = 3 then 1 else 0) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 3, 3, 0]
    (by simp [Fin.sum_univ_three]; omega) hg, Fin.sum_univ_three]
  rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 3, 3, 0] 2), add_zero]
  have hterm0 : (if k ≤ ![n - 3, 3, 0] 0 then
      (Nat.multinomial Finset.univ (Function.update ![n - 3, 3, 0] 0 (![n - 3, 3, 0] 0 - k)) : ℚ)
      else 0) = ((n : ℚ) - k) * (((n : ℚ) - k) - 1) * (((n : ℚ) - k) - 2) / 6 := by
    by_cases h0 : k ≤ n - 3
    · rw [ite_eq_left (by simpa using h0 : k ≤ ![n - 3, 3, 0] 0)]
      rw [multinomial_eq_of_fun (g := ![n - 3 - k, 3, 0]) (by intro i; fin_cases i <;> simp)]
      rw [multinomial_fin3_30 (n - 3 - k)]
      have : n - 3 - k + 3 + k = n := by omega
      have hq : ((n - 3 - k : ℕ) : ℚ) + 3 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
      have hsub : ((n - 3 - k : ℕ) : ℚ) = (n : ℚ) - 3 - (k : ℚ) := by linarith
      rw [hsub]; ring
    · rw [ite_eq_right (by simpa using h0 : ¬ k ≤ ![n - 3, 3, 0] 0)]
      have hcases : k = n - 2 ∨ k = n - 1 ∨ k = n := by omega
      rcases hcases with rfl | rfl | rfl
      · have : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        rw [this]; ring
      · have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [this]; ring
      · ring
  have hterm1 : (if k ≤ ![n - 3, 3, 0] 1 then
      (Nat.multinomial Finset.univ (Function.update ![n - 3, 3, 0] 1 (![n - 3, 3, 0] 1 - k)) : ℚ)
      else 0) = (if k = 2 then (n : ℚ) - 2 else 0) + (if k = 3 then 1 else 0) := by
    by_cases hk2' : k = 2
    · subst hk2'
      rw [ite_eq_left (by simp : 2 ≤ ![n - 3, 3, 0] 1), ite_eq_left rfl,
        ite_eq_right (by omega : ¬ (2 : ℕ) = 3), add_zero]
      rw [multinomial_eq_of_fun (g := ![n - 3, 1, 0]) (by intro i; fin_cases i <;> simp)]
      rw [multinomial_fin3_10 (n - 3)]
      have : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
      linarith
    · by_cases hk3' : k = 3
      · subst hk3'
        rw [ite_eq_left (by simp : 3 ≤ ![n - 3, 3, 0] 1), ite_eq_right hk2', ite_eq_left rfl,
          zero_add]
        rw [multinomial_eq_of_fun (g := ![n - 3, 0, 0]) (by intro i; fin_cases i <;> simp)]
        exact multinomial_fin3_00 (n - 3)
      · rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 3, 3, 0] 1), ite_eq_right hk2',
          ite_eq_right hk3', add_zero]
  rw [hterm0, hterm1, add_assoc]

private lemma permChar_fin3_n3_2_1 {n k : ℕ} (hn : 5 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g.cycleType = {k}) :
    (permChar (Fin 3) n ![n - 3, 2, 1] g : ℚ) =
      ((n : ℚ) - k) * (((n : ℚ) - k) - 1) * (((n : ℚ) - k) - 2) / 2 +
        (if k = 2 then (n : ℚ) - 2 else 0) := by
  rw [permChar_cycle_eq_sum_multinomial hkn ![n - 3, 2, 1]
    (by simp [Fin.sum_univ_three]; omega) hg, Fin.sum_univ_three]
  rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 3, 2, 1] 2), add_zero]
  have hterm0 : (if k ≤ ![n - 3, 2, 1] 0 then
      (Nat.multinomial Finset.univ (Function.update ![n - 3, 2, 1] 0 (![n - 3, 2, 1] 0 - k)) : ℚ)
      else 0) = ((n : ℚ) - k) * (((n : ℚ) - k) - 1) * (((n : ℚ) - k) - 2) / 2 := by
    by_cases h0 : k ≤ n - 3
    · rw [ite_eq_left (by simpa using h0 : k ≤ ![n - 3, 2, 1] 0)]
      rw [multinomial_eq_of_fun (g := ![n - 3 - k, 2, 1]) (by intro i; fin_cases i <;> simp)]
      rw [multinomial_fin3_21 (n - 3 - k)]
      have : n - 3 - k + 3 + k = n := by omega
      have hq : ((n - 3 - k : ℕ) : ℚ) + 3 + (k : ℚ) = (n : ℚ) := by exact_mod_cast this
      have hsub : ((n - 3 - k : ℕ) : ℚ) = (n : ℚ) - 3 - (k : ℚ) := by linarith
      rw [hsub]; ring
    · rw [ite_eq_right (by simpa using h0 : ¬ k ≤ ![n - 3, 2, 1] 0)]
      have hcases : k = n - 2 ∨ k = n - 1 ∨ k = n := by omega
      rcases hcases with rfl | rfl | rfl
      · have : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        rw [this]; ring
      · have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [this]; ring
      · ring
  have hterm1 : (if k ≤ ![n - 3, 2, 1] 1 then
      (Nat.multinomial Finset.univ (Function.update ![n - 3, 2, 1] 1 (![n - 3, 2, 1] 1 - k)) : ℚ)
      else 0) = if k = 2 then (n : ℚ) - 2 else 0 := by
    by_cases hk : k = 2
    · subst hk
      rw [ite_eq_left (by simp : 2 ≤ ![n - 3, 2, 1] 1), ite_eq_left rfl]
      rw [multinomial_eq_of_fun (g := ![n - 3, 0, 1]) (by intro i; fin_cases i <;> simp)]
      rw [multinomial_fin3_01 (n - 3)]
      have : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
      linarith
    · rw [ite_eq_right (by simp; omega : ¬ k ≤ ![n - 3, 2, 1] 1), ite_eq_right hk]
  rw [hterm0, hterm1]

/-! ## Section 4: Explicit sums over `Equiv.Perm (Fin 2)` and `Equiv.Perm (Fin 3)` -/

private lemma sum_perm_fin1 (F : Equiv.Perm (Fin 1) → ℚ) :
    ∑ π : Equiv.Perm (Fin 1), F π = F 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Equiv.ext; intro x; exact Subsingleton.elim _ _
  rw [huniv, Finset.sum_singleton]

private lemma sum_perm_fin2 (F : Equiv.Perm (Fin 2) → ℚ) :
    ∑ π : Equiv.Perm (Fin 2), F π = F 1 + F (Equiv.swap 0 1) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := congr_arg (fun f : Equiv.Perm (Fin 2) => f 0) h
    simp at this
  have fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro ⟨v, hv⟩
    rcases show v = 0 ∨ v = 1 by omega with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    rcases fin2_cases (π 0) with h0 | h0 <;> rcases fin2_cases (π 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; ext x; fin_cases x <;> simp [h0, h1]
    · exact absurd (h0.trans h1.symm) h01
  rw [huniv, Finset.sum_pair hne]

private lemma sum_perm_fin3 (F : Equiv.Perm (Fin 3) → ℚ) :
    ∑ π : Equiv.Perm (Fin 3), F π =
      F 1 + F (Equiv.swap 1 2) + F (Equiv.swap 0 1) + F (Equiv.swap 0 2) +
        F (Equiv.swap 0 1 * Equiv.swap 1 2) + F (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  let p1 : Equiv.Perm (Fin 3) := 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p6 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hne : ∀ {a b : Equiv.Perm (Fin 3)}, (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → a ≠ b := by
    intro a b h heq
    rcases h with h | h
    · exact h (congr_arg (fun f : Equiv.Perm (Fin 3) => f 0) heq)
    · exact h (congr_arg (fun f : Equiv.Perm (Fin 3) => f 1) heq)
  have fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro ⟨v, hv⟩
    rcases show v = 0 ∨ v = 1 ∨ v = 2 by omega with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have perm_eq_of_vals : ∀ {a b : Equiv.Perm (Fin 3)}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
    intro a b h0 h1 h2
    apply Equiv.ext; intro x
    rcases fin3_cases x with rfl | rfl | rfl <;> assumption
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p1, p2, p3, p4, p5, p6} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    rcases fin3_cases (π 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (π 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (π 2) with h2 | h2 | h2
    all_goals first
      | exact absurd (h0.trans h1.symm) h01
      | exact absurd (h0.trans h2.symm) h02
      | exact absurd (h1.trans h2.symm) h12
      | (left; exact perm_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
      | (right; left; exact perm_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
      | (right; right; left; exact perm_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
      | (right; right; right; left; exact perm_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
      | (right; right; right; right; left; exact perm_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
      | (right; right; right; right; right; exact perm_eq_of_vals (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
  have h1not : p1 ∉ ({p2, p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨hne (Or.inr (by decide)), hne (Or.inl (by decide)), hne (Or.inl (by decide)),
      hne (Or.inl (by decide)), hne (Or.inl (by decide))⟩
  have h2not : p2 ∉ ({p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨hne (Or.inl (by decide)), hne (Or.inl (by decide)), hne (Or.inl (by decide)),
      hne (Or.inl (by decide))⟩
  have h3not : p3 ∉ ({p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨hne (Or.inl (by decide)), hne (Or.inr (by decide)), hne (Or.inl (by decide))⟩
  have h4not : p4 ∉ ({p5, p6} : Finset (Equiv.Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨hne (Or.inl (by decide)), hne (Or.inr (by decide))⟩
  have h5not : p5 ≠ p6 := hne (Or.inl (by decide))
  rw [huniv, Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_insert h3not,
    Finset.sum_insert h4not, Finset.sum_pair h5not]
  ring

private lemma permChar_eq_of_fun {m n : ℕ} {α β : Fin m → ℕ} {g : Equiv.Perm (Fin n)}
    (h : ∀ i, α i = β i) : permChar (Fin m) n α g = permChar (Fin m) n β g := by
  congr 1; exact funext h

/-! ## Section 5: Direct rows `[n]`, `B`, `T`, `H`, `A` -/

private lemma isPartition_triv {n : ℕ} (hn : 1 ≤ n) : IsPartition n [n] :=
  ⟨by simp, by intro x hx; simp at hx; omega, by simp⟩

private lemma isPartition_B {n : ℕ} (hn : 2 ≤ n) : IsPartition n [n - 1, 1] :=
  ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩

private lemma isPartition_T {n : ℕ} (hn : 4 ≤ n) : IsPartition n [n - 2, 2] :=
  ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩

private lemma isPartition_H {n : ℕ} (hn : 3 ≤ n) : IsPartition n [n - 2, 1, 1] :=
  ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp; omega⟩

private lemma isPartition_A {n : ℕ} (hn : 5 ≤ n) : IsPartition n [n - 3, 2, 1] :=
  ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp; omega⟩

/-- Normalized Murnaghan–Nakayama character of the trivial partition `[n]` at any `k`-cycle
(`2 ≤ k ≤ n`): `mnChi [n] n k = 1`. -/
theorem mnChi_triv {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Spectrum.mnChi [n] n k = 1 := by
  have hn : 1 ≤ n := by omega
  have hl := isPartition_triv hn
  obtain ⟨g, hg⟩ := exists_perm_cycleType_singleton hk2 hkn
  have hdim : (Spectrum.dim [n] : ℚ) = 1 := by
    rw [← (frobChar_one_eq_dim hl (by simp : [n].length ≤ 1)).1, frobChar_eq_sum_permChar,
      sum_perm_fin1]
    have hle : ∀ i : Fin 1, 1 - 1 - ((1 : Equiv.Perm (Fin 1)) i).val ≤ betaVec 1 [n] i := by
      intro i; fin_cases i; simp [betaVec]
    rw [ite_eq_left hle, map_one, Units.val_one, Int.cast_one, one_mul]
    rw [permChar_eq_of_fun (β := ![n]) (by intro i; fin_cases i; simp [betaVec])]
    rw [permChar_one_eq_multinomial ![n] (by simp)]
    exact multinomial_fin1 n
  have hcyc : (Spectrum.mnCycle [n] k : ℚ) = 1 := by
    rw [← frobChar_cycle_eq_mnCycle hl (by simp : [n].length ≤ 1) hk2 hkn hg,
      frobChar_eq_sum_permChar, sum_perm_fin1]
    have hle : ∀ i : Fin 1, 1 - 1 - ((1 : Equiv.Perm (Fin 1)) i).val ≤ betaVec 1 [n] i := by
      intro i; fin_cases i; simp [betaVec]
    rw [ite_eq_left hle, map_one, Units.val_one, Int.cast_one, one_mul]
    rw [permChar_eq_of_fun (β := ![n]) (by intro i; fin_cases i; simp [betaVec])]
    rw [permChar_cycle_eq_sum_multinomial hkn ![n] (by simp) hg, Fin.sum_univ_one]
    rw [ite_eq_left (by simpa using hkn : k ≤ ![n] 0)]
    rw [multinomial_eq_of_fun (g := ![n - k]) (by intro i; fin_cases i; simp)]
    exact multinomial_fin1 (n - k)
  unfold Spectrum.mnChi
  rw [hcyc, hdim, div_one]

/-- Row B (`[n - 1, 1]`): `chiB n k = mnChi [n - 1, 1] n k` for all `n ≥ 2` and `2 ≤ k ≤ n`. -/
theorem mnChi_B {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    chiB n k = Spectrum.mnChi [n - 1, 1] n k := by
  have hl := isPartition_B hn
  obtain ⟨g, hg⟩ := exists_perm_cycleType_singleton hk2 hkn
  have hle1 : ∀ i : Fin 2, 2 - 1 - ((1 : Equiv.Perm (Fin 2)) i).val ≤ betaVec 2 [n - 1, 1] i := by
    intro i; fin_cases i <;> simp [betaVec]
  have hle2 : ∀ i : Fin 2, 2 - 1 - (Equiv.swap (0 : Fin 2) 1 i).val ≤ betaVec 2 [n - 1, 1] i := by
    intro i; fin_cases i <;> simp [betaVec]
  have hfrob : ∀ x : Equiv.Perm (Fin n),
      frobChar 2 n (betaVec 2 [n - 1, 1]) x =
        (permChar (Fin 2) n ![n - 1, 1] x : ℚ) - (permChar (Fin 2) n ![n, 0] x : ℚ) := by
    intro x
    rw [frobChar_eq_sum_permChar, sum_perm_fin2, ite_eq_left hle1, ite_eq_left hle2]
    have hs1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℚ) = 1 := by simp
    have hs2 : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    rw [hs1, hs2, one_mul, neg_one_mul]
    have hα1 : (fun i : Fin 2 => betaVec 2 [n - 1, 1] i - (2 - 1 - ((1 : Equiv.Perm (Fin 2)) i).val)) =
        ![n - 1, 1] := funext fun i => by fin_cases i <;> simp [betaVec]
    have hα2 : (fun i : Fin 2 => betaVec 2 [n - 1, 1] i - (2 - 1 - (Equiv.swap (0 : Fin 2) 1 i).val)) =
        ![n, 0] := funext fun i => by fin_cases i <;> (simp [betaVec]; try omega)
    rw [hα1, hα2]
    ring
  have hdim : (Spectrum.dim [n - 1, 1] : ℚ) = (n : ℚ) - 1 := by
    rw [← (frobChar_one_eq_dim (m := 2) hl (by simp)).1, hfrob]
    rw [permChar_one_eq_multinomial ![n - 1, 1] (by simp [Fin.sum_univ_two]; omega),
      permChar_one_eq_multinomial ![n, 0] (by simp [Fin.sum_univ_two]),
      multinomial_fin2_1 (n - 1), multinomial_fin2_0 n]
    have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    linarith
  have hcyc : (Spectrum.mnCycle [n - 1, 1] k : ℚ) = ((n : ℚ) - k) - 1 := by
    rw [← frobChar_cycle_eq_mnCycle (m := 2) hl (by simp) hk2 hkn hg, hfrob]
    rw [permChar_fin2_n1_1 hn hk2 hkn hg, permChar_fin2_n_0 hk2 hkn hg]
  unfold chiB Spectrum.mnChi
  rw [hcyc, hdim]

/-- Row T (`[n - 2, 2]`): `chiT n k = mnChi [n - 2, 2] n k` for all `n ≥ 4` and `2 ≤ k ≤ n`. -/
theorem mnChi_T {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    chiT n k = Spectrum.mnChi [n - 2, 2] n k := by
  have hl := isPartition_T hn
  obtain ⟨g, hg⟩ := exists_perm_cycleType_singleton hk2 hkn
  have hle1 : ∀ i : Fin 2, 2 - 1 - ((1 : Equiv.Perm (Fin 2)) i).val ≤ betaVec 2 [n - 2, 2] i := by
    intro i; fin_cases i <;> simp [betaVec]
  have hle2 : ∀ i : Fin 2, 2 - 1 - (Equiv.swap (0 : Fin 2) 1 i).val ≤ betaVec 2 [n - 2, 2] i := by
    intro i; fin_cases i <;> simp [betaVec]
  have hfrob : ∀ x : Equiv.Perm (Fin n),
      frobChar 2 n (betaVec 2 [n - 2, 2]) x =
        (permChar (Fin 2) n ![n - 2, 2] x : ℚ) - (permChar (Fin 2) n ![n - 1, 1] x : ℚ) := by
    intro x
    rw [frobChar_eq_sum_permChar, sum_perm_fin2, ite_eq_left hle1, ite_eq_left hle2]
    have hs1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℚ) = 1 := by simp
    have hs2 : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    rw [hs1, hs2, one_mul, neg_one_mul]
    have hα1 : (fun i : Fin 2 => betaVec 2 [n - 2, 2] i - (2 - 1 - ((1 : Equiv.Perm (Fin 2)) i).val)) =
        ![n - 2, 2] := funext fun i => by fin_cases i <;> simp [betaVec]
    have hα2 : (fun i : Fin 2 => betaVec 2 [n - 2, 2] i - (2 - 1 - (Equiv.swap (0 : Fin 2) 1 i).val)) =
        ![n - 1, 1] := funext fun i => by fin_cases i <;> (simp [betaVec]; try omega)
    rw [hα1, hα2]
    ring
  have hdim : (Spectrum.dim [n - 2, 2] : ℚ) = (n : ℚ) * ((n : ℚ) - 3) / 2 := by
    rw [← (frobChar_one_eq_dim (m := 2) hl (by simp)).1, hfrob]
    rw [permChar_one_eq_multinomial ![n - 2, 2] (by simp [Fin.sum_univ_two]; omega),
      permChar_one_eq_multinomial ![n - 1, 1] (by simp [Fin.sum_univ_two]; omega),
      multinomial_fin2_2 (n - 2), multinomial_fin2_1 (n - 1)]
    have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [h1, h2]; ring
  have hcyc : (Spectrum.mnCycle [n - 2, 2] k : ℚ) =
      (((n : ℚ) - k) * (((n : ℚ) - k) - 3) + (if k = 2 then 2 else 0)) / 2 := by
    rw [← frobChar_cycle_eq_mnCycle (m := 2) hl (by simp) hk2 hkn hg, hfrob]
    rw [permChar_fin2_n2_2 hn hk2 hkn hg, permChar_fin2_n1_1 (by omega) hk2 hkn hg]
    split_ifs <;> ring
  unfold chiT Spectrum.mnChi
  rw [hcyc, hdim, div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- Row H (`[n - 2, 1, 1]`): `chiH n k = mnChi [n - 2, 1, 1] n k` for all `n ≥ 4` and `2 ≤ k ≤ n`. -/
theorem mnChi_H {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    chiH n k = Spectrum.mnChi [n - 2, 1, 1] n k := by
  have hl : IsPartition n [n - 2, 1, 1] := isPartition_H (by omega)
  obtain ⟨g, hg⟩ := exists_perm_cycleType_singleton hk2 hkn
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p6 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hle1 : ∀ i : Fin 3, 3 - 1 - ((1 : Equiv.Perm (Fin 3)) i).val ≤ betaVec 3 [n - 2, 1, 1] i := by
    intro i; fin_cases i <;> simp [betaVec]
  have hle2 : ∀ i : Fin 3, 3 - 1 - (Equiv.swap (1 : Fin 3) 2 i).val ≤ betaVec 3 [n - 2, 1, 1] i := by
    intro i; fin_cases i <;> (simp [betaVec]; try omega)
  have hle3 : ∀ i : Fin 3, 3 - 1 - (Equiv.swap (0 : Fin 3) 1 i).val ≤ betaVec 3 [n - 2, 1, 1] i := by
    intro i
    have hv2 : (Equiv.swap (0 : Fin 3) 1 2).val = 2 := by decide
    fin_cases i
    · simp [betaVec]
    · simp [betaVec]
    · simp [betaVec, hv2]
  have hnot4 : ¬ ∀ i : Fin 3, 3 - 1 - (Equiv.swap (0 : Fin 3) 2 i).val ≤ betaVec 3 [n - 2, 1, 1] i := by
    intro h; have h2 := h 2
    simp [betaVec] at h2
  have hnot5 : ¬ ∀ i : Fin 3, 3 - 1 - (p5 i).val ≤ betaVec 3 [n - 2, 1, 1] i := by
    intro h; have h2 := h 2
    have hv : (p5 2).val = 0 := by decide
    simp [betaVec, hv] at h2
  have hle6 : ∀ i : Fin 3, 3 - 1 - (p6 i).val ≤ betaVec 3 [n - 2, 1, 1] i := by
    intro i
    have hv0 : (p6 0).val = 2 := by decide
    have hv1 : (p6 1).val = 0 := by decide
    have hv2 : (p6 2).val = 1 := by decide
    fin_cases i
    · simp [betaVec, hv0]
    · simp [betaVec, hv1]
    · simp [betaVec, hv2]
  have hfrob : ∀ x : Equiv.Perm (Fin n),
      frobChar 3 n (betaVec 3 [n - 2, 1, 1]) x =
        (permChar (Fin 3) n ![n - 2, 1, 1] x : ℚ) -
        (permChar (Fin 3) n ![n - 2, 2, 0] x : ℚ) -
        (permChar (Fin 3) n ![n - 1, 0, 1] x : ℚ) +
        (permChar (Fin 3) n ![n, 0, 0] x : ℚ) := by
    intro x
    rw [frobChar_eq_sum_permChar, sum_perm_fin3]
    change (if ∀ i, _ then _ else 0) + (if ∀ i, _ then _ else 0) + (if ∀ i, _ then _ else 0) +
      (if ∀ i, _ then _ else 0) + (if ∀ i, 3 - 1 - (p5 i).val ≤ _ then _ else 0) +
      (if ∀ i, 3 - 1 - (p6 i).val ≤ _ then _ else 0) = _
    rw [ite_eq_left hle1, ite_eq_left hle2, ite_eq_left hle3, ite_eq_right hnot4,
      ite_eq_right hnot5, ite_eq_left hle6]
    have hs1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) : ℚ) = 1 := by simp
    have hs2 : ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    have hs3 : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    have hs6 : ((Equiv.Perm.sign p6 : ℤ) : ℚ) = 1 := by
      dsimp only [p6]
      rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
    rw [hs1, hs2, hs3, hs6]
    have hα1 : (fun i : Fin 3 => betaVec 3 [n - 2, 1, 1] i - (3 - 1 - ((1 : Equiv.Perm (Fin 3)) i).val)) =
        ![n - 2, 1, 1] := funext fun i => by fin_cases i <;> simp [betaVec]
    have hα2 : (fun i : Fin 3 => betaVec 3 [n - 2, 1, 1] i - (3 - 1 - (Equiv.swap (1 : Fin 3) 2 i).val)) =
        ![n - 2, 2, 0] := funext fun i => by
          have hv0 : (Equiv.swap (1 : Fin 3) 2 0).val = 0 := by decide
          fin_cases i
          · simp [betaVec, hv0]
          · simp [betaVec]
          · simp [betaVec]
    have hα3 : (fun i : Fin 3 => betaVec 3 [n - 2, 1, 1] i - (3 - 1 - (Equiv.swap (0 : Fin 3) 1 i).val)) =
        ![n - 1, 0, 1] := funext fun i => by
          have hv2 : (Equiv.swap (0 : Fin 3) 1 2).val = 2 := by decide
          fin_cases i
          · simp [betaVec]; omega
          · simp [betaVec]
          · simp [betaVec, hv2]
    have hα6 : (fun i : Fin 3 => betaVec 3 [n - 2, 1, 1] i - (3 - 1 - (p6 i).val)) =
        ![n, 0, 0] := funext fun i => by
          have hv0 : (p6 0).val = 2 := by decide
          have hv1 : (p6 1).val = 0 := by decide
          have hv2 : (p6 2).val = 1 := by decide
          fin_cases i
          · simp [betaVec, hv0]; omega
          · simp [betaVec, hv1]
          · simp [betaVec, hv2]
    rw [hα1, hα2, hα3, hα6]
    ring
  have hdim : (Spectrum.dim [n - 2, 1, 1] : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
    rw [← (frobChar_one_eq_dim (m := 3) hl (by simp)).1, hfrob]
    rw [permChar_one_eq_multinomial ![n - 2, 1, 1] (by simp [Fin.sum_univ_three]; omega),
      permChar_one_eq_multinomial ![n - 2, 2, 0] (by simp [Fin.sum_univ_three]; omega),
      permChar_one_eq_multinomial ![n - 1, 0, 1] (by simp [Fin.sum_univ_three]; omega),
      permChar_one_eq_multinomial ![n, 0, 0] (by simp [Fin.sum_univ_three]),
      multinomial_fin3_11 (n - 2), multinomial_fin3_20 (n - 2),
      multinomial_fin3_01 (n - 1), multinomial_fin3_00 n]
    have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [h1, h2]; ring
  have hcyc : (Spectrum.mnCycle [n - 2, 1, 1] k : ℚ) =
      ((((n : ℚ) - k) - 1) * (((n : ℚ) - k) - 2) - (if k = 2 then 2 else 0)) / 2 := by
    rw [← frobChar_cycle_eq_mnCycle (m := 3) hl (by simp) hk2 hkn hg, hfrob]
    rw [permChar_fin3_n2_1_1 hn hk2 hkn hg, permChar_fin3_n2_2_0 hn hk2 hkn hg,
      permChar_fin3_n1_0_1 (by omega) hk2 hkn hg, permChar_fin3_n_0_0 hk2 hkn hg]
    split_ifs <;> ring
  unfold chiH Spectrum.mnChi
  rw [hcyc, hdim, div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- Row A (`[n - 3, 2, 1]`): `chiA n k = mnChi [n - 3, 2, 1] n k` for all `n ≥ 5` and `2 ≤ k ≤ n`. -/
theorem mnChi_A {n k : ℕ} (hn : 5 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    chiA n k = Spectrum.mnChi [n - 3, 2, 1] n k := by
  have hl : IsPartition n [n - 3, 2, 1] := isPartition_A hn
  obtain ⟨g, hg⟩ := exists_perm_cycleType_singleton hk2 hkn
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p6 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hle1 : ∀ i : Fin 3, 3 - 1 - ((1 : Equiv.Perm (Fin 3)) i).val ≤ betaVec 3 [n - 3, 2, 1] i := by
    intro i; fin_cases i <;> simp [betaVec]
  have hle2 : ∀ i : Fin 3, 3 - 1 - (Equiv.swap (1 : Fin 3) 2 i).val ≤ betaVec 3 [n - 3, 2, 1] i := by
    intro i; fin_cases i <;> (simp [betaVec]; try omega)
  have hle3 : ∀ i : Fin 3, 3 - 1 - (Equiv.swap (0 : Fin 3) 1 i).val ≤ betaVec 3 [n - 3, 2, 1] i := by
    intro i
    have hv2 : (Equiv.swap (0 : Fin 3) 1 2).val = 2 := by decide
    fin_cases i
    · simp [betaVec]
    · simp [betaVec]
    · simp [betaVec, hv2]
  have hnot4 : ¬ ∀ i : Fin 3, 3 - 1 - (Equiv.swap (0 : Fin 3) 2 i).val ≤ betaVec 3 [n - 3, 2, 1] i := by
    intro h; have h2 := h 2
    simp [betaVec] at h2
  have hnot5 : ¬ ∀ i : Fin 3, 3 - 1 - (p5 i).val ≤ betaVec 3 [n - 3, 2, 1] i := by
    intro h; have h2 := h 2
    have hv : (p5 2).val = 0 := by decide
    simp [betaVec, hv] at h2
  have hle6 : ∀ i : Fin 3, 3 - 1 - (p6 i).val ≤ betaVec 3 [n - 3, 2, 1] i := by
    intro i
    have hv0 : (p6 0).val = 2 := by decide
    have hv1 : (p6 1).val = 0 := by decide
    have hv2 : (p6 2).val = 1 := by decide
    fin_cases i
    · simp [betaVec, hv0]
    · simp [betaVec, hv1]
    · simp [betaVec, hv2]
  have hfrob : ∀ x : Equiv.Perm (Fin n),
      frobChar 3 n (betaVec 3 [n - 3, 2, 1]) x =
        (permChar (Fin 3) n ![n - 3, 2, 1] x : ℚ) -
        (permChar (Fin 3) n ![n - 3, 3, 0] x : ℚ) -
        (permChar (Fin 3) n ![n - 2, 1, 1] x : ℚ) +
        (permChar (Fin 3) n ![n - 1, 1, 0] x : ℚ) := by
    intro x
    rw [frobChar_eq_sum_permChar, sum_perm_fin3]
    change (if ∀ i, _ then _ else 0) + (if ∀ i, _ then _ else 0) + (if ∀ i, _ then _ else 0) +
      (if ∀ i, _ then _ else 0) + (if ∀ i, 3 - 1 - (p5 i).val ≤ _ then _ else 0) +
      (if ∀ i, 3 - 1 - (p6 i).val ≤ _ then _ else 0) = _
    rw [ite_eq_left hle1, ite_eq_left hle2, ite_eq_left hle3, ite_eq_right hnot4,
      ite_eq_right hnot5, ite_eq_left hle6]
    have hs1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) : ℚ) = 1 := by simp
    have hs2 : ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    have hs3 : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    have hs6 : ((Equiv.Perm.sign p6 : ℤ) : ℚ) = 1 := by
      dsimp only [p6]
      rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
    rw [hs1, hs2, hs3, hs6]
    have hα1 : (fun i : Fin 3 => betaVec 3 [n - 3, 2, 1] i - (3 - 1 - ((1 : Equiv.Perm (Fin 3)) i).val)) =
        ![n - 3, 2, 1] := funext fun i => by fin_cases i <;> simp [betaVec]
    have hα2 : (fun i : Fin 3 => betaVec 3 [n - 3, 2, 1] i - (3 - 1 - (Equiv.swap (1 : Fin 3) 2 i).val)) =
        ![n - 3, 3, 0] := funext fun i => by
          have hv0 : (Equiv.swap (1 : Fin 3) 2 0).val = 0 := by decide
          fin_cases i
          · simp [betaVec, hv0]
          · simp [betaVec]
          · simp [betaVec]
    have hα3 : (fun i : Fin 3 => betaVec 3 [n - 3, 2, 1] i - (3 - 1 - (Equiv.swap (0 : Fin 3) 1 i).val)) =
        ![n - 2, 1, 1] := funext fun i => by
          have hv2 : (Equiv.swap (0 : Fin 3) 1 2).val = 2 := by decide
          fin_cases i
          · simp [betaVec]; omega
          · simp [betaVec]
          · simp [betaVec, hv2]
    have hα6 : (fun i : Fin 3 => betaVec 3 [n - 3, 2, 1] i - (3 - 1 - (p6 i).val)) =
        ![n - 1, 1, 0] := funext fun i => by
          have hv0 : (p6 0).val = 2 := by decide
          have hv1 : (p6 1).val = 0 := by decide
          have hv2 : (p6 2).val = 1 := by decide
          fin_cases i
          · simp [betaVec, hv0]; omega
          · simp [betaVec, hv1]
          · simp [betaVec, hv2]
    rw [hα1, hα2, hα3, hα6]
    ring
  have hdim : (Spectrum.dim [n - 3, 2, 1] : ℚ) = (n : ℚ) * ((n : ℚ) - 2) * ((n : ℚ) - 4) / 3 := by
    rw [← (frobChar_one_eq_dim (m := 3) hl (by simp)).1, hfrob]
    rw [permChar_one_eq_multinomial ![n - 3, 2, 1] (by simp [Fin.sum_univ_three]; omega),
      permChar_one_eq_multinomial ![n - 3, 3, 0] (by simp [Fin.sum_univ_three]; omega),
      permChar_one_eq_multinomial ![n - 2, 1, 1] (by simp [Fin.sum_univ_three]; omega),
      permChar_one_eq_multinomial ![n - 1, 1, 0] (by simp [Fin.sum_univ_three]; omega),
      multinomial_fin3_21 (n - 3), multinomial_fin3_30 (n - 3),
      multinomial_fin3_11 (n - 2), multinomial_fin3_10 (n - 1)]
    have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    have h3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    rw [h1, h2, h3]; ring
  have hcyc : (Spectrum.mnCycle [n - 3, 2, 1] k : ℚ) =
      (((n : ℚ) - k) * (((n : ℚ) - k) - 2) * (((n : ℚ) - k) - 4) - (if k = 3 then 3 else 0)) / 3 := by
    rw [← frobChar_cycle_eq_mnCycle (m := 3) hl (by simp) hk2 hkn hg, hfrob]
    rw [permChar_fin3_n3_2_1 hn hk2 hkn hg, permChar_fin3_n3_3_0 hn hk2 hkn hg,
      permChar_fin3_n2_1_1 (by omega) hk2 hkn hg, permChar_fin3_n1_1_0 (by omega) hk2 hkn hg]
    split_ifs <;> ring
  unfold chiA Spectrum.mnChi
  rw [hcyc, hdim, div_div_div_cancel_right₀ (by norm_num : (3 : ℚ) ≠ 0)]

/-! ## Section 6: Transposition symmetry of `conjP`, `dim`, `mnCycle`, and `mnChi` -/

private lemma sum_range_getD (L : List ℕ) :
    ∑ i ∈ Finset.range L.length, L.getD i 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    simpa using congr_arg (a + ·) ih

private lemma getD_le_headD {n : ℕ} {l : List ℕ} (hl : IsPartition n l) (i : ℕ) :
    l.getD i 0 ≤ l.headD 0 := by
  cases l with
  | nil => simp
  | cons a t =>
    have h := hl.getD_antitone (Nat.zero_le i)
    simpa using h

/-- The conjugate `Spectrum.conjP l` of a valid partition of `n` is a valid partition of `n`. -/
theorem conjP_isPartition {n : ℕ} {l : List ℕ} (hl : IsPartition n l) :
    IsPartition n (Spectrum.conjP l) := by
  have hlen : (Spectrum.conjP l).length = l.headD 0 := by simp [Spectrum.conjP]
  have hpos : ∀ x ∈ Spectrum.conjP l, 0 < x := by
    intro x hx
    unfold Spectrum.conjP at hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_range] at hj
    cases l with
    | nil => simp at hj
    | cons a t =>
      simp only [List.headD_cons] at hj
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hj⟩)
  have hpw : (Spectrum.conjP l).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hlen] at hi hj
    simp only [Spectrum.conjP, List.getElem_map, List.getElem_range]
    have hmono : ∀ (L : List ℕ),
        (L.filter fun x => j < x).length ≤ (L.filter fun x => i < x).length := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons]
        by_cases hja : j < a
        · have hia : i < a := lt_trans hij hja
          simp [hja, hia, ih]
        · by_cases hia : i < a
          · simp [hja, hia]; omega
          · simp [hja, hia, ih]
    exact hmono l
  have hsum : (Spectrum.conjP l).sum = n := by
    rw [← sum_range_getD, hlen]
    have hstep1 : ∑ j ∈ Finset.range (l.headD 0), (Spectrum.conjP l).getD j 0 =
        ∑ j ∈ Finset.range (l.headD 0),
          ((Finset.range l.length).filter fun i => j < l.getD i 0).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : (Finset.range l.length).filter (fun i => j < l.getD i 0) =
          Finset.range ((Spectrum.conjP l).getD j 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, ← lt_conjP_iff hl]
        constructor
        · exact fun h => h.2
        · intro hi
          refine ⟨?_, hi⟩
          have hlt := (lt_conjP_iff hl).mp hi
          by_contra hge
          rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hlt
          omega
      rw [hsub, Finset.card_range]
    rw [hstep1]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hstep2 : ∑ i ∈ Finset.range l.length,
        ∑ j ∈ Finset.range (l.headD 0), (if j < l.getD i 0 then 1 else 0) =
        ∑ i ∈ Finset.range l.length, l.getD i 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hsub : (Finset.range (l.headD 0)).filter (fun j => j < l.getD i 0) =
          Finset.range (l.getD i 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        have hle := getD_le_headD hl i
        omega
      rw [hsub, Finset.card_range]
    rw [hstep2, sum_range_getD, hl.1]
  exact ⟨hsum, hpos, hpw⟩

/-- `conjP` is an involution on valid partitions. -/
theorem conjP_conjP {n : ℕ} {l : List ℕ} (hl : IsPartition n l) :
    Spectrum.conjP (Spectrum.conjP l) = l := by
  have hl' := conjP_isPartition hl
  have hget : ∀ i : ℕ, (Spectrum.conjP (Spectrum.conjP l)).getD i 0 = l.getD i 0 := by
    intro i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (lt_conjP_iff hl).mpr hlt
      have h2 := (lt_conjP_iff hl').mpr h1
      exact lt_irrefl _ h2
    · have h1 := (lt_conjP_iff hl').mp hgt
      have h2 := (lt_conjP_iff hl).mp h1
      exact lt_irrefl _ h2
  have hlen : (Spectrum.conjP (Spectrum.conjP l)).length = l.length := by
    have hclen : (Spectrum.conjP (Spectrum.conjP l)).length = (Spectrum.conjP l).headD 0 := by
      simp [Spectrum.conjP]
    rw [hclen]
    cases l with
    | nil => simp [Spectrum.conjP]
    | cons a t =>
      have ha : 0 < a := hl.2.1 a List.mem_cons_self
      have hpos_len : 0 < (Spectrum.conjP (a :: t)).length := by simp [Spectrum.conjP]; omega
      have hhd : (Spectrum.conjP (a :: t)).headD 0 = (Spectrum.conjP (a :: t)).getD 0 0 := by
        cases Spectrum.conjP (a :: t) <;> simp
      rw [hhd, List.getD_eq_getElem _ _ hpos_len]
      simp only [Spectrum.conjP, List.getElem_map, List.getElem_range]
      have hfilt : ((a :: t).filter fun x => decide (0 < x)) = a :: t := by
        rw [List.filter_eq_self]
        intro x hx; simpa using hl.2.1 x hx
      rw [hfilt]
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i
  rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h

/-- Hook-length product is invariant under transposition of a valid partition. -/
theorem hookProd_conjP {n : ℕ} {l : List ℕ} (hl : IsPartition n l) :
    Spectrum.hookProd (Spectrum.conjP l) = Spectrum.hookProd l := by
  have hl' := conjP_isPartition hl
  have hcc := conjP_conjP hl
  have hlist_prod : ∀ (N : ℕ) (f : ℕ → ℕ),
      ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, Finset.prod_range_succ]
  have hrewrite : ∀ {m : ℕ} (p : List ℕ),
      Spectrum.hookProd p =
        ∏ c ∈ (Finset.range p.length).sigma (fun i => Finset.range (p.getD i 0)),
          ((p.getD c.1 0 - c.2) + ((Spectrum.conjP p).getD c.2 0 - c.1) - 1) := by
    intro m p
    unfold Spectrum.hookProd
    rw [hlist_prod, Finset.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => hlist_prod _ _
  rw [hrewrite (m := n) (Spectrum.conjP l), hrewrite (m := n) l]
  refine Finset.prod_bij (fun c _ => (⟨c.2, c.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hc ⊢
    have hj : c.1 < l.getD c.2 0 := (lt_conjP_iff hl).mp hc.2
    have hi : c.2 < l.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hj
      omega
    exact ⟨hi, hj⟩
  · intro c₁ _ c₂ _ heq
    have h1 : c₁.snd = c₂.snd := congr_arg Sigma.fst heq
    have h2 : c₁.fst = c₂.fst := congr_arg Sigma.snd heq
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro c hc
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hc
    refine ⟨⟨c.2, c.1⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    have hi' : c.1 < (Spectrum.conjP l).getD c.2 0 := (lt_conjP_iff hl).mpr hc.2
    have hj' : c.2 < (Spectrum.conjP l).length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hi'
      omega
    exact ⟨hj', hi'⟩
  · intro c _
    simp only [hcc]
    omega

/-- Hook-length degree `Spectrum.dim` is invariant under transposition of a valid partition. -/
theorem dim_conjP {n : ℕ} {l : List ℕ} (hl : IsPartition n l) :
    Spectrum.dim (Spectrum.conjP l) = Spectrum.dim l := by
  unfold Spectrum.dim
  rw [(conjP_isPartition hl).1, hl.1, hookProd_conjP hl]

/-- **Reflected-complement beta-set duality:** in any `r`-by-`s` bounding rectangle (`l.length ≤ r`,
`l.headD 0 ≤ s`), the `s`-padded beta-set of `conjP l` is the reflected complement in
`{0, …, r + s - 1}` of the `r`-padded beta-set of `l`. -/
theorem betaVec_conjP_reflected_complement {n r s : ℕ} {l : List ℕ} (hl : IsPartition n l)
    (hr : l.length ≤ r) (hs : l.headD 0 ≤ s) :
    ∀ z < r + s,
      z ∈ Set.range (betaVec s (Spectrum.conjP l)) ↔
        r + s - 1 - z ∉ Set.range (betaVec r l) := by
  have hl' := conjP_isPartition hl
  let A : Finset ℕ := Finset.univ.image (betaVec r l)
  let B : Finset ℕ := Finset.univ.image (fun j : Fin s => r + s - 1 - betaVec s (Spectrum.conjP l) j)
  have hβ_lt : ∀ i : Fin r, betaVec r l i < r + s := by
    intro i
    have hli : l.getD i.val 0 ≤ s := le_trans (getD_le_headD hl i.val) hs
    dsimp [betaVec]; omega
  have hβ'_lt : ∀ j : Fin s, betaVec s (Spectrum.conjP l) j < r + s := by
    intro j
    have hlj : (Spectrum.conjP l).getD j.val 0 ≤ r := by
      by_contra hgt; push Not at hgt
      have h1 : j.val < l.getD r 0 := (lt_conjP_iff hl).mp hgt
      rw [List.getD_eq_default _ _ hr] at h1
      omega
    dsimp [betaVec]; omega
  have hA_sub : A ⊆ Finset.range (r + s) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Finset.mem_range.mpr (hβ_lt i)
  have hB_sub : B ⊆ Finset.range (r + s) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    have := hβ'_lt j
    exact Finset.mem_range.mpr (by omega)
  have hA_card : A.card = r := by
    rw [Finset.card_image_of_injective _ (betaVec_strictAnti hl).injective, Finset.card_univ,
      Fintype.card_fin]
  have hB_inj : Function.Injective (fun j : Fin s => r + s - 1 - betaVec s (Spectrum.conjP l) j) := by
    intro j₁ j₂ heq
    dsimp only at heq
    have h1 := hβ'_lt j₁
    have h2 := hβ'_lt j₂
    have : betaVec s (Spectrum.conjP l) j₁ = betaVec s (Spectrum.conjP l) j₂ := by omega
    exact (betaVec_strictAnti hl').injective this
  have hB_card : B.card = s := by
    rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_image] at hxA hxB
    obtain ⟨i, _, rfl⟩ := hxA
    obtain ⟨j, _, heq⟩ := hxB
    have h2 := hβ'_lt j
    have hsum : betaVec r l i + betaVec s (Spectrum.conjP l) j = r + s - 1 := by omega
    dsimp [betaVec] at hsum
    by_cases hji : j.val < l.getD i.val 0
    · have hij : i.val < (Spectrum.conjP l).getD j.val 0 := (lt_conjP_iff hl).mpr hji
      omega
    · have hij : (Spectrum.conjP l).getD j.val 0 ≤ i.val := by
        by_contra hlt; push Not at hlt
        exact hji ((lt_conjP_iff hl).mp hlt)
      omega
  have hunion : A ∪ B = Finset.range (r + s) := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Finset.card_range]
  intro z hz
  have hmem_B : z ∈ Set.range (betaVec s (Spectrum.conjP l)) ↔ r + s - 1 - z ∈ B := by
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    · intro hB
      rw [Finset.mem_image] at hB
      obtain ⟨j, _, hj⟩ := hB
      have hlt := hβ'_lt j
      exact ⟨j, by omega⟩
  have hmem_A : r + s - 1 - z ∈ A ↔ r + s - 1 - z ∈ Set.range (betaVec r l) := by
    simp [A]
  rw [hmem_B, ← hmem_A]
  have hmem_U : r + s - 1 - z ∈ A ∪ B := by
    rw [hunion, Finset.mem_range]; omega
  constructor
  · intro hB hA
    exact Finset.disjoint_left.mp hdisj hA hB
  · intro hnotA
    rcases Finset.mem_union.mp hmem_U with hA | hB
    · exact absurd hA hnotA
    · exact hB

private lemma beta_eq_ofFn {l : List ℕ} :
    Spectrum.beta l = List.ofFn (betaVec l.length l) := by
  refine List.ext_getElem (by simp [beta_length]) fun i hi _ => ?_
  rw [List.getElem_ofFn]
  have := beta_getD_eq (l := l) (by simpa [beta_length] using hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  exact this

private lemma beta_pairwise {n : ℕ} {l : List ℕ} (hl : IsPartition n l) :
    (Spectrum.beta l).Pairwise (· > ·) := by
  rw [beta_eq_ofFn, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact betaVec_strictAnti hl
    (show (⟨i, by simpa using hi⟩ : Fin l.length) < ⟨j, by simpa using hj⟩ from hij)

private lemma list_sum_map_eq_toFinset {α : Type*} [DecidableEq α] (L : List α) (h : L.Nodup)
    (f : α → ℤ) : (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using h.1),
      ih h.2]

private lemma filter_length_eq_card_toFinset {L : List ℕ} (h : L.Nodup) (p : ℕ → Prop)
    [DecidablePred p] :
    (L.filter fun y => decide (p y)).length = (L.toFinset.filter p).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases ha : p a
    · simp only [decide_eq_true ha, ↓reduceIte, List.length_cons, ih h.2]
      rw [ite_eq_left ha, Finset.card_insert_of_notMem (by simp [h.1])]
    · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, ih h.2]
      rw [ite_eq_right ha]

/-- Helper for `mnCycle_conjP`: removing a rim `k`-hook at bead `x` from `l` and the reflected
rim `k`-hook from `conjP l` yields residual partitions with equal hook-length degree `Spectrum.dim`. -/
private lemma dim_unbeta_move_conjP {n k x : ℕ} {l : List ℕ} (hl : IsPartition n l)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hx_mem : x ∈ Spectrum.beta l) (hkx : k ≤ x)
    (hxk_not : x - k ∉ Spectrum.beta l) :
    Spectrum.dim (Spectrum.unbeta
      (Spectrum.insertDesc (l.length + l.headD 0 - 1 - (x - k) - k)
        ((Spectrum.beta (Spectrum.conjP l)).erase (l.length + l.headD 0 - 1 - (x - k))))) =
    Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x))) := by
  have hl' := conjP_isPartition hl
  let r := l.length
  let s := l.headD 0
  have hs_len : (Spectrum.conjP l).length = s := by simp [Spectrum.conjP, s]
  have hβ_pw : (Spectrum.beta l).Pairwise (· > ·) := beta_pairwise hl
  have hβ'_pw : (Spectrum.beta (Spectrum.conjP l)).Pairwise (· > ·) := beta_pairwise hl'
  have hmem_B : ∀ z, z ∈ Spectrum.beta l ↔ z ∈ Set.range (betaVec r l) := by
    intro z; simp only [beta_eq_ofFn, List.mem_ofFn, r]; rfl
  have hmem_B' : ∀ w, w ∈ Spectrum.beta (Spectrum.conjP l) ↔
      w ∈ Set.range (betaVec s (Spectrum.conjP l)) := by
    intro w
    simp only [beta_eq_ofFn, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩; refine ⟨⟨j.val, hs_len ▸ j.isLt⟩, ?_⟩; dsimp [betaVec]; congr 1; omega
    · rintro ⟨j, rfl⟩; refine ⟨⟨j.val, hs_len.symm ▸ j.isLt⟩, ?_⟩; dsimp [betaVec]; congr 1; omega
  have hdual : ∀ z < r + s, z ∈ Spectrum.beta (Spectrum.conjP l) ↔
      r + s - 1 - z ∉ Spectrum.beta l := by
    intro z hz; rw [hmem_B', hmem_B]
    exact betaVec_conjP_reflected_complement hl le_rfl le_rfl z hz
  have hB_lt : ∀ z ∈ Spectrum.beta l, z < r + s := by
    intro z hz; obtain ⟨i, rfl⟩ := (hmem_B z).mp hz
    have := getD_le_headD hl i.val; dsimp [betaVec, r, s]; omega
  have hB'_lt : ∀ w ∈ Spectrum.beta (Spectrum.conjP l), w < r + s := by
    intro w hw; obtain ⟨j, rfl⟩ := (hmem_B' w).mp hw
    have hlj : (Spectrum.conjP l).getD j.val 0 ≤ r := by
      by_contra hgt; push Not at hgt
      have h1 : j.val < l.getD r 0 := (lt_conjP_iff hl).mp hgt
      rw [List.getD_eq_default _ _ le_rfl] at h1; omega
    dsimp [betaVec, r, s]; omega
  have hxlt := hB_lt x hx_mem
  let y := r + s - 1 - (x - k)
  have hylt : y < r + s := by dsimp [y]; omega
  have hy_sub : y - k = r + s - 1 - x := by dsimp [y]; omega
  have hy_mem : y ∈ Spectrum.beta (Spectrum.conjP l) := by
    rw [hdual y hylt]
    have : r + s - 1 - y = x - k := by dsimp [y]; omega
    rwa [this]
  have hyk_not : y - k ∉ Spectrum.beta (Spectrum.conjP l) := by
    rw [hy_sub, hdual _ (by omega)]
    have : r + s - 1 - (r + s - 1 - x) = x := by omega
    rw [this, not_not]; exact hx_mem
  let b1 := Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x)
  let b1' := Spectrum.insertDesc (y - k) ((Spectrum.beta (Spectrum.conjP l)).erase y)
  obtain ⟨hb1_len, hb1_pw, hb1_mem, hb1_sum⟩ :=
    insertDesc_erase_props hβ_pw hx_mem hkx hxk_not
  obtain ⟨hb1'_len, hb1'_pw, hb1'_mem, hb1'_sum⟩ :=
    insertDesc_erase_props hβ'_pw hy_mem (by omega : k ≤ y) hyk_not
  have hb1_len_r : b1.length = r := hb1_len.trans (beta_length l)
  have hb1'_len_s : b1'.length = s := hb1'_len.trans ((beta_length _).trans hs_len)
  obtain ⟨hu_len, hu_part, hu_beta⟩ := unbeta_isPartition_and_betaVec hb1_pw
  obtain ⟨hu'_len, hu'_part, hu'_beta⟩ := unbeta_isPartition_and_betaVec hb1'_pw
  let u := Spectrum.unbeta b1
  let u' := Spectrum.unbeta b1'
  have hu_len_r : u.length ≤ r := hb1_len_r ▸ hu_len
  have hu'_len_s : u'.length ≤ s := hb1'_len_s ▸ hu'_len
  have hu_sum : b1.sum - ∑ i : Fin b1.length, (b1.length - 1 - i.val) = n - k := by
    have hβ_sum : (Spectrum.beta l).sum = n + ∑ i : Fin r, (r - 1 - i.val) := by
      rw [beta_eq_ofFn, List.sum_ofFn]; exact betaVec_sum hl le_rfl
    have hδ : ∑ i : Fin b1.length, (b1.length - 1 - i.val) = ∑ i : Fin r, (r - 1 - i.val) := by
      rw [hb1_len_r]
    have hb1_s : b1.sum + k = (Spectrum.beta l).sum := hb1_sum
    rw [hδ]; omega
  have hu'_sum : b1'.sum - ∑ i : Fin b1'.length, (b1'.length - 1 - i.val) = n - k := by
    have hβ'_sum : (Spectrum.beta (Spectrum.conjP l)).sum = n + ∑ i : Fin s, (s - 1 - i.val) := by
      rw [beta_eq_ofFn, List.sum_ofFn, betaVec_sum hl' (le_refl (Spectrum.conjP l).length)]
      congr 1
      refine Finset.sum_bij (fun i _ => (⟨i.val, hs_len ▸ i.isLt⟩ : Fin s))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congr_arg (Fin.val (n := s)) h))
        (fun j _ => ⟨⟨j.val, hs_len.symm ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [hs_len])
    have hδ : ∑ i : Fin b1'.length, (b1'.length - 1 - i.val) = ∑ i : Fin s, (s - 1 - i.val) := by
      rw [hb1'_len_s]
    have hb1'_s : b1'.sum + k = (Spectrum.beta (Spectrum.conjP l)).sum := hb1'_sum
    rw [hδ]; omega
  rw [hu_sum] at hu_part
  rw [hu'_sum] at hu'_part
  have hu_range : ∀ z, z ∈ Set.range (betaVec r u) ↔ z ∈ b1 := by
    intro z
    constructor
    · rintro ⟨i, rfl⟩
      have h := hu_beta ⟨i.val, hb1_len_r.symm ▸ i.isLt⟩
      have heq : betaVec r u i = b1.getD i.val 0 := by
        change u.getD i.val 0 + (b1.length - 1 - i.val) = b1.getD i.val 0 at h
        change u.getD i.val 0 + (r - 1 - i.val) = b1.getD i.val 0
        omega
      rw [heq, List.getD_eq_getElem _ _ (hb1_len_r.symm ▸ i.isLt)]
      exact List.getElem_mem _
    · intro hz
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hz
      refine ⟨⟨idx, hb1_len_r ▸ hidx⟩, ?_⟩
      have h := hu_beta ⟨idx, hidx⟩
      have heq : betaVec r u ⟨idx, hb1_len_r ▸ hidx⟩ = b1.getD idx 0 := by
        change u.getD idx 0 + (b1.length - 1 - idx) = b1.getD idx 0 at h
        change u.getD idx 0 + (r - 1 - idx) = b1.getD idx 0
        omega
      rw [heq, List.getD_eq_getElem _ _ hidx, hget]
  have hu'_range : ∀ w, w ∈ Set.range (betaVec s u') ↔ w ∈ b1' := by
    intro w
    constructor
    · rintro ⟨j, rfl⟩
      have h := hu'_beta ⟨j.val, hb1'_len_s.symm ▸ j.isLt⟩
      have heq : betaVec s u' j = b1'.getD j.val 0 := by
        change u'.getD j.val 0 + (b1'.length - 1 - j.val) = b1'.getD j.val 0 at h
        change u'.getD j.val 0 + (s - 1 - j.val) = b1'.getD j.val 0
        omega
      rw [heq, List.getD_eq_getElem _ _ (hb1'_len_s.symm ▸ j.isLt)]
      exact List.getElem_mem _
    · intro hw
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hw
      refine ⟨⟨idx, hb1'_len_s ▸ hidx⟩, ?_⟩
      have h := hu'_beta ⟨idx, hidx⟩
      have heq : betaVec s u' ⟨idx, hb1'_len_s ▸ hidx⟩ = b1'.getD idx 0 := by
        change u'.getD idx 0 + (b1'.length - 1 - idx) = b1'.getD idx 0 at h
        change u'.getD idx 0 + (s - 1 - idx) = b1'.getD idx 0
        omega
      rw [heq, List.getD_eq_getElem _ _ hidx, hget]
  have hu_head_le : u.headD 0 ≤ s := by
    cases hu_cases : u with
    | nil => simp
    | cons a t =>
      have hr_pos : 0 < r := by
        have : 0 < u.length := by rw [hu_cases]; simp
        omega
      have hmem : betaVec r u ⟨0, hr_pos⟩ ∈ b1 := (hu_range _).mp ⟨⟨0, hr_pos⟩, rfl⟩
      have hlt : betaVec r u ⟨0, hr_pos⟩ < r + s := by
        rcases (hb1_mem _).mp hmem with h1 | ⟨h2, _⟩
        · omega
        · exact hB_lt _ h2
      dsimp [betaVec] at hlt
      rw [hu_cases] at hlt
      simp only [List.getD_cons_zero, List.headD_cons] at hlt ⊢
      omega
  have hrange_eq : Set.range (betaVec s u') = Set.range (betaVec s (Spectrum.conjP u)) := by
    ext w
    have hw_bound : w ∈ Set.range (betaVec s u') → w < r + s := by
      intro hw
      rcases (hb1'_mem w).mp ((hu'_range w).mp hw) with rfl | ⟨hw', _⟩
      · omega
      · exact hB'_lt w hw'
    have hw_bound2 : w ∈ Set.range (betaVec s (Spectrum.conjP u)) → w < r + s := by
      rintro ⟨j, rfl⟩
      have hlj : (Spectrum.conjP u).getD j.val 0 ≤ r := by
        by_contra hgt; push Not at hgt
        have h1 : j.val < u.getD r 0 := (lt_conjP_iff hu_part).mp hgt
        rw [List.getD_eq_default _ _ hu_len_r] at h1; omega
      dsimp [betaVec]; omega
    by_cases hwlt : w < r + s
    · rw [betaVec_conjP_reflected_complement hu_part hu_len_r hu_head_le w hwlt,
        hu'_range, hb1'_mem, hu_range, hb1_mem]
      have h1 : w ∈ Spectrum.beta (Spectrum.conjP l) ↔ r + s - 1 - w ∉ Spectrum.beta l :=
        hdual w hwlt
      have heq_yk : w = y - k ↔ r + s - 1 - w = x := by omega
      have heq_y : w = y ↔ r + s - 1 - w = x - k := by omega
      have hne_xk : r + s - 1 - w = x → r + s - 1 - w ≠ x - k := by omega
      simp only [ne_eq, h1, heq_yk, heq_y]
      constructor
      · rintro (hP | ⟨hnotR, hnotQ⟩) (hQ | ⟨hR, hnotP⟩)
        · exact hne_xk hP hQ
        · exact hnotP hP
        · exact hnotQ hQ
        · exact hnotR hR
      · intro hneg
        by_cases hP : r + s - 1 - w = x
        · exact Or.inl hP
        · right
          refine ⟨fun hR => hneg (Or.inr ⟨hR, hP⟩), fun hQ => hneg (Or.inl hQ)⟩
    · exact ⟨fun h => absurd (hw_bound h) hwlt, fun h => absurd (hw_bound2 h) hwlt⟩
  have hu'_eq : u' = Spectrum.conjP u := by
    have hvec : betaVec s u' = betaVec s (Spectrum.conjP u) :=
      strictAnti_eq_of_range_eq (betaVec_strictAnti hu'_part)
        (betaVec_strictAnti (conjP_isPartition hu_part)) hrange_eq
    have hcu_len : (Spectrum.conjP u).length ≤ s := by simpa [Spectrum.conjP] using hu_head_le
    exact betaVec_injective hu'_part (conjP_isPartition hu_part) hu'_len_s hcu_len hvec
  change Spectrum.dim u' = Spectrum.dim u
  rw [hu'_eq, dim_conjP hu_part]

/-- **Transposition symmetry of the `k`-cycle Murnaghan–Nakayama rule:**
for every valid partition `l` of `n` and every `1 ≤ k ≤ n`,
`mnCycle (conjP l) k = (if Even k then -1 else 1) * mnCycle l k`. -/
theorem mnCycle_conjP {n k : ℕ} {l : List ℕ} (hl : IsPartition n l) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Spectrum.mnCycle (Spectrum.conjP l) k =
      (if Even k then (-1 : ℤ) else 1) * Spectrum.mnCycle l k := by
  have hl' := conjP_isPartition hl
  let r := l.length
  let s := l.headD 0
  have hs_len : (Spectrum.conjP l).length = s := by simp [Spectrum.conjP, s]
  have hβ_pw : (Spectrum.beta l).Pairwise (· > ·) := beta_pairwise hl
  have hβ'_pw : (Spectrum.beta (Spectrum.conjP l)).Pairwise (· > ·) := beta_pairwise hl'
  have hβ_nd : (Spectrum.beta l).Nodup := hβ_pw.imp ne_of_gt
  have hβ'_nd : (Spectrum.beta (Spectrum.conjP l)).Nodup := hβ'_pw.imp ne_of_gt
  let B : Finset ℕ := (Spectrum.beta l).toFinset
  let B' : Finset ℕ := (Spectrum.beta (Spectrum.conjP l)).toFinset
  have hmem_B : ∀ x, x ∈ B ↔ x ∈ Set.range (betaVec r l) := by
    intro x
    simp only [B, List.mem_toFinset, beta_eq_ofFn, List.mem_ofFn, r]
    rfl
  have hmem_B' : ∀ y, y ∈ B' ↔ y ∈ Set.range (betaVec s (Spectrum.conjP l)) := by
    intro y
    simp only [B', List.mem_toFinset, beta_eq_ofFn, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j.val, hs_len ▸ j.isLt⟩, ?_⟩
      dsimp [betaVec]; congr 1; omega
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j.val, hs_len.symm ▸ j.isLt⟩, ?_⟩
      dsimp [betaVec]; congr 1; omega
  have hdual : ∀ z < r + s, z ∈ B' ↔ r + s - 1 - z ∉ B := by
    intro z hz
    rw [hmem_B', hmem_B]
    exact betaVec_conjP_reflected_complement hl le_rfl le_rfl z hz
  have hB_lt : ∀ x ∈ B, x < r + s := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hmem_B x).mp hx
    have := getD_le_headD hl i.val
    dsimp [betaVec, r, s]; omega
  have hB'_lt : ∀ y ∈ B', y < r + s := by
    intro y hy
    obtain ⟨j, rfl⟩ := (hmem_B' y).mp hy
    have hlj : (Spectrum.conjP l).getD j.val 0 ≤ r := by
      by_contra hgt; push Not at hgt
      have h1 : j.val < l.getD r 0 := (lt_conjP_iff hl).mp hgt
      rw [List.getD_eq_default _ _ le_rfl] at h1
      omega
    dsimp [betaVec, r, s]; omega
  let M : Finset ℕ := B.filter fun x => k ≤ x ∧ x - k ∉ B
  let M' : Finset ℕ := B'.filter fun y => k ≤ y ∧ y - k ∉ B'
  have hmn_l : Spectrum.mnCycle l k =
      ∑ x ∈ M,
        (if (B.filter fun z => x - k < z ∧ z < x).card % 2 = 0 then (1 : ℤ) else -1) *
          (Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x))) : ℤ) := by
    unfold Spectrum.mnCycle
    rw [list_sum_map_eq_toFinset _ hβ_nd]
    change ∑ x ∈ B, _ = _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp [M, B]) fun x _ => ?_
    have hlen := filter_length_eq_card_toFinset hβ_nd (fun z => x - k < z ∧ z < x)
    rw [hlen]
  have hmn_l' : Spectrum.mnCycle (Spectrum.conjP l) k =
      ∑ y ∈ M',
        (if (B'.filter fun w => y - k < w ∧ w < y).card % 2 = 0 then (1 : ℤ) else -1) *
          (Spectrum.dim (Spectrum.unbeta
            (Spectrum.insertDesc (y - k) ((Spectrum.beta (Spectrum.conjP l)).erase y))) : ℤ) := by
    unfold Spectrum.mnCycle
    rw [list_sum_map_eq_toFinset _ hβ'_nd]
    change ∑ y ∈ B', _ = _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext y; simp [M', B']) fun y _ => ?_
    have hlen := filter_length_eq_card_toFinset hβ'_nd (fun w => y - k < w ∧ w < y)
    rw [hlen]
  rw [hmn_l', hmn_l, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun x _ => r + s - 1 - (x - k)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxB, hkx, hxkB⟩ := Finset.mem_filter.mp hx
    have hxlt := hB_lt x hxB
    have hy_lt : r + s - 1 - (x - k) < r + s := by omega
    have hyB' : r + s - 1 - (x - k) ∈ B' := by
      rw [hdual _ hy_lt]
      have heq : r + s - 1 - (r + s - 1 - (x - k)) = x - k := by omega
      rwa [heq]
    have hky : k ≤ r + s - 1 - (x - k) := by omega
    have hykB' : r + s - 1 - (x - k) - k ∉ B' := by
      have heq : r + s - 1 - (x - k) - k = r + s - 1 - x := by omega
      rw [heq, hdual _ (by omega)]
      have heq2 : r + s - 1 - (r + s - 1 - x) = x := by omega
      rw [heq2, not_not]
      exact hxB
    exact Finset.mem_filter.mpr ⟨hyB', hky, hykB'⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx₁B, hkx₁, _⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂B, hkx₂, _⟩ := Finset.mem_filter.mp hx₂
    have := hB_lt x₁ hx₁B
    have := hB_lt x₂ hx₂B
    omega
  · intro y hy
    obtain ⟨hyB', hky, hykB'⟩ := Finset.mem_filter.mp hy
    have hylt := hB'_lt y hyB'
    let x := r + s - 1 - (y - k)
    have hx_lt : x < r + s := by dsimp [x]; omega
    have hxB : x ∈ B := by
      have h1 := (hdual (y - k) (by omega)).not.mp hykB'
      rw [not_not] at h1
      exact h1
    have hkx : k ≤ x := by dsimp [x]; omega
    have hxkB : x - k ∉ B := by
      have heq : x - k = r + s - 1 - y := by dsimp [x]; omega
      rw [heq]
      exact (hdual y hylt).mp hyB'
    refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hkx, hxkB⟩, ?_⟩
    dsimp [x]; omega
  · intro x hx
    obtain ⟨hxB, hkx, hxkB⟩ := Finset.mem_filter.mp hx
    have hxlt := hB_lt x hxB
    let y := r + s - 1 - (x - k)
    have hylt : y < r + s := by dsimp [y]; omega
    have hy_sub : y - k = r + s - 1 - x := by dsimp [y]; omega
    have hyB' : y ∈ B' := by
      rw [hdual y hylt]
      have : r + s - 1 - y = x - k := by dsimp [y]; omega
      rwa [this]
    have hykB' : y - k ∉ B' := by
      rw [hy_sub, hdual _ (by omega)]
      have : r + s - 1 - (r + s - 1 - x) = x := by omega
      rw [this, not_not]; exact hxB
    -- 1. Crossed-bead counts sum to `k - 1`
    have hcross : (B.filter fun z => x - k < z ∧ z < x).card +
        (B'.filter fun w => y - k < w ∧ w < y).card = k - 1 := by
      let I := Finset.Ioo (x - k) x
      have hI_card : I.card = k - 1 := by
        rw [Nat.card_Ioo]; omega
      have hB_filt : (B.filter fun z => x - k < z ∧ z < x) = I.filter (· ∈ B) := by
        ext z; simp [I, Finset.mem_Ioo, and_comm]
      have hB'_filt : (B'.filter fun w => y - k < w ∧ w < y).card = (I.filter (· ∉ B)).card := by
        refine Finset.card_bij (fun w _ => r + s - 1 - w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwB', hlo, hhi⟩ := Finset.mem_filter.mp hw
          have hwlt := hB'_lt w hwB'
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
          exact (hdual w hwlt).mp hwB'
        · intro w₁ hw₁ w₂ hw₂ heq
          have := hB'_lt w₁ (Finset.mem_filter.mp hw₁).1
          have := hB'_lt w₂ (Finset.mem_filter.mp hw₂).1
          omega
        · intro z hz
          obtain ⟨hzI, hzB⟩ := Finset.mem_filter.mp hz
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hzI
          have hwlt : r + s - 1 - z < r + s := by omega
          refine ⟨r + s - 1 - z, Finset.mem_filter.mpr ⟨?_, by omega, by omega⟩, by omega⟩
          rw [hdual _ hwlt]
          have : r + s - 1 - (r + s - 1 - z) = z := by omega
          rwa [this]
      rw [hB_filt, hB'_filt, Finset.card_filter_add_card_filter_not, hI_card]
    have hsign : (if Even k then (-1 : ℤ) else 1) *
        (if (B.filter fun z => x - k < z ∧ z < x).card % 2 = 0 then (1 : ℤ) else -1) =
        if (B'.filter fun w => y - k < w ∧ w < y).card % 2 = 0 then (1 : ℤ) else -1 := by
      by_cases he : Even k
      · obtain ⟨t, ht⟩ := he
        rw [ite_eq_left ⟨t, ht⟩]
        by_cases hc : (B.filter fun z => x - k < z ∧ z < x).card % 2 = 0
        · have hc' : (B'.filter fun w => y - k < w ∧ w < y).card % 2 ≠ 0 := by omega
          simp [hc, hc']
        · have hc' : (B'.filter fun w => y - k < w ∧ w < y).card % 2 = 0 := by omega
          simp [hc, hc']
      · rw [ite_eq_right he]
        have hodd : k % 2 = 1 := by
          rcases Nat.even_or_odd k with hev | ⟨t, ht⟩
          · exact absurd hev he
          · omega
        by_cases hc : (B.filter fun z => x - k < z ∧ z < x).card % 2 = 0
        · have hc' : (B'.filter fun w => y - k < w ∧ w < y).card % 2 = 0 := by omega
          simp [hc, hc']
        · have hc' : (B'.filter fun w => y - k < w ∧ w < y).card % 2 ≠ 0 := by omega
          simp [hc, hc']
    -- 2. Residual diagrams are transposes (`u' = conjP u`), so `dim u' = dim u`
    have hx_mem : x ∈ Spectrum.beta l := List.mem_toFinset.mp hxB
    have hxk_not : x - k ∉ Spectrum.beta l := fun h => hxkB (List.mem_toFinset.mpr h)
    have hdim_eq :
        Spectrum.dim (Spectrum.unbeta
          (Spectrum.insertDesc (y - k) ((Spectrum.beta (Spectrum.conjP l)).erase y))) =
        Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x))) :=
      dim_unbeta_move_conjP hl hk1 hkn hx_mem hkx hxk_not
    rw [← mul_assoc, hsign, hdim_eq]

/-- Transposition symmetry of normalized Murnaghan–Nakayama characters at `k`-cycles
(valid partition `l` of `n`, `1 ≤ k ≤ n`): `mnChi (conjP l) n k = chiSgn n k * mnChi l n k`. -/
theorem mnChi_conjP {n k : ℕ} {l : List ℕ} (hl : IsPartition n l) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Spectrum.mnChi (Spectrum.conjP l) n k = chiSgn n k * Spectrum.mnChi l n k := by
  unfold Spectrum.mnChi chiSgn
  rw [mnCycle_conjP hl hk1 hkn, dim_conjP hl]
  by_cases he : Even k <;> simp [he, neg_div]

/-! ## Section 7: Conjugate partition identities and uniform Table 1 theorem -/

/-- `(n)' = (1^n)` for `n ≥ 1`. -/
theorem conjP_triv {n : ℕ} (_hn : 1 ≤ n) :
    Spectrum.conjP [n] = List.replicate n 1 := by
  refine List.ext_getElem (by simp [Spectrum.conjP]) fun i hi₁ hi₂ => ?_
  have hi : i < n := by simpa [Spectrum.conjP] using hi₁
  simp [Spectrum.conjP, hi]

/-- `(n - 2, 2)' = (2, 2, 1^(n - 4))` for `n ≥ 4`. -/
theorem conjP_T {n : ℕ} (h4 : 4 ≤ n) :
    Spectrum.conjP [n - 2, 2] = 2 :: 2 :: List.replicate (n - 4) 1 := by
  have hlen : (Spectrum.conjP [n - 2, 2]).length = (2 :: 2 :: List.replicate (n - 4) 1).length := by
    simp [Spectrum.conjP]; omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi : i < n - 2 := by simpa [Spectrum.conjP] using hi₁
  simp only [Spectrum.conjP, List.getElem_map, List.getElem_range]
  cases i with
  | zero => simp [show 0 < n - 2 by omega]
  | succ i' =>
    cases i' with
    | zero => simp [show 1 < n - 2 by omega]
    | succ j =>
      have hj : j < n - 4 := by omega
      simp only [List.getElem_cons_succ, List.getElem_replicate, List.filter_cons, List.filter_nil]
      have h1 : j + 2 < n - 2 := by omega
      have h2 : ¬ j + 2 < 2 := by omega
      simp [h1, h2]

/-- `(n - 2, 1, 1)' = (3, 1^(n - 3))` for `n ≥ 3`. -/
theorem conjP_H {n : ℕ} (h3 : 3 ≤ n) :
    Spectrum.conjP [n - 2, 1, 1] = 3 :: List.replicate (n - 3) 1 := by
  have hlen : (Spectrum.conjP [n - 2, 1, 1]).length = (3 :: List.replicate (n - 3) 1).length := by
    simp [Spectrum.conjP]; omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi : i < n - 2 := by simpa [Spectrum.conjP] using hi₁
  simp only [Spectrum.conjP, List.getElem_map, List.getElem_range]
  cases i with
  | zero => simp [show 0 < n - 2 by omega]
  | succ j =>
    have hj : j < n - 3 := by omega
    simp only [List.getElem_cons_succ, List.getElem_replicate, List.filter_cons, List.filter_nil]
    have h1 : j + 1 < n - 2 := by omega
    have h2 : ¬ j + 1 < 1 := by omega
    simp [h1, h2]

/-- **Uniform Table 1 Murnaghan–Nakayama Theorem (all `n ≥ 5`, `2 ≤ k ≤ n`):**
all seven closed-form normalized characters (`chiB`, `chiA`, `chiT`, `chiH`, `chiSgn`, `chiTc`,
`chiHc`) equal the normalized Murnaghan–Nakayama values `Spectrum.mnChi` of their respective
partitions for every `n ≥ 5` and every `2 ≤ k ≤ n`. -/
theorem table1_all (n : ℕ) (h5 : 5 ≤ n) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    chiB n k = Spectrum.mnChi [n - 1, 1] n k ∧
      chiA n k = Spectrum.mnChi [n - 3, 2, 1] n k ∧
      chiT n k = Spectrum.mnChi [n - 2, 2] n k ∧
      chiH n k = Spectrum.mnChi [n - 2, 1, 1] n k ∧
      chiSgn n k = Spectrum.mnChi (List.replicate n 1) n k ∧
      chiTc n k = Spectrum.mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k ∧
      chiHc n k = Spectrum.mnChi (3 :: List.replicate (n - 3) 1) n k := by
  have hB := mnChi_B (by omega) hk2 hkn
  have hA := mnChi_A h5 hk2 hkn
  have hT := mnChi_T (by omega) hk2 hkn
  have hH := mnChi_H (by omega) hk2 hkn
  have hSgn : chiSgn n k = Spectrum.mnChi (List.replicate n 1) n k := by
    rw [← conjP_triv (by omega : 1 ≤ n), mnChi_conjP (isPartition_triv (by omega)) (by omega) hkn,
      mnChi_triv hk2 hkn, mul_one]
  have hTc : chiTc n k = Spectrum.mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k := by
    rw [← conjP_T (by omega : 4 ≤ n), mnChi_conjP (isPartition_T (by omega)) (by omega) hkn,
      ← hT, chiTc]
  have hHc : chiHc n k = Spectrum.mnChi (3 :: List.replicate (n - 3) 1) n k := by
    rw [← conjP_H (by omega : 3 ≤ n), mnChi_conjP (isPartition_H (by omega)) (by omega) hkn,
      ← hH, chiHc]
  exact ⟨hB, hA, hT, hH, hSgn, hTc, hHc⟩

end CayleyGraphsSecondEigenvalue.Table1Uniform
