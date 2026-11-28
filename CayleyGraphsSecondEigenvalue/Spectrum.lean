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

This module moves two finite computations of the paper into the Lean kernel. Each finite
numerical check is proved by `decide +kernel` over tree-structured recursion on `partsAux`
(keeping kernel stack depth bounded by `O(n)` for independent kernels such as `nanoda`), so
the kernel itself evaluates the combinatorics; no `native_decide` and no compiled code is
trusted.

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

/-! ## Shallow-stack structural and tree-evaluation helpers -/

private theorem partsAux_valid_gen : ∀ fuel n m p, p ∈ partsAux fuel n m →
    p.sum = n ∧ (∀ x ∈ p, 0 < x) ∧ p.Pairwise (· ≥ ·) ∧ (∀ x ∈ p, x ≤ m) := by
  intro fuel
  induction fuel with
  | zero => intro n m p hp; simp [partsAux] at hp
  | succ fuel ih =>
    intro n m p hp
    simp only [partsAux] at hp
    split_ifs at hp with hn
    · subst hn
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, by simp, List.Pairwise.nil, by simp⟩
    · rw [List.mem_flatMap] at hp
      rcases hp with ⟨i, hi, hl⟩
      rw [List.mem_range] at hi
      rw [List.mem_map] at hl
      rcases hl with ⟨l, hl, rfl⟩
      obtain ⟨hsum, hpos, hpw, hle⟩ := ih (n - (i + 1)) (i + 1) l hl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.sum_cons, hsum]; omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hpos x hx
      · exact List.Pairwise.cons (fun y hy => hle y hy) hpw
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := hle x hx; omega

private theorem list_lex_cons_lt {a b : ℕ} {l₁ l₂ : List ℕ} (h : a < b) :
    a :: l₁ < b :: l₂ :=
  List.Lex.rel h

private theorem list_lex_cons_mono {a : ℕ} {l₁ l₂ : List ℕ} (h : l₁ < l₂) :
    a :: l₁ < a :: l₂ :=
  List.Lex.cons h

private theorem partsAux_pairwise_lt : ∀ fuel n m, (partsAux fuel n m).Pairwise (· < ·) := by
  intro fuel
  induction fuel with
  | zero => intro n m; simp [partsAux]
  | succ fuel ih =>
    intro n m
    simp only [partsAux]
    split_ifs with hn
    · exact List.pairwise_singleton _ _
    · rw [List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        exact (ih (n - (i + 1)) (i + 1)).map _ (fun _ _ h => list_lex_cons_mono h)
      · exact List.pairwise_lt_range.imp fun {i j} hij p₁ hp₁ p₂ hp₂ => by
          rw [List.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨l₁, _, rfl⟩
          rcases hp₂ with ⟨l₂, _, rfl⟩
          exact list_lex_cons_lt (Nat.succ_lt_succ hij)

private theorem mem_partsAux_of_valid : ∀ fuel n m p,
    p.sum = n → (∀ x ∈ p, 0 < x) → p.Pairwise (· ≥ ·) → (∀ x ∈ p, x ≤ m) →
    n < fuel → p ∈ partsAux fuel n m := by
  intro fuel
  induction fuel with
  | zero => intro n _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro n m p hsum hpos hpw hle hlt
    cases p with
    | nil =>
      simp only [List.sum_nil] at hsum
      subst hsum
      simp [partsAux]
    | cons a l =>
      have ha_pos : 0 < a := hpos a (by simp)
      have ha_le_m : a ≤ m := hle a (by simp)
      have ha_le_n : a ≤ n := by simp only [List.sum_cons] at hsum; omega
      have hn_ne : n ≠ 0 := by omega
      simp only [partsAux, hn_ne, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a - 1, by omega, l, ?_, by simp [Nat.sub_add_cancel ha_pos]⟩
      have hpw' := List.pairwise_cons.mp hpw
      have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha_pos
      rw [hsub]
      apply ih (n - a) a l
      · simp only [List.sum_cons] at hsum; omega
      · intro x hx; exact hpos x (by simp [hx])
      · exact hpw'.2
      · intro x hx; exact hpw'.1 x hx
      · omega

private def allPartsAux (revPref : List ℕ) (P : List ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, n, m =>
    if n = 0 then P (revPref.reverseAux [])
    else (List.range (min n m)).all fun i =>
      allPartsAux ((i + 1) :: revPref) P fuel (n - (i + 1)) (i + 1)

private theorem allPartsAux_sound (P : List ℕ → Bool) :
    ∀ fuel n m revPref, allPartsAux revPref P fuel n m = true →
      ∀ p ∈ partsAux fuel n m, P (revPref.reverseAux p) = true := by
  intro fuel
  induction fuel with
  | zero => intro n m revPref _ p hp; simp [partsAux] at hp
  | succ fuel ih =>
    intro n m revPref hall p hp
    simp only [allPartsAux] at hall
    simp only [partsAux] at hp
    split_ifs at hall hp with hn
    · simp only [List.mem_singleton] at hp
      subst hp
      exact hall
    · rw [List.all_eq_true] at hall
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨i, hi, hl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨l, hl, rfl⟩
      exact ih (n - (i + 1)) (i + 1) ((i + 1) :: revPref) (hall i hi) l hl

private def sumPartsAux (revPref : List ℕ) (g : List ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, m =>
    if n = 0 then g (revPref.reverseAux [])
    else ((List.range (min n m)).map fun i =>
      sumPartsAux ((i + 1) :: revPref) g fuel (n - (i + 1)) (i + 1)).sum

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sumPartsAux_eq (g : List ℕ → ℕ) :
    ∀ fuel n m revPref,
      sumPartsAux revPref g fuel n m =
        ((partsAux fuel n m).map fun p => g (revPref.reverseAux p)).sum := by
  intro fuel
  induction fuel with
  | zero => intro n m revPref; simp [sumPartsAux, partsAux]
  | succ fuel ih =>
    intro n m revPref
    simp only [sumPartsAux, partsAux]
    split_ifs with hn
    · simp
    · rw [List.map_flatMap, list_sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [List.map_map]
      exact ih (n - (i + 1)) (i + 1) ((i + 1) :: revPref)

private def w19_23 : ℤ := 56693019164221440000
private def w22_23 : ℤ := 1175091669949317120000
private def w23_23 : ℤ := 1124000727777607680000
private def top23_int : ℤ := 2355785416891146240000
private def second23_int : ℤ := 5602076992512000000
private def third23_int : ℤ := 384142422343680000

private theorem w_vals_23 :
    cycleClassCard 23 19 = (w19_23 : ℚ) ∧
      cycleClassCard 23 22 = (w22_23 : ℚ) ∧
      cycleClassCard 23 23 = (w23_23 : ℚ) ∧
      875 * (Nat.factorial 18 : ℚ) = (second23_int : ℚ) := by
  decide +kernel

private def eig23Num (p : List ℕ) : ℤ :=
  w19_23 * mnCycle p 19 + w22_23 * mnCycle p 22 + w23_23 * mnCycle p 23

private theorem cayleyEig_mnChi_23 (p : List ℕ) :
    cayleyEig (mnChi p) 23 {19, 22, 23} = (eig23Num p : ℚ) / (dim p : ℚ) := by
  have h1922 : (19 : ℕ) ∉ ({22, 23} : Finset ℕ) := by decide
  have h2223 : (22 : ℕ) ∉ ({23} : Finset ℕ) := by decide
  rw [cayleyEig, Finset.sum_insert h1922, Finset.sum_insert h2223, Finset.sum_singleton]
  simp only [mnChi, eig23Num, w_vals_23.1, w_vals_23.2.1, w_vals_23.2.2.1]
  push_cast
  ring

private def checkP23 (p : List ℕ) : Bool :=
  let d : ℕ := dim p
  let di : ℤ := (d : ℤ)
  let num : ℤ := eig23Num p
  let isTop : Bool := decide (p = [23])
  let isTied : Bool := decide (p ∈ tied23)
  let isThird : Bool := decide (p = [20, 2, 1])
  decide (hookProd p * d = Nat.factorial 23) &&
  decide (0 < d) &&
  (isTop || (decide (num < top23_int * di) && decide (num ≤ second23_int * di))) &&
  (decide (num = second23_int * di) == isTied) &&
  (isTop || isTied || (decide (num ≤ third23_int * di) && (decide (num = third23_int * di) == isThird)))

private theorem checkP23_all_true : allPartsAux [] checkP23 24 23 23 = true := by
  decide +kernel

private theorem checkP23_of_mem {p : List ℕ} (hp : p ∈ parts 23) : checkP23 p = true :=
  allPartsAux_sound checkP23 24 23 23 [] checkP23_all_true p hp

private theorem dim_pos_of_mem {p : List ℕ} (hp : p ∈ parts 23) : 0 < dim p := by
  have h := checkP23_of_mem hp
  simp only [checkP23, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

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
  intro p hp
  obtain ⟨h1, h2, h3, _⟩ := partsAux_valid_gen 24 23 23 p hp
  exact ⟨h1, h2, h3⟩

/-- `parts 23` is strictly increasing in lexicographic order. -/
theorem parts_chain : (parts 23).IsChain (· < ·) :=
  List.isChain_iff_pairwise.mpr (partsAux_pairwise_lt 24 23 23)

/-- `parts 23` has no repeated entry. -/
theorem parts_nodup : (parts 23).Nodup :=
  (partsAux_pairwise_lt 24 23 23).imp ne_of_lt

private theorem parts_length_tree : sumPartsAux [] (fun _ => 1) 24 23 23 = 1255 := by
  decide +kernel

/-- `parts 23` has `1255` entries. -/
theorem parts_length : (parts 23).length = 1255 := by
  have h := sumPartsAux_eq (fun _ => 1) 24 23 23 []
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  exact h.symm.trans parts_length_tree

/-- The hook product divides `23!` exactly for every partition of `23`. -/
theorem hook_exact : ∀ p ∈ parts 23, hookProd p * dim p = Nat.factorial 23 := by
  intro p hp
  have h := checkP23_of_mem hp
  simp only [checkP23, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem dim_sq_sum_tree :
    sumPartsAux [] (fun p => dim p ^ 2) 24 23 23 = Nat.factorial 23 := by
  decide +kernel

/-- The squared degrees sum to `23!`. -/
theorem dim_sq_sum : ((parts 23).map fun p => dim p ^ 2).sum = Nat.factorial 23 := by
  have h := sumPartsAux_eq (fun p => dim p ^ 2) 24 23 23 []
  simp only [List.reverseAux_nil] at h
  exact h.symm.trans dim_sq_sum_tree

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
  intro p hp hne
  have hc := checkP23_of_mem hp
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  simp only [checkP23, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hlt : eig23Num p < top23_int * (dim p : ℤ) := by
    rcases hc.1.1.2 with htop | h
    · exact absurd htop hne
    · exact h.1
  rw [cayleyEig_mnChi_23, div_lt_iff₀ hd_pos]
  have hq : (eig23Num p : ℚ) < ((top23_int * (dim p : ℤ) : ℤ) : ℚ) := by exact_mod_cast hlt
  simpa [top23_int] using hq

/-- Every partition other than `(23)` gives at most `875 · 18!`. -/
theorem eig_le_second : ∀ p ∈ parts 23, p ≠ [23] →
    cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 875 * (Nat.factorial 18 : ℚ) := by
  intro p hp hne
  have hc := checkP23_of_mem hp
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  simp only [checkP23, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hle : eig23Num p ≤ second23_int * (dim p : ℤ) := by
    rcases hc.1.1.2 with htop | h
    · exact absurd htop hne
    · exact h.2
  rw [cayleyEig_mnChi_23, w_vals_23.2.2.2, div_le_iff₀ hd_pos]
  exact_mod_cast hle

/-- The value `875 · 18!` is attained exactly at the four tied partitions. -/
theorem eig_eq_second : ∀ p ∈ parts 23,
    (cayleyEig (mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ↔ p ∈ tied23) := by
  intro p hp
  have hc := checkP23_of_mem hp
  have hd_ne : (dim p : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (dim_pos_of_mem hp))
  simp only [checkP23, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hc
  rw [cayleyEig_mnChi_23, w_vals_23.2.2.2, div_eq_iff hd_ne]
  have hiff : ((eig23Num p : ℚ) = (second23_int : ℚ) * (dim p : ℚ)) ↔
      (eig23Num p = second23_int * (dim p : ℤ)) := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  exact hiff.trans hc.1.2

/-- The tied partitions are partitions of `23`, of degrees `1, 231, 231, 230`, with total
multiplicity `1 + 231² + 231² + 230² = 159623`. -/
theorem tied23_facts : (∀ p ∈ tied23, p ∈ parts 23) ∧ tied23.map dim = [1, 231, 231, 230] ∧
    (tied23.map fun p => dim p ^ 2).sum = 159623 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro p hp
  have hval : p.sum = 23 ∧ (∀ x ∈ p, 0 < x) ∧ p.Pairwise (· ≥ ·) ∧ (∀ x ∈ p, x ≤ 23) := by
    revert p hp
    decide +kernel
  exact mem_partsAux_of_valid 24 23 23 p hval.1 hval.2.1 hval.2.2.1 hval.2.2.2 (by omega)

/-- Below the tie, every value is at most `384142422343680000`, attained only at
`(20, 2, 1)`; the ratio of `875 · 18!` to it is `175 / 12`. -/
theorem eig_third : (∀ p ∈ parts 23, p ≠ [23] → p ∉ tied23 →
      cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 384142422343680000 ∧
        (cayleyEig (mnChi p) 23 {19, 22, 23} = 384142422343680000 ↔ p = [20, 2, 1])) ∧
    875 * (Nat.factorial 18 : ℚ) / 384142422343680000 = 175 / 12 := by
  refine ⟨?_, by decide +kernel⟩
  intro p hp hne hnt
  have hc := checkP23_of_mem hp
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  have hd_ne : (dim p : ℚ) ≠ 0 := ne_of_gt hd_pos
  simp only [checkP23, Bool.and_eq_true, Bool.or_eq_true] at hc
  have hrest : decide (eig23Num p ≤ third23_int * (dim p : ℤ)) = true ∧
      (decide (eig23Num p = third23_int * (dim p : ℤ)) == decide (p = [20, 2, 1])) = true := by
    rcases hc.2 with h1 | h2
    · rcases h1 with htop | htied
      · exact absurd (of_decide_eq_true htop) hne
      · exact absurd (of_decide_eq_true htied) hnt
    · exact h2
  constructor
  · rw [cayleyEig_mnChi_23, div_le_iff₀ hd_pos]
    have hle : eig23Num p ≤ third23_int * (dim p : ℤ) := of_decide_eq_true hrest.1
    have hq : (eig23Num p : ℚ) ≤ ((third23_int * (dim p : ℤ) : ℤ) : ℚ) := by exact_mod_cast hle
    simpa [third23_int] using hq
  · rw [cayleyEig_mnChi_23, div_eq_iff hd_ne]
    have hiff1 : ((eig23Num p : ℚ) = 384142422343680000 * (dim p : ℚ)) ↔
        (eig23Num p = third23_int * (dim p : ℤ)) := by
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    have hiff2 : (eig23Num p = third23_int * (dim p : ℤ)) ↔ p = [20, 2, 1] := by
      simpa [beq_iff_eq, decide_eq_decide] using hrest.2
    exact hiff1.trans hiff2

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
