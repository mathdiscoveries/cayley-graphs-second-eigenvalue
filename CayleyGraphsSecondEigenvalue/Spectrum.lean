/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.
-/
module

public import CayleyGraphsSecondEigenvalue.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# The Murnaghan–Nakayama certificate, checked by the kernel

Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI systems built and directed by Tyler B. Hughes.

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

This is the finite computation module. It proves no representation theory itself; the modules
named in the last section below connect its computations to the characters of `S_n` and to the
adjacency spectrum of the graph.

## What is defined here

* `parts n` lists the partitions of `n` as weakly decreasing lists of positive parts.
  `parts_valid`, `parts_nodup` and `parts_length` check the list at `n = 23`.
* `hookProd p` is the product of the hook lengths of `p`, and `dim p = |p|! / hookProd p`
  is the hook length formula for the degree `f^p`; `hook_exact` checks that the division
  is exact at `n = 23`.
* `mnCycle p k` is the Murnaghan–Nakayama rule at the cycle type `(k, 1^(n-k))`, written
  with beta-numbers: each removable rim hook of length `k` contributes
  `(-1)^height · f^(p minus the hook)`. `mnChi p _ k = mnCycle p k / dim p` is the
  normalized value.

## Where the computations are connected to the spectrum

* `SymmetricGroupCharacters.lean` builds the Frobenius characters of `S_n` and proves that
  `dim p` is the degree of the character attached to `p` (hook length formula,
  `frobChar_one_eq_dim`) and that `mnCycle p k` is its value at a `k`-cycle
  (Murnaghan–Nakayama rule at `k`-cycles, `frobChar_cycle_eq_mnCycle`).
* `CayleySpectrum.lean` proves that a complete family of irreducible characters determines
  every eigenvalue and eigenspace dimension of a normal Cayley graph
  (`GroupAlgebraBlocks.cayley_spectrum_of_complete_family`).
* `MaxLeanProp9.lean` joins these to the present module. `dim_sq_sum` below checks
  `∑ (f^p)^2 = 23!`, from which, with the orthogonality of the characters,
  `mem_parts23_of_isPartition` proves that `parts 23` misses no partition of `23`.
  `cayley23_spectrum_complex` proves that the sums `cayleyEig (mnChi p) 23 {19, 22, 23}`, for
  `p` in `parts 23`, are exactly the eigenvalues of the complex adjacency matrix of
  `Cay(S_23, C(23, {19, 22, 23}))`, and gives the dimension of every eigenspace.
  `table1_irreducible_characters_window` proves that the closed forms in `table1_window` are
  normalized irreducible characters of `S_n`.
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

private theorem getD_le_of_forall_le : ∀ (l : List ℕ) (i a : ℕ),
    (∀ x ∈ l, x ≤ a) → l.getD i 0 ≤ a
  | [], _, a, _ => Nat.zero_le a
  | b :: _, 0, _, h => h b (by simp)
  | _ :: rest, i + 1, a, h => getD_le_of_forall_le rest i a (fun x hx => h x (by simp [hx]))

private theorem getD_le_headD_of_pairwise : ∀ (p : List ℕ) (i : ℕ),
    p.Pairwise (· ≥ ·) → p.getD i 0 ≤ p.headD 0
  | [], _, _ => Nat.le_refl 0
  | a :: _, 0, _ => Nat.le_refl a
  | a :: rest, i + 1, hpw => by
    simp only [List.headD_cons, List.getD_cons_succ]
    exact getD_le_of_forall_le rest i a (List.pairwise_cons.mp hpw).1

private theorem list_int_sum_eq_zero : ∀ (l : List ℤ), (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.sum_cons, h a (by simp), zero_add]
    exact list_int_sum_eq_zero t (fun x hx => h x (by simp [hx]))

private theorem mnCycle_eq_zero_of_head_add_len_le {p : List ℕ} {k : ℕ}
    (hpw : p.Pairwise (· ≥ ·)) (hle : p.headD 0 + p.length ≤ k) :
    mnCycle p k = 0 := by
  unfold mnCycle
  apply list_int_sum_eq_zero
  intro z hz
  rw [List.mem_map] at hz
  rcases hz with ⟨x, hx, rfl⟩
  rw [beta, List.mem_map] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  have hget : p.getD i 0 ≤ p.headD 0 := getD_le_headD_of_pairwise p i hpw
  have hlt : ¬ (k ≤ p.getD i 0 + (p.length - 1 - i)) := by omega
  exact ite_eq_right (fun h => hlt h.1)

private def w19_23 : ℤ := 56693019164221440000
private def w22_23 : ℤ := 1175091669949317120000
private def w23_23 : ℤ := 1124000727777607680000
private def top23_int : ℤ := 2355785416891146240000
private def second23_int : ℤ := 5602076992512000000
private def third23_int : ℤ := 384142422343680000

private def scale23 : ℤ := 5 * (Nat.factorial 18 : ℤ)
private def w19_s : ℤ := 1771
private def w22_s : ℤ := 36708
private def w23_s : ℤ := 35112

private theorem scale23_facts :
    0 < scale23 ∧
      w19_23 = scale23 * w19_s ∧
      w22_23 = scale23 * w22_s ∧
      w23_23 = scale23 * w23_s ∧
      second23_int = scale23 * 175 ∧
      third23_int = scale23 * 12 := by
  decide +kernel

private theorem w_vals_23 :
    cycleClassCard 23 19 = (w19_23 : ℚ) ∧
      cycleClassCard 23 22 = (w22_23 : ℚ) ∧
      cycleClassCard 23 23 = (w23_23 : ℚ) ∧
      875 * (Nat.factorial 18 : ℚ) = (second23_int : ℚ) := by
  decide +kernel

private def eig23Num (p : List ℕ) : ℤ :=
  w19_23 * mnCycle p 19 + w22_23 * mnCycle p 22 + w23_23 * mnCycle p 23

private def eig23Scaled (p : List ℕ) : ℤ :=
  (if p.headD 0 + p.length ≤ 19 then 0 else w19_s * mnCycle p 19) +
  (if p.headD 0 + p.length ≤ 22 then 0 else w22_s * mnCycle p 22) +
  (if p.headD 0 + p.length ≤ 23 then 0 else w23_s * mnCycle p 23)

private theorem eig23Num_eq_scaled {p : List ℕ} (hpw : p.Pairwise (· ≥ ·)) :
    eig23Num p = scale23 * eig23Scaled p := by
  unfold eig23Num eig23Scaled
  have h19 : (if p.headD 0 + p.length ≤ 19 then 0 else w19_s * mnCycle p 19) =
      w19_s * mnCycle p 19 := by
    split_ifs with h
    · rw [mnCycle_eq_zero_of_head_add_len_le hpw h, mul_zero]
    · rfl
  have h22 : (if p.headD 0 + p.length ≤ 22 then 0 else w22_s * mnCycle p 22) =
      w22_s * mnCycle p 22 := by
    split_ifs with h
    · rw [mnCycle_eq_zero_of_head_add_len_le hpw h, mul_zero]
    · rfl
  have h23 : (if p.headD 0 + p.length ≤ 23 then 0 else w23_s * mnCycle p 23) =
      w23_s * mnCycle p 23 := by
    split_ifs with h
    · rw [mnCycle_eq_zero_of_head_add_len_le hpw h, mul_zero]
    · rfl
  rw [h19, h22, h23, scale23_facts.2.1, scale23_facts.2.2.1, scale23_facts.2.2.2.1]
  ring

private theorem cayleyEig_mnChi_23 (p : List ℕ) :
    cayleyEig (mnChi p) 23 {19, 22, 23} = (eig23Num p : ℚ) / (dim p : ℚ) := by
  have h1922 : (19 : ℕ) ∉ ({22, 23} : Finset ℕ) := by decide
  have h2223 : (22 : ℕ) ∉ ({23} : Finset ℕ) := by decide
  rw [cayleyEig, Finset.sum_insert h1922, Finset.sum_insert h2223, Finset.sum_singleton]
  simp only [mnChi, eig23Num, w_vals_23.1, w_vals_23.2.1, w_vals_23.2.2.1]
  push_cast
  ring

private theorem hook_exact_all_true :
    allPartsAux [] (fun p => decide (Nat.factorial 23 % hookProd p = 0)) 24 23 23 = true := by
  decide +kernel

private theorem hook_exact_of_mem {p : List ℕ} (hp : p ∈ parts 23) :
    hookProd p * dim p = Nat.factorial 23 := by
  have hmod : Nat.factorial 23 % hookProd p = 0 :=
    of_decide_eq_true (allPartsAux_sound _ 24 23 23 [] hook_exact_all_true p hp)
  have hsum : p.sum = 23 := (partsAux_valid_gen 24 23 23 p hp).1
  rw [dim, hsum]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)

private theorem dim_pos_of_mem {p : List ℕ} (hp : p ∈ parts 23) : 0 < dim p := by
  have h := hook_exact_of_mem hp
  have hpos : 0 < Nat.factorial 23 := Nat.factorial_pos 23
  by_contra hle
  have h0 : dim p = 0 := by omega
  rw [h0, mul_zero] at h
  omega

private def intLtNat (x : ℤ) (m : ℕ) : Bool :=
  match x with
  | Int.ofNat a => decide (a < m)
  | Int.negSucc _ => true

private theorem intLtNat_sound {x : ℤ} {m : ℕ} (h : intLtNat x m = true) : x < (m : ℤ) := by
  cases x with
  | ofNat a =>
    simp only [intLtNat, decide_eq_true_eq] at h
    exact Int.ofNat_lt.mpr h
  | negSucc a =>
    exact Int.lt_of_lt_of_le (Int.negSucc_lt_zero a) (Int.natCast_nonneg m)

private def intEqNat (x : ℤ) (m : ℕ) : Bool :=
  match x with
  | Int.ofNat a => decide (a = m)
  | Int.negSucc _ => false

private theorem intEqNat_sound {x : ℤ} {m : ℕ} (h : intEqNat x m = true) : x = (m : ℤ) := by
  cases x with
  | ofNat a =>
    simp only [intEqNat, decide_eq_true_eq] at h
    exact congrArg Int.ofNat h
  | negSucc _ =>
    simp only [intEqNat, Bool.false_eq_true] at h

private def isTied23 (p : List ℕ) : Bool :=
  p == List.replicate 23 1 || p == [21, 1, 1] ||
  p == 3 :: List.replicate 20 1 || p == 2 :: 2 :: List.replicate 19 1

private theorem isTied23_iff (p : List ℕ) : isTied23 p = true ↔ p ∈ tied23 := by
  simp only [isTied23, tied23, Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc]

private def checkEig23 (p : List ℕ) : Bool :=
  if p.headD 0 + p.length ≤ 19 then true
  else if p == [23] then true
  else if isTied23 p then
    intEqNat (eig23Scaled p) (175 * dim p)
  else if p == [20, 2, 1] then
    intEqNat (eig23Scaled p) (12 * dim p)
  else
    intLtNat (eig23Scaled p) (12 * dim p)

private theorem checkEig23_b1 : allPartsAux [1] checkEig23 23 22 1 = true := by decide +kernel
private theorem checkEig23_b2 : allPartsAux [2] checkEig23 23 21 2 = true := by decide +kernel
private theorem checkEig23_b3 : allPartsAux [3] checkEig23 23 20 3 = true := by decide +kernel
private theorem checkEig23_b4 : allPartsAux [4] checkEig23 23 19 4 = true := by decide +kernel
private theorem checkEig23_b5 : allPartsAux [5] checkEig23 23 18 5 = true := by decide +kernel
private theorem checkEig23_b6 : allPartsAux [6] checkEig23 23 17 6 = true := by decide +kernel
private theorem checkEig23_b7 : allPartsAux [7] checkEig23 23 16 7 = true := by decide +kernel
private theorem checkEig23_b8 : allPartsAux [8] checkEig23 23 15 8 = true := by decide +kernel
private theorem checkEig23_b9 : allPartsAux [9] checkEig23 23 14 9 = true := by decide +kernel
private theorem checkEig23_b10 : allPartsAux [10] checkEig23 23 13 10 = true := by decide +kernel
private theorem checkEig23_b11 : allPartsAux [11] checkEig23 23 12 11 = true := by decide +kernel
private theorem checkEig23_b12 : allPartsAux [12] checkEig23 23 11 12 = true := by decide +kernel
private theorem checkEig23_b13 : allPartsAux [13] checkEig23 23 10 13 = true := by decide +kernel
private theorem checkEig23_b14 : allPartsAux [14] checkEig23 23 9 14 = true := by decide +kernel
private theorem checkEig23_b15 : allPartsAux [15] checkEig23 23 8 15 = true := by decide +kernel
private theorem checkEig23_b16 : allPartsAux [16] checkEig23 23 7 16 = true := by decide +kernel
private theorem checkEig23_b17 : allPartsAux [17] checkEig23 23 6 17 = true := by decide +kernel
private theorem checkEig23_b18 : allPartsAux [18] checkEig23 23 5 18 = true := by decide +kernel
private theorem checkEig23_b19 : allPartsAux [19] checkEig23 23 4 19 = true := by decide +kernel
private theorem checkEig23_b20 : allPartsAux [20] checkEig23 23 3 20 = true := by decide +kernel
private theorem checkEig23_b21 : allPartsAux [21] checkEig23 23 2 21 = true := by decide +kernel
private theorem checkEig23_b22 : allPartsAux [22] checkEig23 23 1 22 = true := by decide +kernel
private theorem checkEig23_b23 : allPartsAux [23] checkEig23 23 0 23 = true := by decide +kernel

private theorem checkEig23_all_true : allPartsAux [] checkEig23 24 23 23 = true := by
  simp only [allPartsAux, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.min_self, List.all_eq_true,
    List.mem_range]
  intro i hi
  interval_cases i
  · exact checkEig23_b1
  · exact checkEig23_b2
  · exact checkEig23_b3
  · exact checkEig23_b4
  · exact checkEig23_b5
  · exact checkEig23_b6
  · exact checkEig23_b7
  · exact checkEig23_b8
  · exact checkEig23_b9
  · exact checkEig23_b10
  · exact checkEig23_b11
  · exact checkEig23_b12
  · exact checkEig23_b13
  · exact checkEig23_b14
  · exact checkEig23_b15
  · exact checkEig23_b16
  · exact checkEig23_b17
  · exact checkEig23_b18
  · exact checkEig23_b19
  · exact checkEig23_b20
  · exact checkEig23_b21
  · exact checkEig23_b22
  · exact checkEig23_b23

private theorem eig23Num_classified {p : List ℕ} (hp : p ∈ parts 23) :
    p = [23] ∨
    (p ∈ tied23 ∧ eig23Num p = second23_int * (dim p : ℤ)) ∨
    (p = [20, 2, 1] ∧ eig23Num p = third23_int * (dim p : ℤ)) ∨
    (p ≠ [23] ∧ p ∉ tied23 ∧ p ≠ [20, 2, 1] ∧ eig23Num p < third23_int * (dim p : ℤ)) := by
  have hpw := (partsAux_valid_gen 24 23 23 p hp).2.2.1
  have hsc : eig23Num p = scale23 * eig23Scaled p := eig23Num_eq_scaled hpw
  have hd : 0 < dim p := dim_pos_of_mem hp
  have hc : checkEig23 p = true :=
    allPartsAux_sound checkEig23 24 23 23 [] checkEig23_all_true p hp
  by_cases h19 : p.headD 0 + p.length ≤ 19
  · have hzero : eig23Scaled p = 0 := by
      unfold eig23Scaled
      have h22 : p.headD 0 + p.length ≤ 22 := by omega
      have h23 : p.headD 0 + p.length ≤ 23 := by omega
      rw [ite_eq_left h19, ite_eq_left h22, ite_eq_left h23]
      rfl
    have hntop : p ≠ [23] := by rintro rfl; simp at h19
    have hntied : p ∉ tied23 := by
      intro hm
      simp only [tied23, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> simp at h19
    have hnthird : p ≠ [20, 2, 1] := by rintro rfl; simp at h19
    right; right; right
    refine ⟨hntop, hntied, hnthird, ?_⟩
    rw [hsc, hzero, mul_zero]
    unfold third23_int
    omega
  · unfold checkEig23 at hc
    rw [ite_eq_right h19] at hc
    by_cases htop : p = [23]
    · exact Or.inl htop
    · have htopB : (p == [23]) = false := beq_false_of_ne htop
      simp only [htopB, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases htied : p ∈ tied23
      · have htiedB : isTied23 p = true := (isTied23_iff p).mpr htied
        simp only [htiedB, ↓reduceIte] at hc
        have heq := intEqNat_sound hc
        right; left
        refine ⟨htied, ?_⟩
        rw [hsc, heq, scale23_facts.2.2.2.2.1]
        push_cast
        ring
      · have htiedB : isTied23 p = false := Bool.eq_false_iff.mpr (mt (isTied23_iff p).mp htied)
        simp only [htiedB, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases hthird : p = [20, 2, 1]
        · have hthirdB : (p == [20, 2, 1]) = true := beq_iff_eq.mpr hthird
          simp only [hthirdB, ↓reduceIte] at hc
          have heq := intEqNat_sound hc
          right; right; left
          refine ⟨hthird, ?_⟩
          rw [hsc, heq, scale23_facts.2.2.2.2.2]
          push_cast
          ring
        · have hthirdB : (p == [20, 2, 1]) = false := beq_false_of_ne hthird
          simp only [hthirdB, Bool.false_eq_true, ↓reduceIte] at hc
          have hlt := intLtNat_sound hc
          right; right; right
          refine ⟨htop, htied, hthird, ?_⟩
          rw [hsc, scale23_facts.2.2.2.2.2]
          have hmul : scale23 * eig23Scaled p < scale23 * ((12 * dim p : ℕ) : ℤ) :=
            mul_lt_mul_of_pos_left hlt scale23_facts.1
          push_cast at hmul
          linarith

/-! ## Table 1 against the Murnaghan–Nakayama rule -/

private def sgnInt (k : ℕ) : ℤ := if k % 2 = 0 then -1 else 1
private def chiBNum (n k : ℕ) : ℤ := (n : ℤ) - k - 1
private def chiBDen (n : ℕ) : ℤ := (n : ℤ) - 1
private def chiANum (n k : ℕ) : ℤ :=
  ((n : ℤ) - k) * ((n : ℤ) - k - 2) * ((n : ℤ) - k - 4) - (if k = 3 then 3 else 0)
private def chiADen (n : ℕ) : ℤ := (n : ℤ) * ((n : ℤ) - 2) * ((n : ℤ) - 4)
private def chiTNum (n k : ℕ) : ℤ :=
  ((n : ℤ) - k) * ((n : ℤ) - k - 3) + (if k = 2 then 2 else 0)
private def chiTDen (n : ℕ) : ℤ := (n : ℤ) * ((n : ℤ) - 3)
private def chiHNum (n k : ℕ) : ℤ :=
  ((n : ℤ) - k - 1) * ((n : ℤ) - k - 2) - (if k = 2 then 2 else 0)
private def chiHDen (n : ℕ) : ℤ := ((n : ℤ) - 1) * ((n : ℤ) - 2)
private def chiTcNum (n k : ℕ) : ℤ := sgnInt k * chiTNum n k
private def chiHcNum (n k : ℕ) : ℤ := sgnInt k * chiHNum n k

private theorem chiSgn_eq_rat (n k : ℕ) : chiSgn n k = (sgnInt k : ℚ) / (1 : ℚ) := by
  unfold chiSgn sgnInt
  by_cases h : Even k
  · have h2 : k % 2 = 0 := Nat.even_iff.mp h
    rw [ite_eq_left h, ite_eq_left h2]
    norm_num
  · have h2 : k % 2 ≠ 0 := mt Nat.even_iff.mpr h
    rw [ite_eq_right h, ite_eq_right h2]
    norm_num

private theorem chiB_eq_rat (n k : ℕ) : chiB n k = (chiBNum n k : ℚ) / (chiBDen n : ℚ) := by
  unfold chiB chiBNum chiBDen; push_cast; rfl

private theorem chiA_eq_rat (n k : ℕ) : chiA n k = (chiANum n k : ℚ) / (chiADen n : ℚ) := by
  unfold chiA chiANum chiADen; split_ifs <;> (push_cast; rfl)

private theorem chiT_eq_rat (n k : ℕ) : chiT n k = (chiTNum n k : ℚ) / (chiTDen n : ℚ) := by
  unfold chiT chiTNum chiTDen; split_ifs <;> (push_cast; rfl)

private theorem chiH_eq_rat (n k : ℕ) : chiH n k = (chiHNum n k : ℚ) / (chiHDen n : ℚ) := by
  unfold chiH chiHNum chiHDen; split_ifs <;> (push_cast; rfl)

private theorem chiTc_eq_rat (n k : ℕ) : chiTc n k = (chiTcNum n k : ℚ) / (chiTDen n : ℚ) := by
  unfold chiTc chiTcNum
  rw [chiSgn_eq_rat, chiT_eq_rat]
  simp only [div_one, Int.cast_mul, mul_div_assoc]

private theorem chiHc_eq_rat (n k : ℕ) : chiHc n k = (chiHcNum n k : ℚ) / (chiHDen n : ℚ) := by
  unfold chiHc chiHcNum
  rw [chiSgn_eq_rat, chiH_eq_rat]
  simp only [div_one, Int.cast_mul, mul_div_assoc]

private theorem rat_div_eq_mnChi {num den : ℤ} {l : List ℕ} {n k : ℕ} {d : ℕ}
    (hden : den ≠ 0) (hd : dim l = d) (hdpos : 0 < d)
    (heq : num * (d : ℤ) = mnCycle l k * den) :
    (num : ℚ) / (den : ℚ) = mnChi l n k := by
  unfold mnChi
  rw [hd]
  have hdenQ : (den : ℚ) ≠ 0 := by exact_mod_cast hden
  have hdimQ : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
  rw [div_eq_div_iff hdenQ hdimQ]
  exact_mod_cast heq

private def checkTable1Row (n dB dA dT dH dSgn dTc dHc k : ℕ) : Bool :=
  decide (chiBNum n k * (dB : ℤ) = mnCycle [n - 1, 1] k * chiBDen n) &&
  decide (chiANum n k * (dA : ℤ) = mnCycle [n - 3, 2, 1] k * chiADen n) &&
  decide (chiTNum n k * (dT : ℤ) = mnCycle [n - 2, 2] k * chiTDen n) &&
  decide (chiHNum n k * (dH : ℤ) = mnCycle [n - 2, 1, 1] k * chiHDen n) &&
  decide (sgnInt k * (dSgn : ℤ) = mnCycle (List.replicate n 1) k) &&
  decide (chiTcNum n k * (dTc : ℤ) = mnCycle (2 :: 2 :: List.replicate (n - 4) 1) k * chiTDen n) &&
  decide (chiHcNum n k * (dHc : ℤ) = mnCycle (3 :: List.replicate (n - 3) 1) k * chiHDen n)

private def checkTable1N (n : ℕ) : Bool :=
  let dB := n - 1
  let dA := n * (n - 2) * (n - 4) / 3
  let dT := n * (n - 3) / 2
  let dH := (n - 1) * (n - 2) / 2
  decide (dim [n - 1, 1] = dB) &&
  decide (dim [n - 3, 2, 1] = dA) &&
  decide (dim [n - 2, 2] = dT) &&
  decide (dim [n - 2, 1, 1] = dH) &&
  decide (dim (List.replicate n 1) = 1) &&
  decide (dim (2 :: 2 :: List.replicate (n - 4) 1) = dT) &&
  decide (dim (3 :: List.replicate (n - 3) 1) = dH) &&
  (List.range (n - 1)).all (fun i => checkTable1Row n dB dA dT dH 1 dT dH (i + 2))

private theorem table1_of_checkTable1N {n : ℕ} (h7 : 7 ≤ n) (hc : checkTable1N n = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      chiB n k = mnChi [n - 1, 1] n k ∧ chiA n k = mnChi [n - 3, 2, 1] n k ∧
        chiT n k = mnChi [n - 2, 2] n k ∧ chiH n k = mnChi [n - 2, 1, 1] n k ∧
        chiSgn n k = mnChi (List.replicate n 1) n k ∧
        chiTc n k = mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k ∧
        chiHc n k = mnChi (3 :: List.replicate (n - 3) 1) n k := by
  simp only [checkTable1N, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hdB, hdA⟩, hdT⟩, hdH⟩, hdSgn⟩, hdTc⟩, hdHc⟩, hrows⟩ := hc
  intro k hk2 hkn
  have hrow := hrows (k - 2) (by omega)
  rw [show k - 2 + 2 = k by omega] at hrow
  simp only [checkTable1Row, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨hB, hA⟩, hT⟩, hH⟩, hSgn⟩, hTc⟩, hHc⟩ := hrow
  have hBden : chiBDen n ≠ 0 := by unfold chiBDen; omega
  have hAden : chiADen n ≠ 0 := by
    unfold chiADen
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have hTden : chiTDen n ≠ 0 := by
    unfold chiTDen
    exact mul_ne_zero (by omega) (by omega)
  have hHden : chiHDen n ≠ 0 := by
    unfold chiHDen
    exact mul_ne_zero (by omega) (by omega)
  have hposB : 0 < n - 1 := by omega
  have hposA : 0 < n * (n - 2) * (n - 4) / 3 := by
    have h1 : 3 ≤ n - 4 := by omega
    have h2 : 0 < n * (n - 2) := Nat.mul_pos (by omega) (by omega)
    have h3 : 3 ≤ n * (n - 2) * (n - 4) := le_trans h1 (Nat.le_mul_of_pos_left _ h2)
    omega
  have hposT : 0 < n * (n - 3) / 2 := by
    have h1 : 2 ≤ n - 3 := by omega
    have h3 : 2 ≤ n * (n - 3) := le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hposH : 0 < (n - 1) * (n - 2) / 2 := by
    have h1 : 2 ≤ n - 2 := by omega
    have h3 : 2 ≤ (n - 1) * (n - 2) := le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [chiB_eq_rat]; exact rat_div_eq_mnChi hBden hdB hposB hB
  · rw [chiA_eq_rat]; exact rat_div_eq_mnChi hAden hdA hposA hA
  · rw [chiT_eq_rat]; exact rat_div_eq_mnChi hTden hdT hposT hT
  · rw [chiH_eq_rat]; exact rat_div_eq_mnChi hHden hdH hposH hH
  · rw [chiSgn_eq_rat]; exact rat_div_eq_mnChi one_ne_zero hdSgn Nat.one_pos (by simpa using hSgn)
  · rw [chiTc_eq_rat]; exact rat_div_eq_mnChi hTden hdTc hposT hTc
  · rw [chiHc_eq_rat]; exact rat_div_eq_mnChi hHden hdHc hposH hHc

private theorem checkTable1_7 : checkTable1N 7 = true := by decide +kernel
private theorem checkTable1_9 : checkTable1N 9 = true := by decide +kernel
private theorem checkTable1_11 : checkTable1N 11 = true := by decide +kernel
private theorem checkTable1_13 : checkTable1N 13 = true := by decide +kernel
private theorem checkTable1_15 : checkTable1N 15 = true := by decide +kernel
private theorem checkTable1_17 : checkTable1N 17 = true := by decide +kernel
private theorem checkTable1_19 : checkTable1N 19 = true := by decide +kernel
private theorem checkTable1_21 : checkTable1N 21 = true := by decide +kernel
private theorem checkTable1_23 : checkTable1N 23 = true := by decide +kernel
private theorem checkTable1_25 : checkTable1N 25 = true := by decide +kernel

/-- The seven closed forms of the specification equal the Murnaghan–Nakayama values of
`(n-1,1)`, `(n-3,2,1)`, `(n-2,2)`, `(n-2,1^2)`, `(1^n)`, `(2^2,1^(n-4))` and `(3,1^(n-3))`
at every `k`-cycle, `2 ≤ k ≤ n`, for every odd `n` from `7` to `25`. -/
theorem table1_window : ∀ n, 7 ≤ n → n ≤ 25 → Odd n → ∀ k, 2 ≤ k → k ≤ n →
    chiB n k = mnChi [n - 1, 1] n k ∧ chiA n k = mnChi [n - 3, 2, 1] n k ∧
      chiT n k = mnChi [n - 2, 2] n k ∧ chiH n k = mnChi [n - 2, 1, 1] n k ∧
      chiSgn n k = mnChi (List.replicate n 1) n k ∧
      chiTc n k = mnChi (2 :: 2 :: List.replicate (n - 4) 1) n k ∧
      chiHc n k = mnChi (3 :: List.replicate (n - 3) 1) n k := by
  intro n h7 h25 hn
  interval_cases n
  · exact table1_of_checkTable1N (by omega) checkTable1_7
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_9
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_11
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_13
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_15
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_17
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_19
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_21
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_23
  · exact absurd hn (by decide)
  · exact table1_of_checkTable1N (by omega) checkTable1_25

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
theorem hook_exact : ∀ p ∈ parts 23, hookProd p * dim p = Nat.factorial 23 :=
  fun _ hp => hook_exact_of_mem hp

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
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  have hdZ : (0 : ℤ) < (dim p : ℤ) := Int.natCast_pos.mpr (dim_pos_of_mem hp)
  have hlt : eig23Num p < top23_int * (dim p : ℤ) := by
    rcases eig23Num_classified hp with htop | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, _, hlt⟩
    · exact absurd htop hne
    · rw [heq]; unfold second23_int top23_int; nlinarith
    · rw [heq]; unfold third23_int top23_int; nlinarith
    · unfold third23_int top23_int at *; nlinarith
  rw [cayleyEig_mnChi_23, div_lt_iff₀ hd_pos]
  have hq : (eig23Num p : ℚ) < ((top23_int * (dim p : ℤ) : ℤ) : ℚ) := by exact_mod_cast hlt
  simpa [top23_int] using hq

/-- Every partition other than `(23)` gives at most `875 · 18!`. -/
theorem eig_le_second : ∀ p ∈ parts 23, p ≠ [23] →
    cayleyEig (mnChi p) 23 {19, 22, 23} ≤ 875 * (Nat.factorial 18 : ℚ) := by
  intro p hp hne
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  have hdZ : (0 : ℤ) < (dim p : ℤ) := Int.natCast_pos.mpr (dim_pos_of_mem hp)
  have hle : eig23Num p ≤ second23_int * (dim p : ℤ) := by
    rcases eig23Num_classified hp with htop | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, _, hlt⟩
    · exact absurd htop hne
    · rw [heq]
    · rw [heq]; unfold third23_int second23_int; nlinarith
    · unfold third23_int second23_int at *; nlinarith
  rw [cayleyEig_mnChi_23, w_vals_23.2.2.2, div_le_iff₀ hd_pos]
  exact_mod_cast hle

/-- The value `875 · 18!` is attained exactly at the four tied partitions. -/
theorem eig_eq_second : ∀ p ∈ parts 23,
    (cayleyEig (mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ↔ p ∈ tied23) := by
  intro p hp
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  have hd_ne : (dim p : ℚ) ≠ 0 := ne_of_gt hd_pos
  have hdZ : (0 : ℤ) < (dim p : ℤ) := Int.natCast_pos.mpr (dim_pos_of_mem hp)
  rcases eig23Num_classified hp with rfl | ⟨htied, heq⟩ | ⟨rfl, heq⟩ | ⟨_, hntied, _, hlt⟩
  · constructor
    · intro h; rw [eig_top.1, w_vals_23.2.2.2] at h; unfold second23_int at h; norm_num at h
    · intro h; exfalso; revert h; decide
  · constructor
    · intro _; exact htied
    · intro _; rw [cayleyEig_mnChi_23, w_vals_23.2.2.2, div_eq_iff hd_ne]; exact_mod_cast heq
  · constructor
    · intro h
      rw [cayleyEig_mnChi_23, w_vals_23.2.2.2, div_eq_iff hd_ne] at h
      have hZ : eig23Num [20, 2, 1] = second23_int * (dim [20, 2, 1] : ℤ) := by exact_mod_cast h
      rw [heq] at hZ; unfold third23_int second23_int at hZ; nlinarith
    · intro h; exfalso; revert h; decide
  · constructor
    · intro h
      rw [cayleyEig_mnChi_23, w_vals_23.2.2.2, div_eq_iff hd_ne] at h
      have hZ : eig23Num p = second23_int * (dim p : ℤ) := by exact_mod_cast h
      unfold third23_int second23_int at *; nlinarith
    · intro h; exact absurd h hntied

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
  refine ⟨?_, by norm_num [Nat.factorial]⟩
  intro p hp hne hnt
  have hd_pos : (0 : ℚ) < (dim p : ℚ) := Nat.cast_pos.mpr (dim_pos_of_mem hp)
  have hd_ne : (dim p : ℚ) ≠ 0 := ne_of_gt hd_pos
  rcases eig23Num_classified hp with htop | ⟨htied, _⟩ | ⟨rfl, heq⟩ | ⟨_, _, hnthird, hlt⟩
  · exact absurd htop hne
  · exact absurd htied hnt
  · constructor
    · rw [cayleyEig_mnChi_23, div_le_iff₀ hd_pos]
      have hq : (eig23Num [20, 2, 1] : ℚ) = ((third23_int * (dim [20, 2, 1] : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast heq
      have hq' : (eig23Num [20, 2, 1] : ℚ) = 384142422343680000 * (dim [20, 2, 1] : ℚ) := by
        simpa [third23_int] using hq
      exact le_of_eq hq'
    · constructor
      · intro _; rfl
      · intro _
        rw [cayleyEig_mnChi_23, div_eq_iff hd_ne]
        have hq : (eig23Num [20, 2, 1] : ℚ) = ((third23_int * (dim [20, 2, 1] : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast heq
        simpa [third23_int] using hq
  · constructor
    · rw [cayleyEig_mnChi_23, div_le_iff₀ hd_pos]
      have hq : (eig23Num p : ℚ) < ((third23_int * (dim p : ℤ) : ℤ) : ℚ) := by exact_mod_cast hlt
      exact le_of_lt (by simpa [third23_int] using hq)
    · constructor
      · intro h
        rw [cayleyEig_mnChi_23, div_eq_iff hd_ne] at h
        have hZ : eig23Num p = third23_int * (dim p : ℤ) := by
          unfold third23_int; exact_mod_cast h
        omega
      · intro h; exact absurd h hnthird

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
