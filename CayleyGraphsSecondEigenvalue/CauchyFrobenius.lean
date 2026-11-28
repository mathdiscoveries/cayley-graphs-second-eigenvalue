/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial Cauchy Determinant, Reversed Vandermonde, and Power-Series Orthogonality

This module establishes the algebraic core of Frobenius's character theory of `S_n`:

* `det_cauchyPolyMat`: the polynomial Cauchy determinant identity
  `det (∏_{k ≠ j} (1 - x_i y_k)) = det (vandermonde x) * det (vandermonde y)`,
  proved over any commutative ring via the explicit factorization
  `B = vandermonde x * cauchyLower y * (vandermonde y)ᵀ`.
* `det_vandermondeRev` and `det_descFactorial_rev`: the reversed Vandermonde
  determinant `∏_{i < j} (v_i - v_j)` and its falling-factorial counterpart via
  `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde` and `descPochhammer`.
* `vanderRev`, `rename_vanderRev`, `vanderRev_eq_sum`: the alternating Vandermonde
  polynomial in `MvPolynomial (Fin m) ℚ`.
* `geomSeries`, `det_geomSeries_eq`, `coeff_det_geomSeries`, `coeff_prod_geomSeries_eq_cauchyHomog`:
  the formal power-series identity `det ((1 - X_i Y_j)⁻¹) = (∏ (1 - X_i Y_j)⁻¹) Δ(X) Δ(Y)`
  and exact coefficient extraction at strictly decreasing exponent pairs `(β₁, β₂)`.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.CauchyFrobenius

open scoped BigOperators Matrix

section CauchyPoly

variable {R : Type*} [CommRing R]

/-- Elementary symmetric sum of degree `r` over a subset `s ⊆ Fin m`. -/
def esymmFin {m : ℕ} (s : Finset (Fin m)) (y : Fin m → R) (r : ℕ) : R :=
  ∑ t ∈ s.powersetCard r, ∏ k ∈ t, y k

@[simp]
lemma esymmFin_zero {m : ℕ} (s : Finset (Fin m)) (y : Fin m → R) :
    esymmFin s y 0 = 1 := by
  simp [esymmFin]

lemma esymmFin_insert_erase {m : ℕ} (y : Fin m → R) (j : Fin m) (r : ℕ) :
    esymmFin Finset.univ y (r + 1) =
      esymmFin (Finset.univ.erase j) y (r + 1) + y j * esymmFin (Finset.univ.erase j) y r := by
  unfold esymmFin
  have hmem : j ∉ (Finset.univ : Finset (Fin m)).erase j := Finset.notMem_erase j _
  have huniv : insert j ((Finset.univ : Finset (Fin m)).erase j) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ j)
  conv_lhs => rw [← huniv]
  rw [Finset.powersetCard_succ_insert hmem, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hj : j ∉ t := fun h => hmem ((Finset.mem_powersetCard.mp ht).1 h)
      rw [Finset.prod_insert hj]
    · intro t₁ ht₁ t₂ ht₂ heq
      have hj₁ : j ∉ t₁ := fun h => hmem ((Finset.mem_powersetCard.mp ht₁).1 h)
      have hj₂ : j ∉ t₂ := fun h => hmem ((Finset.mem_powersetCard.mp ht₂).1 h)
      have := congr_arg (fun s => s.erase j) heq
      simpa [Finset.erase_insert hj₁, Finset.erase_insert hj₂] using this
  · rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_image] at ht₂
    obtain ⟨t', _, rfl⟩ := ht₂
    exact hmem ((Finset.mem_powersetCard.mp ht₁).1 (Finset.mem_insert_self j t'))

/-- Unit lower-triangular matrix `L(y)` with `L(y)_{r,s} = (-1)^(r-s) e_{r-s}(y)` for `s ≤ r`. -/
def cauchyLower {m : ℕ} (y : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r s =>
    if s ≤ r then (-1 : R) ^ (r.val - s.val) * esymmFin Finset.univ y (r.val - s.val) else 0

lemma det_cauchyLower {m : ℕ} (y : Fin m → R) : (cauchyLower y).det = 1 := by
  have hlt : (cauchyLower y).IsLowerTriangular := by
    intro r s hrs
    simp only [cauchyLower, Matrix.of_apply]
    have : ¬ s ≤ r := not_le.mpr hrs
    simp [this]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [cauchyLower]

lemma cauchyLower_mul_vandermondeT_aux {m : ℕ} (y : Fin m → R) (j : Fin m) :
    ∀ k : ℕ,
      ∑ s ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - s) * esymmFin Finset.univ y (k - s) * y j ^ s =
      (-1 : R) ^ k * esymmFin (Finset.univ.erase j) y k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ']
    have hshift : ∀ s ∈ Finset.range (k + 1),
        (-1 : R) ^ (k + 1 - (s + 1)) * esymmFin Finset.univ y (k + 1 - (s + 1)) * y j ^ (s + 1) =
        y j * ((-1 : R) ^ (k - s) * esymmFin Finset.univ y (k - s) * y j ^ s) := by
      intro s _
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum,
      cauchyLower_mul_vandermondeT_aux y j k, Nat.sub_zero, pow_zero, mul_one,
      esymmFin_insert_erase y j k, pow_succ]
    ring

lemma cauchyLower_mul_vandermondeT {m : ℕ} (y : Fin m → R) (r j : Fin m) :
    (cauchyLower y * (Matrix.vandermonde y)ᵀ) r j =
      (-1 : R) ^ r.val * esymmFin (Finset.univ.erase j) y r.val := by
  rw [Matrix.mul_apply]
  simp only [cauchyLower, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
    ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hbij : ∑ s ∈ Finset.univ.filter (fun s : Fin m => s ≤ r),
      (-1 : R) ^ (r.val - s.val) * esymmFin Finset.univ y (r.val - s.val) * y j ^ s.val =
      ∑ s ∈ Finset.range (r.val + 1),
        (-1 : R) ^ (r.val - s) * esymmFin Finset.univ y (r.val - s) * y j ^ s := by
    refine Finset.sum_bij (fun s _ => s.val)
      (fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
      (fun _ _ _ _ h => Fin.ext h)
      (fun s hs => ⟨⟨s, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) r.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hs)⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, cauchyLower_mul_vandermondeT_aux]

lemma prod_one_sub_eq_sum_esymm {m : ℕ} (s : Finset (Fin m)) (a : R) (y : Fin m → R) :
    ∏ k ∈ s, (1 - a * y k) =
      ∑ r ∈ Finset.range (s.card + 1), a ^ r * ((-1 : R) ^ r * esymmFin s y r) := by
  have h1 : ∏ k ∈ s, (1 - a * y k) = ∑ t ∈ s.powerset, ∏ k ∈ t, (-a * y k) := by
    have h := Finset.prod_add (fun k => -a * y k) (fun _ => (1 : R)) s
    simp only [Finset.prod_const_one, mul_one] at h
    convert h using 2 with k
    ring
  rw [h1]
  have hterm : ∀ t ∈ s.powerset, ∏ k ∈ t, (-a * y k) =
      a ^ t.card * ((-1 : R) ^ t.card * ∏ k ∈ t, y k) := by
    intro t _
    have hsplit : ∏ k ∈ t, (-a * y k) = (∏ _k ∈ t, (-a)) * (∏ k ∈ t, y k) :=
      Finset.prod_mul_distrib
    rw [hsplit, Finset.prod_const, show (-a : R) = a * (-1) by ring, mul_pow, mul_assoc]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (s.card + 1))
    (fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp ht))))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [esymmFin, Finset.mul_sum, Finset.mul_sum]
  have hset : s.powerset.filter (fun t => t.card = r) = s.powersetCard r := by
    ext t
    simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hset]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_powersetCard.mp ht).2]

/-- Matrix factorization `B(x, y) = vandermonde x * cauchyLower y * (vandermonde y)ᵀ`. -/
theorem cauchyPolyMat_eq {m : ℕ} (x y : Fin m → R) :
    Matrix.of (fun i j : Fin m => ∏ k ∈ Finset.univ.erase j, (1 - x i * y k)) =
      Matrix.vandermonde x * (cauchyLower y * (Matrix.vandermonde y)ᵀ) := by
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply]
  simp_rw [Matrix.vandermonde_apply, cauchyLower_mul_vandermondeT]
  rw [prod_one_sub_eq_sum_esymm]
  have hcard : ((Finset.univ : Finset (Fin m)).erase j).card + 1 = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < m := Fin.pos j
    omega
  rw [hcard, ← Fin.sum_univ_eq_sum_range]

/-- **Polynomial Cauchy Determinant Identity** over any commutative ring `R`. -/
theorem det_cauchyPolyMat {m : ℕ} (x y : Fin m → R) :
    (Matrix.of fun i j : Fin m => ∏ k ∈ Finset.univ.erase j, (1 - x i * y k)).det =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
  rw [cauchyPolyMat_eq, Matrix.det_mul, Matrix.det_mul, det_cauchyLower, one_mul,
    Matrix.det_transpose]

end CauchyPoly

section VandermondeRev

variable {R : Type*} [CommRing R]

private lemma sign_mul_self_cast {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma sub_one_sub_eq {m : ℕ} (j : Fin m) : m - 1 - j.val = (Fin.rev j).val := by
  rw [Fin.val_rev, Nat.sub_sub, add_comm 1 j.val]

/-- The reversed Vandermonde matrix `(v_i^(m-1-j))` has determinant `∏_{i < j} (v_i - v_j)`. -/
theorem det_vandermondeRev {m : ℕ} (v : Fin m → R) :
    (Matrix.of fun i j : Fin m => v i ^ (m - 1 - j.val)).det =
      ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), (v i - v j) := by
  have hsub : Matrix.of (fun i j : Fin m => v i ^ (m - 1 - j.val)) =
      ((Matrix.vandermonde (v ∘ Fin.rev)).submatrix Fin.revPerm id).submatrix id Fin.revPerm := by
    ext i j
    simp [Matrix.vandermonde_apply, sub_one_sub_eq]
  rw [hsub, Matrix.det_permute', Matrix.det_permute, ← mul_assoc, sign_mul_self_cast, one_mul,
    Matrix.det_vandermonde]
  simp only [Function.comp_apply]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ => ⟨Fin.rev p.2, Fin.rev p.1⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_Ioi,
        true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp)
    (fun p₁ _ p₂ _ h => by
      have h1 : Fin.rev p₁.2 = Fin.rev p₂.2 := congr_arg Sigma.fst h
      have h2 : Fin.rev p₁.1 = Fin.rev p₂.1 := by
        have := congr_arg Sigma.snd h
        simpa using this
      exact Sigma.ext (Fin.rev_injective h2) (heq_of_eq (Fin.rev_injective h1)))
    (fun q hq => ⟨⟨Fin.rev q.2, Fin.rev q.1⟩, by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_Ioi,
        true_and] at hq ⊢
      exact Fin.rev_lt_rev.mpr hq, by simp⟩)
    (fun _ _ => rfl)

/-- Product of two reversed Vandermonde determinants equals the polynomial Cauchy determinant. -/
theorem det_vandermondeRev_mul {m : ℕ} (x y : Fin m → R) :
    (Matrix.of fun i j : Fin m => x i ^ (m - 1 - j.val)).det *
      (Matrix.of fun i j : Fin m => y i ^ (m - 1 - j.val)).det =
    (Matrix.of fun i j : Fin m => ∏ k ∈ Finset.univ.erase j, (1 - x i * y k)).det := by
  have hcol : ∀ v : Fin m → R,
      (Matrix.of fun i j : Fin m => v i ^ (m - 1 - j.val)).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) * (Matrix.vandermonde v).det := by
    intro v
    have h : Matrix.of (fun i j : Fin m => v i ^ (m - 1 - j.val)) =
        (Matrix.vandermonde v).submatrix id Fin.revPerm := by
      ext i j; simp [Matrix.vandermonde_apply, sub_one_sub_eq]
    rw [h, Matrix.det_permute']
  rw [hcol x, hcol y, det_cauchyPolyMat]
  calc ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) * (Matrix.vandermonde x).det *
        (((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) * (Matrix.vandermonde y).det)
      = (((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R) *
          ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : R)) *
        ((Matrix.vandermonde x).det * (Matrix.vandermonde y).det) := by ring
    _ = (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
        rw [sign_mul_self_cast, one_mul]

/-- The falling-factorial reversed matrix `(v_i^{\underline{m-1-j}})` has the same determinant
as the reversed Vandermonde matrix `∏_{i < j} (v_i - v_j)`. -/
theorem det_descFactorial_rev {m : ℕ} (v : Fin m → ℕ) :
    (Matrix.of fun i j : Fin m => ((v i).descFactorial (m - 1 - j.val) : ℚ)).det =
      ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), ((v i : ℚ) - (v j : ℚ)) := by
  have hsub : Matrix.of (fun i j : Fin m => ((v i).descFactorial (m - 1 - j.val) : ℚ)) =
      ((Matrix.of fun i j : Fin m =>
        (descPochhammer ℚ j.val).eval ((v (Fin.rev i) : ℕ) : ℚ)).submatrix
        Fin.revPerm id).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.rev_rev,
      descPochhammer_eval_eq_descFactorial, sub_one_sub_eq]
  rw [hsub, Matrix.det_permute', Matrix.det_permute, ← mul_assoc, sign_mul_self_cast, one_mul]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin m => (v (Fin.rev i) : ℚ))
    (fun j : Fin m => descPochhammer ℚ j.val)
    (fun j => descPochhammer_natDegree ℚ j.val)
    (fun j => monic_descPochhammer ℚ j.val)]
  rw [← det_vandermondeRev (fun i => (v i : ℚ))]
  have hsub2 : Matrix.of (fun i j : Fin m => (v i : ℚ) ^ (m - 1 - j.val)) =
      ((Matrix.vandermonde (fun i : Fin m => (v (Fin.rev i) : ℚ))).submatrix
        Fin.revPerm id).submatrix id Fin.revPerm := by
    ext i j
    simp [Matrix.vandermonde_apply, sub_one_sub_eq]
  rw [hsub2, Matrix.det_permute', Matrix.det_permute, ← mul_assoc, sign_mul_self_cast, one_mul]

end VandermondeRev

section VanderPoly

/-- Product of `MvPolynomial.monomial`s over a finset. -/
lemma prod_monomial {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (f i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

/-- The alternating reversed Vandermonde polynomial `Δ_m(X) = ∏_{i < j} (X_i - X_j)`
in `MvPolynomial (Fin m) ℚ`. -/
noncomputable def vanderRev (m : ℕ) : MvPolynomial (Fin m) ℚ :=
  (Matrix.of fun i j : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ (m - 1 - j.val)).det

/-- `vanderRev m` is alternating under variable permutations. -/
theorem rename_vanderRev (m : ℕ) (π : Equiv.Perm (Fin m)) :
    MvPolynomial.rename π (vanderRev m) = ((Equiv.Perm.sign π : ℤ) : ℚ) • vanderRev m := by
  unfold vanderRev
  rw [AlgHom.map_det]
  have hmat : (MvPolynomial.rename (R := ℚ) π).mapMatrix
      (Matrix.of fun i j : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ (m - 1 - j.val)) =
      (Matrix.of fun i j : Fin m =>
        (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ (m - 1 - j.val)).submatrix π id := by
    ext i j
    simp [AlgHom.mapMatrix_apply]
  rw [hmat, Matrix.det_permute, Algebra.smul_def]
  simp [MvPolynomial.algebraMap_eq]

/-- Explicit monomial expansion of `vanderRev m`. -/
theorem vanderRev_eq_sum (m : ℕ) :
    vanderRev m = ∑ π : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign π : ℤ) : ℚ) •
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin m => m - 1 - (π i).val) 1 := by
  unfold vanderRev
  rw [Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun π => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.of_apply]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  congr 1
  have hprod_reindex :
      (∏ i : Fin m, (MvPolynomial.X (π i) : MvPolynomial (Fin m) ℚ) ^ (m - 1 - i.val)) =
      ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℚ) ^ (m - 1 - (π⁻¹ j).val) := by
    refine Fintype.prod_equiv π _ _ fun i => ?_
    simp
  rw [hprod_reindex]
  have hprod : ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℚ) ^ (m - 1 - (π⁻¹ j).val) =
      MvPolynomial.monomial (∑ j : Fin m, Finsupp.single j (m - 1 - (π⁻¹ j).val)) (1 : ℚ) := by
    have h1 : ∀ j : Fin m,
        (MvPolynomial.X j : MvPolynomial (Fin m) ℚ) ^ (m - 1 - (π⁻¹ j).val) =
        MvPolynomial.monomial (Finsupp.single j (m - 1 - (π⁻¹ j).val)) (1 : ℚ) := fun j =>
      MvPolynomial.X_pow_eq_monomial
    simp_rw [h1, prod_monomial, Finset.prod_const_one]
  rw [hprod]
  refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℚ)) ?_
  ext i
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rfl

end VanderPoly

section PowerSeriesCauchy

open scoped Classical in
/-- Combine two exponent vectors `β₁, β₂ : Fin m → ℕ` into a `Finsupp` on `Fin m ⊕ Fin m`. -/
noncomputable def pairFinsupp {m : ℕ} (β₁ β₂ : Fin m → ℕ) : (Fin m ⊕ Fin m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim β₁ β₂)

@[simp]
lemma pairFinsupp_inl {m : ℕ} (β₁ β₂ : Fin m → ℕ) (i : Fin m) :
    pairFinsupp β₁ β₂ (Sum.inl i) = β₁ i := by
  simp [pairFinsupp]

@[simp]
lemma pairFinsupp_inr {m : ℕ} (β₁ β₂ : Fin m → ℕ) (j : Fin m) :
    pairFinsupp β₁ β₂ (Sum.inr j) = β₂ j := by
  simp [pairFinsupp]

open scoped Classical in
/-- The geometric formal power series `∑_{k ≥ 0} (X_i Y_j)^k` in `MvPowerSeries (Fin m ⊕ Fin m) ℚ`. -/
noncomputable def geomSeries (m : ℕ) (i j : Fin m) : MvPowerSeries (Fin m ⊕ Fin m) ℚ :=
  fun d => if ∃ k : ℕ, d = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k then 1 else 0

lemma coeff_geomSeries (m : ℕ) (i j : Fin m) (d : (Fin m ⊕ Fin m) →₀ ℕ) :
    letI := Classical.dec (∃ k : ℕ, d = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k)
    MvPowerSeries.coeff d (geomSeries m i j) =
      if ∃ k : ℕ, d = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k then 1 else 0 := by
  classical
  rfl

/-- `(1 - X_i Y_j) * geomSeries m i j = 1` in `MvPowerSeries (Fin m ⊕ Fin m) ℚ`. -/
theorem one_sub_mul_geomSeries (m : ℕ) (i j : Fin m) :
    (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j)) * geomSeries m i j = 1 := by
  classical
  ext d
  let e : (Fin m ⊕ Fin m) →₀ ℕ := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
  have hXY : (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin m ⊕ Fin m) ℚ) *
      MvPowerSeries.X (Sum.inr j) = MvPowerSeries.monomial e (1 : ℚ) := by
    simp [e, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial]
  rw [sub_mul, one_mul, hXY, map_sub, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ e ≤ 0 := by
      intro h
      have := h (Sum.inl i)
      simp [e] at this
    rw [ite_eq_left rfl, ite_eq_right hnot, sub_zero, coeff_geomSeries,
      ite_eq_left ⟨0, by simp⟩]
  · simp only [hd0, ↓reduceIte, one_mul, sub_eq_zero]
    by_cases hmem : ∃ k : ℕ, d = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k
    · obtain ⟨k, rfl⟩ := hmem
      have hk : k ≠ 0 := by
        rintro rfl; exact hd0 (by simp)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hle : e ≤ Finsupp.single (Sum.inl i) (k' + 1) + Finsupp.single (Sum.inr j) (k' + 1) := by
        intro x
        rcases x with a | b
        · by_cases ha : a = i <;> simp [e, ha]
        · by_cases hb : b = j <;> simp [e, hb]
      have hsub : Finsupp.single (Sum.inl i) (k' + 1) + Finsupp.single (Sum.inr j) (k' + 1) - e =
          Finsupp.single (Sum.inl i) k' + Finsupp.single (Sum.inr j) k' := by
        ext x
        rcases x with a | b
        · by_cases ha : a = i <;> simp [e, ha]
        · by_cases hb : b = j <;> simp [e, hb]
      rw [ite_eq_left hle, hsub, coeff_geomSeries, coeff_geomSeries,
        ite_eq_left ⟨k' + 1, rfl⟩, ite_eq_left ⟨k', rfl⟩]
    · rw [coeff_geomSeries, ite_eq_right hmem]
      symm
      split_ifs with hle
      · rw [coeff_geomSeries, ite_eq_right]
        rintro ⟨k', hk'⟩
        apply hmem
        refine ⟨k' + 1, ?_⟩
        have hadd := tsub_add_cancel_of_le hle
        rw [hk'] at hadd
        rw [← hadd]
        ext x
        rcases x with a | b
        · by_cases ha : a = i <;> simp [e, ha]
        · by_cases hb : b = j <;> simp [e, hb]
      · rfl

/-- The matrix Cauchy identity in `MvPowerSeries (Fin m ⊕ Fin m) ℚ`:
`det (geomSeries m) = (∏_{i,j} geomSeries m i j) * Δ(X) * Δ(Y)`. -/
theorem det_geomSeries_eq (m : ℕ) :
    (Matrix.of fun i j : Fin m => geomSeries m i j).det =
      (∏ i : Fin m, ∏ j : Fin m, geomSeries m i j) *
        (((MvPolynomial.rename Sum.inl (vanderRev m) : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
            MvPowerSeries (Fin m ⊕ Fin m) ℚ) *
          ((MvPolynomial.rename Sum.inr (vanderRev m) : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
            MvPowerSeries (Fin m ⊕ Fin m) ℚ)) := by
  let Xv : Fin m → MvPowerSeries (Fin m ⊕ Fin m) ℚ := fun i => MvPowerSeries.X (Sum.inl i)
  let Yv : Fin m → MvPowerSeries (Fin m ⊕ Fin m) ℚ := fun j => MvPowerSeries.X (Sum.inr j)
  have hV_inl : ((MvPolynomial.rename Sum.inl (vanderRev m) : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
      MvPowerSeries (Fin m ⊕ Fin m) ℚ) =
      (Matrix.of fun i j : Fin m => Xv i ^ (m - 1 - j.val)).det := by
    unfold vanderRev
    rw [AlgHom.map_det, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, RingHom.map_det]
    congr 1; ext i j
    simp [Xv, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  have hV_inr : ((MvPolynomial.rename Sum.inr (vanderRev m) : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
      MvPowerSeries (Fin m ⊕ Fin m) ℚ) =
      (Matrix.of fun i j : Fin m => Yv i ^ (m - 1 - j.val)).det := by
    unfold vanderRev
    rw [AlgHom.map_det, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, RingHom.map_det]
    congr 1; ext i j
    simp [Yv, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  rw [hV_inl, hV_inr, det_vandermondeRev_mul]
  rw [← Matrix.det_mul_column (fun i => ∏ j : Fin m, geomSeries m i j)]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => geomSeries m i k) (Finset.mem_univ j),
    mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : ∀ k ∈ Finset.univ.erase j,
      geomSeries m i k * (1 - Xv i * Yv k) = 1 := fun k _ => by
    rw [mul_comm]; exact one_sub_mul_geomSeries m i k
  rw [Finset.prod_eq_one h1, mul_one]

/-- Coefficient of `∏_{i : Fin m} geomSeries m i (π i)` at `pairFinsupp β₁ β₂`. -/
lemma coeff_prod_geomSeries_perm {m : ℕ} (π : Equiv.Perm (Fin m)) (β₁ β₂ : Fin m → ℕ) :
    MvPowerSeries.coeff (pairFinsupp β₁ β₂) (∏ i : Fin m, geomSeries m i (π i)) =
      if ∀ i : Fin m, β₁ i = β₂ (π i) then 1 else 0 := by
  classical
  have hgen : ∀ (s : Finset (Fin m)) (d : (Fin m ⊕ Fin m) →₀ ℕ),
      MvPowerSeries.coeff d (∏ i ∈ s, geomSeries m i (π i)) =
        if (∀ i ∈ s, d (Sum.inl i) = d (Sum.inr (π i))) ∧
           (∀ i ∉ s, d (Sum.inl i) = 0 ∧ d (Sum.inr (π i)) = 0)
        then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro d
      rw [Finset.prod_empty, MvPowerSeries.coeff_one]
      have hiff : d = 0 ↔ ∀ i : Fin m, d (Sum.inl i) = 0 ∧ d (Sum.inr (π i)) = 0 := by
        constructor
        · intro h i; subst h; simp
        · intro h
          ext x
          rcases x with a | b
          · exact (h a).1
          · simpa using (h (π.symm b)).2
      by_cases h : d = 0
      · simp [h]
      · have hnot : ¬ ∀ i : Fin m, d (Sum.inl i) = 0 ∧ d (Sum.inr (π i)) = 0 :=
          fun h' => h (hiff.mpr h')
        simp [h, hnot]
    | insert a s ha ih =>
      intro d
      rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
      let k := d (Sum.inl a)
      let e_k : (Fin m ⊕ Fin m) →₀ ℕ :=
        Finsupp.single (Sum.inl a) k + Finsupp.single (Sum.inr (π a)) k
      by_cases hcond : (∀ i ∈ insert a s, d (Sum.inl i) = d (Sum.inr (π i))) ∧
          (∀ i ∉ insert a s, d (Sum.inl i) = 0 ∧ d (Sum.inr (π i)) = 0)
      · rw [ite_eq_left hcond]
        have hka : d (Sum.inr (π a)) = k := (hcond.1 a (Finset.mem_insert_self a s)).symm
        have hle : e_k ≤ d := by
          intro x
          rcases x with i | j
          · by_cases hi : i = a <;> simp [e_k, k, hi]
          · by_cases hj : j = π a
            · subst hj; simp [e_k, hka]
            · simp [e_k, hj]
        rw [Finset.sum_eq_single (e_k, d - e_k)]
        · rw [coeff_geomSeries, ite_eq_left ⟨k, rfl⟩, one_mul, ih (d - e_k), ite_eq_left]
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have hia : i ≠ a := fun h => ha (h ▸ hi)
            have hπ : π i ≠ π a := fun h => hia (π.injective h)
            simp only [Finsupp.tsub_apply, e_k, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, hia.symm, hπ.symm, ↓reduceIte,
              add_zero, tsub_zero]
            exact hcond.1 i (Finset.mem_insert_of_mem hi)
          · by_cases hia : i = a
            · subst hia
              simp [e_k, k, hka]
            · have hia' : a ≠ i := Ne.symm hia
              have hπ : π i ≠ π a := fun h => hia (π.injective h)
              have hi' : i ∉ insert a s := by simp [hia, hi]
              simp only [Finsupp.tsub_apply, e_k, Finsupp.add_apply, Finsupp.single_apply,
                Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, hia', hπ.symm, ↓reduceIte,
                add_zero, tsub_zero]
              exact hcond.2 i hi'
        · rintro ⟨d₁, d₂⟩ hdmem hne
          rw [Finset.mem_antidiagonal] at hdmem
          rw [coeff_geomSeries]
          split_ifs with h1
          · obtain ⟨r, rfl⟩ := h1
            rw [ih d₂]
            split_ifs with h2
            · exfalso
              have hr : r = k := by
                have := congr_arg (fun f => f (Sum.inl a)) hdmem
                simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
                  (h2.2 a ha).1, add_zero] at this
                exact this
              subst hr
              apply hne
              refine Prod.ext rfl ?_
              have : d₂ = d - e_k := by rw [← hdmem, add_tsub_cancel_left]
              exact this
            · simp
          · simp
        · intro hnot
          exfalso
          exact hnot (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle))
      · rw [ite_eq_right hcond]
        apply Finset.sum_eq_zero
        rintro ⟨d₁, d₂⟩ hdmem
        rw [Finset.mem_antidiagonal] at hdmem
        rw [coeff_geomSeries]
        split_ifs with h1
        · obtain ⟨r, rfl⟩ := h1
          rw [ih d₂]
          split_ifs with h2
          · exfalso
            apply hcond
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · rw [← hdmem]
              rcases Finset.mem_insert.mp hi with rfl | his
              · simp [h2.2 i ha]
              · have hia : i ≠ a := fun h => ha (h ▸ his)
                have hπ : π i ≠ π a := fun h => hia (π.injective h)
                simp [hia.symm, hπ.symm, h2.1 i his]
            · rw [← hdmem]
              have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
              have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
              have hπ : π i ≠ π a := fun h => hia (π.injective h)
              simp [hia.symm, hπ.symm, h2.2 i his]
          · simp
        · simp
  simpa using hgen Finset.univ (pairFinsupp β₁ β₂)

/-- A permutation of `Fin m` mapping one strictly decreasing sequence to another must be `1`. -/
lemma perm_eq_one_of_strictAnti {m : ℕ} {β₁ β₂ : Fin m → ℕ}
    (h₁ : StrictAnti β₁) (h₂ : StrictAnti β₂) {π : Equiv.Perm (Fin m)}
    (h : ∀ i : Fin m, β₁ i = β₂ (π i)) : π = 1 ∧ β₁ = β₂ := by
  have hmono : StrictMono π := by
    intro i j hij
    have hlt : β₂ (π j) < β₂ (π i) := by rw [← h j, ← h i]; exact h₁ hij
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact lt_asymm hlt (h₂ hlt')
    · rw [heq] at hlt; exact lt_irrefl _ hlt
  have hπ : π = 1 := by
    ext i
    simp only [Equiv.Perm.coe_one, id_eq]
    have hge : ∀ k : ℕ, ∀ x : Fin m, x.val = k → k ≤ (π x).val := by
      intro k
      induction k with
      | zero => intro x _; exact Nat.zero_le _
      | succ k ih =>
        intro x hx
        have hx' : k < m := by omega
        have hlt := hmono (show (⟨k, hx'⟩ : Fin m) < x by simp [Fin.lt_def, hx])
        have hprev := ih ⟨k, hx'⟩ rfl
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
    have hle : ∀ k : ℕ, ∀ x : Fin m, m - 1 - x.val = k → (π x).val ≤ x.val := by
      intro k
      induction k with
      | zero => intro x hx; have := x.isLt; have := (π x).isLt; omega
      | succ k ih =>
        intro x hx
        have hx' : x.val + 1 < m := by omega
        have hlt : (π x).val < (π ⟨x.val + 1, hx'⟩).val :=
          hmono (show x < ⟨x.val + 1, hx'⟩ by simp [Fin.lt_def])
        have hnext : (π ⟨x.val + 1, hx'⟩).val ≤ x.val + 1 :=
          ih ⟨x.val + 1, hx'⟩ (by simp only; omega)
        omega
    exact le_antisymm (hle (m - 1 - i.val) i rfl) (hge i.val i rfl)
  refine ⟨hπ, funext fun i => ?_⟩
  simpa [hπ] using h i

/-- For strictly decreasing `β₁, β₂ : Fin m → ℕ`, the `(β₁, β₂)`-coefficient of
`det (geomSeries m)` is `1` if `β₁ = β₂` and `0` otherwise. -/
theorem coeff_det_geomSeries {m : ℕ} {β₁ β₂ : Fin m → ℕ}
    (h₁ : StrictAnti β₁) (h₂ : StrictAnti β₂) :
    MvPowerSeries.coeff (pairFinsupp β₁ β₂) (Matrix.of fun i j : Fin m => geomSeries m i j).det =
      if β₁ = β₂ then 1 else 0 := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ π : Equiv.Perm (Fin m),
      MvPowerSeries.coeff (pairFinsupp β₁ β₂)
        (Equiv.Perm.sign π • ∏ i : Fin m, geomSeries m (π i) i) =
      if π = 1 ∧ β₁ = β₂ then 1 else 0 := by
    intro π
    have hreindex : (∏ i : Fin m, geomSeries m (π i) i) = ∏ j : Fin m, geomSeries m j (π⁻¹ j) := by
      refine Fintype.prod_equiv π _ _ fun i => ?_
      simp
    rw [hreindex, Units.smul_def, map_zsmul, coeff_prod_geomSeries_perm]
    by_cases hall : ∀ i : Fin m, β₁ i = β₂ (π⁻¹ i)
    · obtain ⟨hinv, rfl⟩ := perm_eq_one_of_strictAnti h₁ h₂ hall
      have hπ1 : π = 1 := inv_eq_one.mp hinv
      subst hπ1
      simp
    · rw [ite_eq_right hall, smul_zero, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hall (fun _ => rfl)
  simp_rw [Matrix.of_apply, hterm]
  by_cases heq : β₁ = β₂
  · subst heq
    simp
  · simp [heq]

/-- Degree-`n` homogeneous part of `∏_{i,j} (1 - X_i Y_j)⁻¹` in `MvPolynomial (Fin m ⊕ Fin m) ℚ`. -/
noncomputable def cauchyHomog (m n : ℕ) : MvPolynomial (Fin m ⊕ Fin m) ℚ :=
  ∑ ν ∈ Finset.univ.filter (fun ν : (Fin m × Fin m) → Fin (n + 1) => ∑ p, (ν p).val = n),
    ∏ p : Fin m × Fin m,
      ((MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
        MvPolynomial (Fin m ⊕ Fin m) ℚ) ^ (ν p).val)

/-- Truncated geometric polynomial `∑_{k=0}^N (X_i Y_j)^k`. -/
noncomputable def geomTrunc (m N : ℕ) (i j : Fin m) : MvPolynomial (Fin m ⊕ Fin m) ℚ :=
  ∑ k : Fin (N + 1),
    (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin m ⊕ Fin m) ℚ) ^ k.val

lemma coeff_geomTrunc_eq_geomSeries {m N : ℕ} (i j : Fin m) (d : (Fin m ⊕ Fin m) →₀ ℕ)
    (hd : d (Sum.inl i) ≤ N) :
    MvPowerSeries.coeff d (geomSeries m i j) = (geomTrunc m N i j).coeff d := by
  classical
  have hterm : ∀ k : Fin (N + 1),
      ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin m) ℚ) ^ k.val).coeff d =
      if d = Finsupp.single (Sum.inl i) k.val + Finsupp.single (Sum.inr j) k.val then 1 else 0 := by
    intro k
    rw [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp only [eq_comm]
  unfold geomTrunc
  rw [MvPolynomial.coeff_sum]
  simp_rw [hterm]
  rw [coeff_geomSeries]
  by_cases hmem : ∃ k : ℕ, d = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k
  · rw [ite_eq_left hmem]
    obtain ⟨k, rfl⟩ := hmem
    have hkle : k ≤ N := by simpa using hd
    let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hkle⟩
    symm
    rw [Finset.sum_eq_single kf]
    · simp [kf]
    · intro k' _ hk'
      rw [ite_eq_right]
      intro heq
      apply hk'
      apply Fin.ext
      have := congr_arg (fun f => f (Sum.inl i)) heq
      simpa [kf] using this.symm
    · simp
  · rw [ite_eq_right hmem]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [ite_eq_right]
    intro heq
    exact hmem ⟨k.val, heq⟩

lemma coeff_prod_geomSeries_eq_geomTrunc {m N : ℕ} (s : Finset (Fin m × Fin m))
    (d : (Fin m ⊕ Fin m) →₀ ℕ) (hd : ∀ i : Fin m, d (Sum.inl i) ≤ N) :
    MvPowerSeries.coeff d (∏ p ∈ s, geomSeries m p.1 p.2) =
      (∏ p ∈ s, geomTrunc m N p.1 p.2).coeff d := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, MvPowerSeries.coeff_one, MvPolynomial.coeff_one]
    simp only [eq_comm]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul,
      MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have h1 : ∀ i : Fin m, x.1 (Sum.inl i) ≤ N := fun i => by
      have : x.1 (Sum.inl i) + x.2 (Sum.inl i) = d (Sum.inl i) := by
        simpa using congr_arg (fun f => f (Sum.inl i)) hx
      have := hd i; omega
    have h2 : ∀ i : Fin m, x.2 (Sum.inl i) ≤ N := fun i => by
      have : x.1 (Sum.inl i) + x.2 (Sum.inl i) = d (Sum.inl i) := by
        simpa using congr_arg (fun f => f (Sum.inl i)) hx
      have := hd i; omega
    rw [coeff_geomTrunc_eq_geomSeries a.1 a.2 x.1 (h1 a.1), ih x.2 h2]

/-- On any exponent `d` with left-variable total degree `∑ i, d (Sum.inl i) = n`, the coefficient
of `∏_{i,j} geomSeries m i j` equals the coefficient of the polynomial `cauchyHomog m n`. -/
theorem coeff_prod_geomSeries_eq_cauchyHomog {m n : ℕ} (d : (Fin m ⊕ Fin m) →₀ ℕ)
    (hd : ∑ i : Fin m, d (Sum.inl i) = n) :
    MvPowerSeries.coeff d (∏ i : Fin m, ∏ j : Fin m, geomSeries m i j) =
      (cauchyHomog m n).coeff d := by
  have hd_le : ∀ i : Fin m, d (Sum.inl i) ≤ n := fun i =>
    le_trans (Finset.single_le_sum (f := fun j : Fin m => d (Sum.inl j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hd.le
  rw [← Fintype.prod_prod_type', coeff_prod_geomSeries_eq_geomTrunc Finset.univ d hd_le]
  have hexp : (∏ p : Fin m × Fin m, geomTrunc m n p.1 p.2) =
      ∑ ν : (Fin m × Fin m) → Fin (n + 1),
        ∏ p : Fin m × Fin m,
          ((MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
            MvPolynomial (Fin m ⊕ Fin m) ℚ) ^ (ν p).val) := by
    simp only [geomTrunc]
    rw [Fintype.prod_sum]
  rw [hexp, cauchyHomog, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro ν _ hnot
  have hne : ∑ p : Fin m × Fin m, (ν p).val ≠ n := by
    simpa [Finset.mem_filter] using hnot
  have hprod_mon : (∏ p : Fin m × Fin m,
        ((MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
          MvPolynomial (Fin m ⊕ Fin m) ℚ) ^ (ν p).val)) =
      MvPolynomial.monomial
        (∑ p : Fin m × Fin m,
          (Finsupp.single (Sum.inl p.1) (ν p).val + Finsupp.single (Sum.inr p.2) (ν p).val)) 1 := by
    have h1 : ∀ p : Fin m × Fin m,
        ((MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
          MvPolynomial (Fin m ⊕ Fin m) ℚ) ^ (ν p).val) =
        MvPolynomial.monomial
          (Finsupp.single (Sum.inl p.1) (ν p).val + Finsupp.single (Sum.inr p.2) (ν p).val) 1 := by
      intro p
      rw [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    simp_rw [h1]
    rw [prod_monomial]
    simp
  rw [hprod_mon, MvPolynomial.coeff_monomial, ite_eq_right]
  intro heq
  apply hne
  have hsum_eq : ∑ i : Fin m,
      ((∑ p : Fin m × Fin m,
        (Finsupp.single (Sum.inl p.1) (ν p).val + Finsupp.single (Sum.inr p.2) (ν p).val)) :
          (Fin m ⊕ Fin m) →₀ ℕ) (Sum.inl i) = n := by
    rw [heq, hd]
  have hsum_nu : ∑ p : Fin m × Fin m, (ν p).val =
      ∑ i : Fin m,
        ((∑ p : Fin m × Fin m,
          (Finsupp.single (Sum.inl p.1) (ν p).val + Finsupp.single (Sum.inr p.2) (ν p).val)) :
            (Fin m ⊕ Fin m) →₀ ℕ) (Sum.inl i) := by
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  exact hsum_nu.trans hsum_eq

end PowerSeriesCauchy

end CayleyGraphsSecondEigenvalue.CauchyFrobenius
