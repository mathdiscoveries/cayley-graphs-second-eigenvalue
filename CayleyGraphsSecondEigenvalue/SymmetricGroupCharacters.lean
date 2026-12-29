/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/
module

public import CayleyGraphsSecondEigenvalue.CayleySpectrum
public import CayleyGraphsSecondEigenvalue.CauchyFrobenius
public import CayleyGraphsSecondEigenvalue.Spectrum
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Frobenius Character Theory of `S_n`: Irreducibles, Hook Length Formula, and Murnaghan–Nakayama

This module gives a self-contained pure-kernel Lean 4 proof of the character theory of the
symmetric group `Equiv.Perm (Fin n)` via Frobenius's symmetric-polynomial / Vandermonde method:

1. **Permutation characters & power-sum polynomials**: for any finite alphabet `A` and
   composition `α : A → ℕ`, the character `permChar A n α g` of `S_n` acting on ordered set
   partitions of shape `α` equals the coefficient of `X^α` in `permPowerSum A g := psumPart A ℚ g.partition`.
2. **Double counting**: `∑_{g ∈ S_n} P_g(X) P_g(Y) = n! · cauchyHomog m n`.
3. **Frobenius virtual characters**: `frobChar m n β g := [X^β](vanderRev m * permPowerSum (Fin m) g)`
   is a `ℤ`-linear combination of permutation characters, satisfies `frobChar m n β g⁻¹ = frobChar m n β g`,
   and is orthonormal across strictly decreasing `β` with sum `n + m*(m-1)/2`
   via `CauchyFrobenius.det_geomSeries_eq`.
4. **Hook length formula (`frobChar_one_eq_dim`)**: via `det_descFactorial_rev` and the
   row-by-row hook bijection `{1, ..., β_i} = {h(i,j)} ⊔ {β_i - β_r : i < r}`,
   `frobChar m n (betaVec m l) 1 = Spectrum.dim l > 0` for every valid partition `l` of `n`
   with `l.length ≤ m`.
5. **Murnaghan–Nakayama rule at `k`-cycles (`frobChar_cycle_eq_mnCycle`)**: via the
   alternating property of `vanderRev m`, for every partition `l` of `n` with `l.length ≤ m`,
   every `2 ≤ k ≤ n` and every `g ∈ S_n` with `g.cycleType = {k}`,
   `frobChar m n (betaVec m l) g = Spectrum.mnCycle l k`.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters

open scoped BigOperators
open CayleyGraphsSecondEigenvalue.CayleySpectrum
open CayleyGraphsSecondEigenvalue.CauchyFrobenius

/-! ## Part 1: Permutation representations on ordered set partitions -/

section PermRep

/-- Ordered partitions of `Fin n` indexed by `A` with fiber sizes `α : A → ℕ`. -/
def OrderedPartition (A : Type*) [DecidableEq A] (n : ℕ) (α : A → ℕ) : Type _ :=
  { f : Fin n → A // ∀ a : A, (Finset.univ.filter fun x : Fin n => f x = a).card = α a }

instance (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) (α : A → ℕ) :
    Fintype (OrderedPartition A n α) := by
  unfold OrderedPartition
  infer_instance

instance (A : Type*) [DecidableEq A] (n : ℕ) (α : A → ℕ) :
    DecidableEq (OrderedPartition A n α) := by
  unfold OrderedPartition
  infer_instance

/-- Left action of `Equiv.Perm (Fin n)` on `OrderedPartition A n α` by `g • f = f ∘ g⁻¹`. -/
instance (A : Type*) [DecidableEq A] (n : ℕ) (α : A → ℕ) :
    MulAction (Equiv.Perm (Fin n)) (OrderedPartition A n α) where
  smul g f := ⟨fun x => f.1 (g⁻¹ x), fun a => by
    rw [← f.2 a]
    refine Finset.card_bij (fun x _ => g⁻¹ x)
      (fun x hx => by simpa using hx)
      (fun _ _ _ _ h => g⁻¹.injective h)
      (fun y hy => ⟨g y, by simpa using hy, by simp⟩)⟩
  one_smul f := by apply Subtype.ext; ext x; rfl
  mul_smul g₁ g₂ f := by
    apply Subtype.ext; ext x
    change f.1 ((g₁ * g₂)⁻¹ x) = f.1 (g₂⁻¹ (g₁⁻¹ x))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Linearized permutation representation of `S_n` on `OrderedPartition A n α → ℂ`. -/
noncomputable def permRep (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) (α : A → ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (OrderedPartition A n α → ℂ) where
  toFun g :=
    { toFun := fun v f => v (g⁻¹ • f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext v f; simp
  map_mul' g₁ g₂ := by ext v f; simp [mul_inv_rev, mul_smul]

/-- Number of ordered partitions of shape `α` fixed by `g : Equiv.Perm (Fin n)`. -/
def permChar (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) (α : A → ℕ)
    (g : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun f : OrderedPartition A n α => g • f = f).card

/-- The character of `permRep` is the fixed-point count `permChar`. -/
theorem permRep_character (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) (α : A → ℕ)
    (g : Equiv.Perm (Fin n)) :
    (permRep A n α).character g = (permChar A n α g : ℂ) := by
  let b := Pi.basisFun ℂ (OrderedPartition A n α)
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ f : OrderedPartition A n α,
      b.repr ((permRep A n α g) (b f)) f = if g • f = f then (1 : ℂ) else 0 := by
    intro f
    rw [Pi.basisFun_repr, Pi.basisFun_apply]
    change Pi.single (M := fun _ : OrderedPartition A n α => ℂ) f (1 : ℂ) (g⁻¹ • f) =
      if g • f = f then 1 else 0
    rw [Pi.single_apply]
    have hiff : g⁻¹ • f = f ↔ g • f = f := by
      constructor
      · intro h; calc g • f = g • (g⁻¹ • f) := by rw [h]
          _ = f := by rw [← mul_smul, mul_inv_cancel, one_smul]
      · intro h; calc g⁻¹ • f = g⁻¹ • (g • f) := by rw [h]
          _ = f := by rw [← mul_smul, inv_mul_cancel, one_smul]
    by_cases h : g • f = f
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
  simp_rw [hterm]
  rw [Finset.sum_boole, permChar]

end PermRep

/-! ## Part 2: Power-sum polynomials and cycle-orbit decomposition -/

section PowerSum

/-- The power-sum symmetric polynomial `P_g(X) = ∏_{c ∈ g.partition.parts} p_c(X)`. -/
noncomputable def permPowerSum (A : Type*) [Fintype A] {n : ℕ} (g : Equiv.Perm (Fin n)) :
    MvPolynomial A ℚ :=
  MvPolynomial.psumPart A ℚ g.partition

/-- `permPowerSum` is invariant under taking inverses. -/
theorem permPowerSum_inv (A : Type*) [Fintype A] {n : ℕ} (g : Equiv.Perm (Fin n)) :
    permPowerSum A g⁻¹ = permPowerSum A g := by
  unfold permPowerSum
  congr 1
  ext
  simp [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_inv, Equiv.Perm.support_inv]

/-- `permPowerSum` of the identity permutation is `(∑ a, X a)^n`. -/
theorem permPowerSum_one (A : Type*) [Fintype A] (n : ℕ) :
    permPowerSum A (1 : Equiv.Perm (Fin n)) = (MvPolynomial.psum A ℚ 1) ^ n := by
  unfold permPowerSum MvPolynomial.psumPart
  simp [Equiv.Perm.parts_partition]

/-- `permPowerSum` of a `k`-cycle (`2 ≤ k ≤ n`) is `p_k · p_1^(n-k)`. -/
theorem permPowerSum_cycle (A : Type*) [Fintype A] {n k : ℕ} {g : Equiv.Perm (Fin n)}
    (hg : g.cycleType = {k}) :
    permPowerSum A g = MvPolynomial.psum A ℚ k * (MvPolynomial.psum A ℚ 1) ^ (n - k) := by
  unfold permPowerSum MvPolynomial.psumPart
  have hsupp : g.support.card = k := by
    rw [← Equiv.Perm.sum_cycleType, hg, Multiset.sum_singleton]
  rw [Equiv.Perm.parts_partition, hg, hsupp, Fintype.card_fin]
  simp

/-- The set of orbits of `g : Equiv.Perm (Fin n)` as a `Finset (Finset (Fin n))`. -/
def permOrbits {n : ℕ} (g : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  g.cycleFactorsFinset.image Equiv.Perm.support ∪
    (Finset.univ \ g.support).image (fun x => {x})

lemma mem_permOrbits_iff {n : ℕ} (g : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    B ∈ permOrbits g ↔
      (∃ c ∈ g.cycleFactorsFinset, c.support = B) ∨ (∃ x, x ∉ g.support ∧ ({x} : Finset (Fin n)) = B) := by
  simp [permOrbits]

lemma permOrbits_nonempty {n : ℕ} (g : Equiv.Perm (Fin n)) {B : Finset (Fin n)}
    (hB : B ∈ permOrbits g) : B.Nonempty := by
  rcases (mem_permOrbits_iff g B).mp hB with ⟨c, hc, rfl⟩ | ⟨x, _, rfl⟩
  · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    exact Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcyc.two_le_card_support)
  · exact Finset.singleton_nonempty x

lemma permOrbits_pairwise_disjoint {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (permOrbits g : Set (Finset (Fin n))).Pairwise Disjoint := by
  intro B₁ hB₁ B₂ hB₂ hne
  rcases (mem_permOrbits_iff g B₁).mp hB₁ with ⟨c₁, hc₁, rfl⟩ | ⟨x₁, hx₁, rfl⟩ <;>
    rcases (mem_permOrbits_iff g B₂).mp hB₂ with ⟨c₂, hc₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩
  · have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint g hc₁ hc₂ hcne
    exact Equiv.Perm.Disjoint.disjoint_support hdisj
  · rw [Finset.disjoint_singleton_right]
    intro hmem
    exact hx₂ (Equiv.Perm.mem_cycleFactorsFinset_support_le hc₁ hmem)
  · rw [Finset.disjoint_singleton_left]
    intro hmem
    exact hx₁ (Equiv.Perm.mem_cycleFactorsFinset_support_le hc₂ hmem)
  · rw [Finset.disjoint_singleton]
    intro h; exact hne (by rw [h])

/-- The unique orbit in `permOrbits g` containing `x : Fin n`. -/
def orbitOf {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  if x ∈ g.support then (g.cycleOf x).support else {x}

lemma orbitOf_mem_permOrbits {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitOf g x ∈ permOrbits g := by
  rw [mem_permOrbits_iff]
  unfold orbitOf
  by_cases hx : x ∈ g.support
  · rw [ite_eq_left hx]
    left
    refine ⟨g.cycleOf x, ?_, rfl⟩
    rw [Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff]
    exact hx
  · rw [ite_eq_right hx]
    right
    exact ⟨x, hx, rfl⟩

lemma mem_orbitOf_self {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orbitOf g x := by
  unfold orbitOf
  by_cases hx : x ∈ g.support
  · rw [ite_eq_left hx, Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
    exact Equiv.Perm.mem_support.mp hx
  · rw [ite_eq_right hx]
    exact Finset.mem_singleton_self x

lemma orbitOf_eq_of_mem {n : ℕ} (g : Equiv.Perm (Fin n)) {B : Finset (Fin n)}
    (hB : B ∈ permOrbits g) {x : Fin n} (hx : x ∈ B) : orbitOf g x = B := by
  by_contra hne
  have hdisj := permOrbits_pairwise_disjoint g (orbitOf_mem_permOrbits g x) hB hne
  exact Finset.disjoint_left.mp hdisj (mem_orbitOf_self g x) hx

lemma fixed_iff_const_on_orbits {A : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (f : Fin n → A) :
    (∀ x : Fin n, f (g⁻¹ x) = f x) ↔
      ∀ B ∈ permOrbits g, ∀ x ∈ B, ∀ y ∈ B, f x = f y := by
  have hfwd_step : (∀ x, f (g⁻¹ x) = f x) ↔ (∀ x, f (g x) = f x) := by
    constructor
    · intro h x; simpa using (h (g x)).symm
    · intro h x; simpa using (h (g⁻¹ x)).symm
  rw [hfwd_step]
  constructor
  · intro hf B hB x hx y hy
    rcases (mem_permOrbits_iff g B).mp hB with ⟨c, hc, rfl⟩ | ⟨z, _, rfl⟩
    · have hc_mem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      have hsame : c.SameCycle x y := hc_mem.1.sameCycle (Equiv.Perm.mem_support.mp hx)
        (Equiv.Perm.mem_support.mp hy)
      obtain ⟨k, rfl⟩ := hsame
      -- Prove `f ((c ^ k) x) = f x` using `c = g` on `c.support`
      have hc_eq_g : ∀ z ∈ c.support, c z = g z := fun z hz => hc_mem.2 z hz
      have hpow_mem : ∀ (k : ℤ) (z : Fin n), z ∈ c.support → (c ^ k) z ∈ c.support := by
        intro k z hz
        rw [Equiv.Perm.mem_support] at hz ⊢
        intro hcz
        apply hz
        have hcomm : c ((c ^ k) z) = (c ^ k) (c z) := by
          change (c * c ^ k) z = (c ^ k * c) z
          rw [← zpow_one_add, ← zpow_add_one, add_comm]
        rw [hcz] at hcomm
        exact (c ^ k).injective hcomm.symm
      have hpow_eq : ∀ (k : ℤ) (z : Fin n), z ∈ c.support → (c ^ k) z = (g ^ k) z := by
        intro k
        refine Int.induction_on k (by intro z _; simp) ?_ ?_
        · intro m ih z hz
          rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have hcz_mem : c z ∈ c.support := by simpa using hpow_mem 1 z hz
          rw [ih (c z) hcz_mem, hc_eq_g z hz]
        · intro m ih z hz
          have hmem' : (c ^ (-(m : ℤ) - 1)) z ∈ c.support := hpow_mem _ z hz
          have hstep := hc_eq_g _ hmem'
          have hc1 : c ((c ^ (-(m : ℤ) - 1)) z) = (c ^ (-(m : ℤ))) z := by
            change (c * c ^ (-(m : ℤ) - 1)) z = _
            rw [← zpow_one_add]; congr 2; ring
          rw [hc1, ih z hz] at hstep
          have hg1 : g ((g ^ (-(m : ℤ) - 1)) z) = (g ^ (-(m : ℤ))) z := by
            change (g * g ^ (-(m : ℤ) - 1)) z = _
            rw [← zpow_one_add]; congr 2; ring
          exact g.injective (hstep.symm.trans hg1.symm)
      rw [hpow_eq k x hx]
      have hf_zpow : ∀ (k : ℤ) (z : Fin n), f ((g ^ k) z) = f z := by
        intro k
        refine Int.induction_on k (by intro z; simp) ?_ ?_
        · intro m ih z
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih (g z), hf z]
        · intro m ih z
          have h1 : g ((g ^ (-(m : ℤ) - 1)) z) = (g ^ (-(m : ℤ))) z := by
            change (g * g ^ (-(m : ℤ) - 1)) z = _
            rw [← zpow_one_add]; congr 2; ring
          rw [← hf ((g ^ (-(m : ℤ) - 1)) z), h1, ih z]
      exact (hf_zpow k x).symm
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  · intro hconst x
    by_cases hx : x ∈ g.support
    · have hB := orbitOf_mem_permOrbits g x
      have hxB := mem_orbitOf_self g x
      have hgxB : g x ∈ orbitOf g x := by
        unfold orbitOf
        rw [ite_eq_left hx, Equiv.Perm.mem_support]
        have h1 : g.cycleOf x (g x) = g (g x) := by
          have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
            (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx)).2
          apply this
          rw [Equiv.Perm.mem_support]
          have hgx_eq : g.cycleOf x x = g x := Equiv.Perm.cycleOf_apply_self g x
          rw [← hgx_eq]
          intro hfix
          have hfix' : g.cycleOf x x = x := (g.cycleOf x).injective hfix
          rw [hgx_eq] at hfix'
          exact Equiv.Perm.mem_support.mp hx hfix'
        rw [h1]
        intro hfix
        exact Equiv.Perm.mem_support.mp hx (g.injective hfix)
      exact hconst _ hB (g x) hgxB x hxB
    · have hfix : g x = x := Equiv.Perm.notMem_support.mp hx
      rw [hfix]

lemma permOrbits_map_card {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (permOrbits g).val.map Finset.card = g.partition.parts := by
  unfold permOrbits
  have hdisj : Disjoint (g.cycleFactorsFinset.image Equiv.Perm.support)
      ((Finset.univ \ g.support).image (fun x => {x})) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨x, _, hx⟩ := h2
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    have hcard1 : c.support.card = 1 := by rw [← hx, Finset.card_singleton]
    omega
  rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add,
    Equiv.Perm.parts_partition]
  congr 1
  · have hinj : Set.InjOn Equiv.Perm.support (g.cycleFactorsFinset : Set (Equiv.Perm (Fin n))) := by
      intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      have hd := Equiv.Perm.Disjoint.disjoint_support
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint g hc₁ hc₂ hne)
      rw [heq] at hd
      have hne_supp : c₂.support.Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.two_le_card_support)
      obtain ⟨x, hx⟩ := hne_supp
      exact Finset.disjoint_left.mp hd hx hx
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    rfl
  · have hinj : Set.InjOn (fun x : Fin n => ({x} : Finset (Fin n)))
        ((Finset.univ \ g.support : Finset (Fin n)) : Set (Fin n)) :=
      fun _ _ _ _ h => Finset.singleton_injective h
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    have hconst : (Finset.card ∘ fun x : Fin n => ({x} : Finset (Fin n))) = fun _ => 1 := by
      ext x; simp
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ]

lemma permPowerSum_eq_prod_orbits (A : Type*) [Fintype A] {n : ℕ} (g : Equiv.Perm (Fin n)) :
    permPowerSum A g = ∏ B ∈ permOrbits g, ∑ a : A, (MvPolynomial.X a : MvPolynomial A ℚ) ^ B.card := by
  unfold permPowerSum MvPolynomial.psumPart
  rw [← permOrbits_map_card g, Multiset.map_map]
  rfl

/-- The coefficient of `X^α` in `permPowerSum A g` equals the fixed-point count `permChar A n α g`. -/
theorem coeff_permPowerSum (A : Type*) [Fintype A] [DecidableEq A] {n : ℕ}
    (α : A → ℕ) (g : Equiv.Perm (Fin n)) :
    (permPowerSum A g).coeff (Finsupp.equivFunOnFinite.symm α) =
      (permChar A n α g : ℚ) := by
  classical
  rw [permPowerSum_eq_prod_orbits]
  -- Expand the product of sums using `Finset.prod_univ_sum` on `permOrbits g`
  have hprod_sum : (∏ B ∈ permOrbits g, ∑ a : A, (MvPolynomial.X a : MvPolynomial A ℚ) ^ B.card) =
      ∑ φ : (permOrbits g) → A,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun a : A =>
            ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card) (1 : ℚ) := by
    rw [← Finset.prod_coe_sort (permOrbits g)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have h1 : ∀ B : permOrbits g,
        (MvPolynomial.X (φ B) : MvPolynomial A ℚ) ^ B.1.card =
        MvPolynomial.monomial (Finsupp.single (φ B) B.1.card) (1 : ℚ) := fun B =>
      MvPolynomial.X_pow_eq_monomial
    simp_rw [h1, prod_monomial, Finset.prod_const_one]
    refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℚ)) ?_
    ext a
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    change (∑ B : permOrbits g, if φ B = a then B.1.card else 0) =
      ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card
    rw [Finset.sum_filter]
  rw [hprod_sum, MvPolynomial.coeff_sum]
  have hcoeff : ∀ φ : (permOrbits g) → A,
      (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a : A =>
          ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card) (1 : ℚ)).coeff
        (Finsupp.equivFunOnFinite.symm α) =
      if (∀ a : A, ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card = α a)
      then 1 else 0 := by
    intro φ
    rw [MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.equivFunOnFinite.symm fun a : A =>
          ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card) =
        Finsupp.equivFunOnFinite.symm α ↔
        ∀ a : A, ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card = α a := by
      rw [Equiv.apply_eq_iff_eq, funext_iff]
    by_cases h : ∀ a : A, ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card = α a
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
  simp_rw [hcoeff, Finset.sum_boole]
  congr 1
  unfold permChar
  -- Bijection between `φ : permOrbits g → A` with orbit-size sums `α` and `g`-fixed `OrderedPartition A n α`
  have hcard_fiber : ∀ (φ : (permOrbits g) → A) (a : A),
      (Finset.univ.filter fun x : Fin n => φ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ = a).card =
      ∑ B ∈ Finset.univ.filter (fun B : permOrbits g => φ B = a), B.1.card := by
    intro φ a
    have hbiUnion : (Finset.univ.filter fun x : Fin n =>
          φ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ = a) =
        (Finset.univ.filter (fun B : permOrbits g => φ B = a)).biUnion (fun B => B.1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩, h, mem_orbitOf_self g x⟩
      · rintro ⟨B, hB, hxB⟩
        have heq : (⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ : permOrbits g) = B :=
          Subtype.ext (orbitOf_eq_of_mem g B.2 hxB)
        rwa [heq]
    rw [hbiUnion, Finset.card_biUnion]
    intro B₁ _ B₂ _ hne
    exact permOrbits_pairwise_disjoint g B₁.2 B₂.2 (fun h => hne (Subtype.ext h))
  refine Finset.card_bij
    (fun φ hφ => (⟨fun x => φ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩,
      fun a => by rw [hcard_fiber φ a]; exact (Finset.mem_filter.mp hφ).2 a⟩ : OrderedPartition A n α))
    ?_ ?_ ?_
  · intro φ hφ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    ext x
    change φ ⟨orbitOf g (g⁻¹ x), orbitOf_mem_permOrbits g (g⁻¹ x)⟩ =
      φ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩
    have hconst : ∀ B ∈ permOrbits g, ∀ y ∈ B, ∀ z ∈ B,
        φ ⟨orbitOf g y, orbitOf_mem_permOrbits g y⟩ =
          φ ⟨orbitOf g z, orbitOf_mem_permOrbits g z⟩ := by
      intro B hB y hy z hz
      have h1 : (⟨orbitOf g y, orbitOf_mem_permOrbits g y⟩ : permOrbits g) = ⟨B, hB⟩ :=
        Subtype.ext (orbitOf_eq_of_mem g hB hy)
      have h2 : (⟨orbitOf g z, orbitOf_mem_permOrbits g z⟩ : permOrbits g) = ⟨B, hB⟩ :=
        Subtype.ext (orbitOf_eq_of_mem g hB hz)
      rw [h1, h2]
    exact (fixed_iff_const_on_orbits g _).mpr hconst x
  · intro φ₁ _ φ₂ _ heq
    funext ⟨B, hB⟩
    obtain ⟨x, hx⟩ := permOrbits_nonempty g hB
    have hx_eq : φ₁ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ =
        φ₂ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ :=
      congr_fun (congr_arg Subtype.val heq) x
    have hBx : (⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ : permOrbits g) = ⟨B, hB⟩ :=
      Subtype.ext (orbitOf_eq_of_mem g hB hx)
    rwa [hBx] at hx_eq
  · intro f hf
    have hfix : ∀ x, f.1 (g⁻¹ x) = f.1 x := fun x => congr_fun (congr_arg Subtype.val (Finset.mem_filter.mp hf).2) x
    have hconst := (fixed_iff_const_on_orbits g f.1).mp hfix
    let φ : (permOrbits g) → A := fun B => f.1 (permOrbits_nonempty g B.2).choose
    have hφ_apply : ∀ x : Fin n, φ ⟨orbitOf g x, orbitOf_mem_permOrbits g x⟩ = f.1 x := by
      intro x
      exact hconst (orbitOf g x) (orbitOf_mem_permOrbits g x) _
        (permOrbits_nonempty g (orbitOf_mem_permOrbits g x)).choose_spec x (mem_orbitOf_self g x)
    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩
    · rw [← hcard_fiber φ a]
      simp_rw [hφ_apply]
      exact f.2 a
    · apply Subtype.ext
      ext x
      exact hφ_apply x

end PowerSum

/-! ## Part 3: Double counting and the Cauchy homogeneous identity -/

section DoubleCounting

/-- Double-counting orbit-stabilizer identity: for any composition `α : A → ℕ` summing to `n`,
`∑_{g ∈ S_n} permChar A n α g = n!`. -/
theorem sum_permChar_eq_factorial (A : Type*) [Fintype A] [DecidableEq A] {n : ℕ}
    (α : A → ℕ) (hα : ∑ a : A, α a = n) :
    ∑ g : Equiv.Perm (Fin n), permChar A n α g = n.factorial := by
  classical
  -- Construct one witness `f₀ : OrderedPartition A n α` using an equivalence `Fin n ≃ Σ a, Fin (α a)`
  have hcard_sig : Fintype.card (Σ a : A, Fin (α a)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using hα
  let e₀ : Fin n ≃ Σ a : A, Fin (α a) := (Fintype.equivOfCardEq hcard_sig).symm
  let f₀ : OrderedPartition A n α :=
    ⟨fun x => (e₀ x).1, fun a => by
      have hcard : (Finset.univ.filter fun x : Fin n => (e₀ x).1 = a).card =
          Fintype.card (Fin (α a)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun x hx => cast (congrArg (fun b => Fin (α b)) (Finset.mem_filter.mp hx).2) (e₀ x).2)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ heq => by
            apply e₀.injective
            have h1 : (e₀ x₁).1 = a := (Finset.mem_filter.mp hx₁).2
            have h2 : (e₀ x₂).1 = a := (Finset.mem_filter.mp hx₂).2
            refine Sigma.ext (h1.trans h2.symm) ?_
            have hcast : ∀ {a₁ a₂ : A} (p : a₁ = a) (q : a₂ = a) (u : Fin (α a₁)) (v : Fin (α a₂)),
                cast (congrArg (fun b => Fin (α b)) p) u =
                  cast (congrArg (fun b => Fin (α b)) q) v → HEq u v := by
              rintro a₁ a₂ rfl rfl u v h; exact heq_of_eq h
            exact hcast h1 h2 (e₀ x₁).2 (e₀ x₂).2 heq)
          (fun y _ => ⟨e₀.symm ⟨a, y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
            have hcast : ∀ {p : Σ b : A, Fin (α b)} (hp : p.1 = a) (hpeq : p = ⟨a, y⟩),
                cast (congrArg (fun b => Fin (α b)) hp) p.2 = y := by
              rintro _ _ rfl; rfl
            exact hcast (by simp) (e₀.apply_symm_apply ⟨a, y⟩)⟩)
      simpa using hcard⟩
  -- Every `f : OrderedPartition A n α` lies in the `S_n`-orbit of `f₀`
  have htrans : ∀ f : OrderedPartition A n α, ∃ τ : Equiv.Perm (Fin n), τ • f₀ = f := by
    intro f
    have hfib : ∀ a : A,
        Fintype.card {x : Fin n // f.1 x = a} = Fintype.card {x : Fin n // f₀.1 x = a} := by
      intro a
      rw [Fintype.card_subtype, Fintype.card_subtype, f.2 a, f₀.2 a]
    let eFib : ∀ a : A, {x : Fin n // f.1 x = a} ≃ {x : Fin n // f₀.1 x = a} :=
      fun a => Fintype.equivOfCardEq (hfib a)
    let τ_inv : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv f.1).symm.trans
        ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv f₀.1))
    refine ⟨τ_inv⁻¹, ?_⟩
    apply Subtype.ext
    ext x
    change f₀.1 (τ_inv x) = f.1 x
    have hx : τ_inv x = (eFib (f.1 x) ⟨x, rfl⟩).1 := rfl
    rw [hx]
    exact (eFib (f.1 x) ⟨x, rfl⟩).2
  -- Swap sums: `∑ g, #{f | g • f = f} = ∑ f, #{g | g • f = f}`
  have hswap : ∑ g : Equiv.Perm (Fin n), permChar A n α g =
      ∑ f : OrderedPartition A n α,
        (Finset.univ.filter fun g : Equiv.Perm (Fin n) => g • f = f).card := by
    simp only [permChar, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  -- Each stabilizer has the same cardinality as the fiber `{σ | σ • f₀ = f}`
  have hstab_eq_fiber : ∀ f : OrderedPartition A n α,
      (Finset.univ.filter fun g : Equiv.Perm (Fin n) => g • f = f).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ • f₀ = f).card := by
    intro f
    obtain ⟨τ, hτ⟩ := htrans f
    refine Finset.card_bij (fun g _ => g * τ)
      (fun g hg => by
        rw [Finset.mem_filter] at hg ⊢
        exact ⟨Finset.mem_univ _, by rw [mul_smul, hτ, hg.2]⟩)
      (fun g₁ _ g₂ _ h => mul_right_cancel h)
      (fun σ hσ => ⟨σ * τ⁻¹, by
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        calc (σ * τ⁻¹) • f = σ • (τ⁻¹ • (τ • f₀)) := by rw [mul_smul, ← hτ]
          _ = σ • f₀ := by rw [inv_smul_smul]
          _ = f := hσ.2, by group⟩)
  simp_rw [hstab_eq_fiber]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ • f₀)
    (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Sum of `permPowerSum A g` over all `g ∈ S_n` equals `n!` times the sum of all degree-`n`
monomials in `MvPolynomial A ℚ`. -/
theorem sum_permPowerSum_eq (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) :
    ∑ g : Equiv.Perm (Fin n), permPowerSum A g =
      (n.factorial : ℚ) •
        ∑ ν ∈ Finset.univ.filter (fun ν : A → Fin (n + 1) => ∑ a : A, (ν a).val = n),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => (ν a).val) (1 : ℚ) := by
  ext d
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, smul_eq_mul]
  let α : A → ℕ := fun a => d a
  have hd_eq : d = Finsupp.equivFunOnFinite.symm α := by ext a; simp [α]
  conv_lhs => rw [hd_eq]
  simp_rw [coeff_permPowerSum]
  by_cases hsum : ∑ a : A, α a = n
  · rw [← Nat.cast_sum, sum_permChar_eq_factorial A α hsum]
    have hle : ∀ a : A, α a ≤ n := fun a =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hsum.le
    let ν₀ : A → Fin (n + 1) := fun a => ⟨α a, Nat.lt_succ_of_le (hle a)⟩
    have hν₀_mem : ν₀ ∈ Finset.univ.filter (fun ν : A → Fin (n + 1) => ∑ a : A, (ν a).val = n) := by
      simp [ν₀, hsum]
    rw [Finset.sum_eq_single ν₀]
    · have hEq : Finsupp.equivFunOnFinite.symm (fun a => (ν₀ a).val) = d := by
        ext a; simp [ν₀, α]
      rw [hEq, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
    · intro ν _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hEq
      apply hne
      funext a
      apply Fin.ext
      have := congr_arg (fun f => f a) hEq
      simpa [ν₀, α] using this
    · intro hnot; exact absurd hν₀_mem hnot
  · have hzero : ∀ g : Equiv.Perm (Fin n), permChar A n α g = 0 := by
      intro g
      rw [permChar, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      exfalso
      apply hsum
      have h1 : ∑ a : A, (Finset.univ.filter fun x : Fin n => f.1 x = a).card = n := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := f.1) (fun _ _ => Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      simp_rw [f.2] at h1
      exact h1
    simp_rw [hzero, Nat.cast_zero, Finset.sum_const_zero]
    symm
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro ν hν
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro hEq
    apply hsum
    have hνsum := (Finset.mem_filter.mp hν).2
    rw [← hνsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congr_arg (fun f => f a) hEq
    simpa [α] using this.symm

/-- **Cauchy-type sum of power-sum products over `S_n`**:
`∑_{g ∈ S_n} P_g(X) P_g(Y) = n! · cauchyHomog m n`. -/
theorem sum_permPowerSum_mul (m n : ℕ) :
    ∑ g : Equiv.Perm (Fin n),
      MvPolynomial.rename Sum.inl (permPowerSum (Fin m) g) *
        MvPolynomial.rename Sum.inr (permPowerSum (Fin m) g) =
      (n.factorial : ℚ) • cauchyHomog m n := by
  let Φ : MvPolynomial (Fin m × Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin m ⊕ Fin m) ℚ :=
    MvPolynomial.aeval fun p : Fin m × Fin m =>
      (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
        MvPolynomial (Fin m ⊕ Fin m) ℚ)
  have hΦ_psum : ∀ c : ℕ,
      Φ (MvPolynomial.psum (Fin m × Fin m) ℚ c) =
        MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin m) ℚ c) *
          MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin m) ℚ c) := by
    intro c
    simp only [MvPolynomial.psum, map_sum, map_pow, Φ, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, Fintype.sum_prod_type, mul_pow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hΦ_perm : ∀ g : Equiv.Perm (Fin n),
      Φ (permPowerSum (Fin m × Fin m) g) =
        MvPolynomial.rename Sum.inl (permPowerSum (Fin m) g) *
          MvPolynomial.rename Sum.inr (permPowerSum (Fin m) g) := by
    intro g
    unfold permPowerSum MvPolynomial.psumPart
    rw [map_multiset_prod, map_multiset_prod, map_multiset_prod, ← Multiset.prod_map_mul]
    simp only [Multiset.map_map, Function.comp_def]
    congr 1
    exact Multiset.map_congr rfl fun c _ => hΦ_psum c
  have h1 := congr_arg Φ (sum_permPowerSum_eq (Fin m × Fin m) n)
  rw [map_sum, map_smul, map_sum] at h1
  simp_rw [hΦ_perm] at h1
  rw [h1]
  congr 1
  unfold cauchyHomog
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul, Finsupp.prod]
  have hsupp_sub : (Finsupp.equivFunOnFinite.symm fun p : Fin m × Fin m => (ν p).val).support ⊆
      Finset.univ := Finset.subset_univ _
  rw [Finset.prod_subset hsupp_sub (fun p _ hp => by
    have : (Finsupp.equivFunOnFinite.symm fun q : Fin m × Fin m => (ν q).val) p = 0 :=
      Finsupp.notMem_support_iff.mp hp
    simp [this])]
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [Φ]

end DoubleCounting

/-! ## Part 4: Frobenius virtual characters and orthonormality -/

section FrobeniusCharacters

/-- The Frobenius class function `χ^β(g) = [X^β](Δ_m(X) · P_g(X))`. -/
noncomputable def frobChar (m n : ℕ) (β : Fin m → ℕ) (g : Equiv.Perm (Fin n)) : ℚ :=
  (vanderRev m * permPowerSum (Fin m) g).coeff (Finsupp.equivFunOnFinite.symm β)

/-- `frobChar` is invariant under inversion (`g⁻¹` has the same cycle type as `g`). -/
theorem frobChar_inv (m n : ℕ) (β : Fin m → ℕ) (g : Equiv.Perm (Fin n)) :
    frobChar m n β g⁻¹ = frobChar m n β g := by
  unfold frobChar
  rw [permPowerSum_inv]

/-- Explicit `ℤ`-linear expansion of `frobChar` in terms of permutation characters `permChar`. -/
theorem frobChar_eq_sum_permChar (m n : ℕ) (β : Fin m → ℕ) (g : Equiv.Perm (Fin n)) :
    frobChar m n β g = ∑ π : Equiv.Perm (Fin m),
      if ∀ i : Fin m, m - 1 - (π i).val ≤ β i then
        ((Equiv.Perm.sign π : ℤ) : ℚ) *
          (permChar (Fin m) n (fun i => β i - (m - 1 - (π i).val)) g : ℚ)
      else 0 := by
  unfold frobChar
  rw [vanderRev_eq_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Algebra.smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_monomial_mul']
  have hle_iff : (Finsupp.equivFunOnFinite.symm fun i : Fin m => m - 1 - (π i).val) ≤
      Finsupp.equivFunOnFinite.symm β ↔ ∀ i : Fin m, m - 1 - (π i).val ≤ β i := by
    constructor
    · intro h i; simpa using h i
    · intro h i; simpa using h i
  by_cases h : ∀ i : Fin m, m - 1 - (π i).val ≤ β i
  · rw [ite_eq_left (hle_iff.mpr h), ite_eq_left h, one_mul]
    congr 1
    have hsub : Finsupp.equivFunOnFinite.symm β -
        Finsupp.equivFunOnFinite.symm (fun i : Fin m => m - 1 - (π i).val) =
        Finsupp.equivFunOnFinite.symm (fun i => β i - (m - 1 - (π i).val)) := by
      ext i; simp
    rw [hsub, coeff_permPowerSum]
  · rw [ite_eq_right (fun hc => h (hle_iff.mp hc)), ite_eq_right h, mul_zero]

/-- `frobChar m n β` (cast to `ℂ`) is a virtual character of `Equiv.Perm (Fin n)`. -/
theorem frobChar_isVirtualCharacter {n : ℕ} (B : GroupAlgebraBlocks ℂ (Equiv.Perm (Fin n)))
    (m : ℕ) (β : Fin m → ℕ) :
    B.IsVirtualCharacter (fun g => (frobChar m n β g : ℂ)) := by
  have heq : (fun g => (frobChar m n β g : ℂ)) =
      fun g => ∑ π : Equiv.Perm (Fin m),
        ((if ∀ i : Fin m, m - 1 - (π i).val ≤ β i then (Equiv.Perm.sign π : ℤ) else 0 : ℤ) : ℂ) *
          (permRep (Fin m) n (fun i => β i - (m - 1 - (π i).val))).character g := by
    ext g
    rw [frobChar_eq_sum_permChar, Rat.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [permRep_character]
    by_cases h : ∀ i : Fin m, m - 1 - (π i).val ≤ β i
    · rw [ite_eq_left h, ite_eq_left h]; push_cast; rfl
    · rw [ite_eq_right h, ite_eq_right h]; simp
  rw [heq]
  exact B.isVirtualCharacter_sum_zsmul Finset.univ _ _ fun π _ =>
    B.isVirtualCharacter_of_rep (permRep (Fin m) n _)

/-- Left-variable degree of `vanderRev m` is `∑ i : Fin m, (m - 1 - i.val)`. -/
lemma coeff_rename_vanderRev_deg {m : ℕ} (d : (Fin m ⊕ Fin m) →₀ ℕ)
    (h : (MvPolynomial.rename Sum.inl (vanderRev m) * MvPolynomial.rename Sum.inr (vanderRev m)).coeff d ≠ 0) :
    ∑ i : Fin m, d (Sum.inl i) = ∑ i : Fin m, (m - 1 - i.val) := by
  have hexp : MvPolynomial.rename Sum.inl (vanderRev m) * MvPolynomial.rename Sum.inr (vanderRev m) =
      ∑ π₁ : Equiv.Perm (Fin m), ∑ π₂ : Equiv.Perm (Fin m),
        (((Equiv.Perm.sign π₁ : ℤ) : ℚ) * ((Equiv.Perm.sign π₂ : ℤ) : ℚ)) •
          MvPolynomial.monomial
            (pairFinsupp (fun i => m - 1 - (π₁ i).val) (fun j => m - 1 - (π₂ j).val)) (1 : ℚ) := by
    rw [vanderRev_eq_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    simp only [map_smul, MvPolynomial.rename_monomial, smul_mul_assoc, mul_smul_comm,
      MvPolynomial.monomial_mul_monomial, mul_one, smul_smul]
    congr 1
    · ring
    · refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℚ)) ?_
      ext x
      rcases x with i | j
      · simp only [Finsupp.add_apply, pairFinsupp_inl,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        have h0 : (Finsupp.mapDomain Sum.inr
            (Finsupp.equivFunOnFinite.symm fun j : Fin m => m - 1 - (π₂ j).val)) (Sum.inl i) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        rw [h0, add_zero]; rfl
      · simp only [Finsupp.add_apply, pairFinsupp_inr,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        have h0 : (Finsupp.mapDomain Sum.inl
            (Finsupp.equivFunOnFinite.symm fun i : Fin m => m - 1 - (π₁ i).val)) (Sum.inr j) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        rw [h0, zero_add]; rfl
  rw [hexp, MvPolynomial.coeff_sum] at h
  have hex := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨π₁, _, h1⟩ := hex
  rw [MvPolynomial.coeff_sum] at h1
  obtain ⟨π₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at h2
  split_ifs at h2 with hd_eq
  · rw [← hd_eq]
    simp only [pairFinsupp_inl]
    exact Fintype.sum_equiv π₁ (fun i => m - 1 - (π₁ i).val) (fun i => m - 1 - i.val) (fun _ => rfl)
  · simp at h2

/-- **Orthonormality of Frobenius characters** for strictly decreasing `β₁, β₂` of weight
`n + ∑ i, (m - 1 - i)`. -/
theorem frobChar_orthonormal {m n : ℕ} {β₁ β₂ : Fin m → ℕ}
    (h₁ : StrictAnti β₁) (h₂ : StrictAnti β₂)
    (hs₁ : ∑ i : Fin m, β₁ i = n + ∑ i : Fin m, (m - 1 - i.val)) :
    (n.factorial : ℚ)⁻¹ * ∑ g : Equiv.Perm (Fin n), frobChar m n β₁ g * frobChar m n β₂ g =
      if β₁ = β₂ then 1 else 0 := by
  let Vxy : MvPolynomial (Fin m ⊕ Fin m) ℚ :=
    MvPolynomial.rename Sum.inl (vanderRev m) * MvPolynomial.rename Sum.inr (vanderRev m)
  have hLHS : MvPowerSeries.coeff (pairFinsupp β₁ β₂)
      ((∏ i : Fin m, ∏ j : Fin m, geomSeries m i j) * (Vxy : MvPowerSeries (Fin m ⊕ Fin m) ℚ)) =
      (cauchyHomog m n * Vxy).coeff (pairFinsupp β₁ β₂) := by
    rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_coe]
    by_cases hV : Vxy.coeff x.2 = 0
    · simp [hV]
    · have hdeg2 : ∑ i : Fin m, x.2 (Sum.inl i) = ∑ i : Fin m, (m - 1 - i.val) :=
        coeff_rename_vanderRev_deg x.2 hV
      rw [Finset.mem_antidiagonal] at hx
      have hdeg1 : ∑ i : Fin m, x.1 (Sum.inl i) = n := by
        have htot : ∑ i : Fin m, (x.1 (Sum.inl i) + x.2 (Sum.inl i)) =
            ∑ i : Fin m, β₁ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa [pairFinsupp_inl] using congr_arg (fun f => f (Sum.inl i)) hx
        rw [Finset.sum_add_distrib, hdeg2, hs₁] at htot
        omega
      rw [coeff_prod_geomSeries_eq_cauchyHomog x.1 hdeg1]
  have hDet : (cauchyHomog m n * Vxy).coeff (pairFinsupp β₁ β₂) =
      if β₁ = β₂ then 1 else 0 := by
    rw [← hLHS]
    have hVxy : (Vxy : MvPowerSeries (Fin m ⊕ Fin m) ℚ) =
        ((MvPolynomial.rename Sum.inl (vanderRev m) : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
            MvPowerSeries (Fin m ⊕ Fin m) ℚ) *
          ((MvPolynomial.rename Sum.inr (vanderRev m) : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
            MvPowerSeries (Fin m ⊕ Fin m) ℚ) :=
      MvPolynomial.coe_mul _ _
    rw [hVxy, ← det_geomSeries_eq m]
    exact coeff_det_geomSeries h₁ h₂
  -- Rewrite `cauchyHomog m n * Vxy` via `sum_permPowerSum_mul`
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcauchy : cauchyHomog m n =
      (n.factorial : ℚ)⁻¹ •
        ∑ g : Equiv.Perm (Fin n),
          MvPolynomial.rename Sum.inl (permPowerSum (Fin m) g) *
            MvPolynomial.rename Sum.inr (permPowerSum (Fin m) g) := by
    rw [sum_permPowerSum_mul, inv_smul_smul₀ hfact_ne]
  rw [← hDet, hcauchy, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have hrearr :
      (MvPolynomial.rename Sum.inl (permPowerSum (Fin m) g) *
          MvPolynomial.rename Sum.inr (permPowerSum (Fin m) g)) * Vxy =
      MvPolynomial.rename Sum.inl (vanderRev m * permPowerSum (Fin m) g) *
        MvPolynomial.rename Sum.inr (vanderRev m * permPowerSum (Fin m) g) := by
    simp only [Vxy, map_mul]
    ring
  rw [hrearr]
  -- Coefficient of `rename inl P * rename inr Q` at `pairFinsupp β₁ β₂` is `coeff β₁ P * coeff β₂ Q`
  have hprod_coeff : ∀ (P Q : MvPolynomial (Fin m) ℚ),
      (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q).coeff (pairFinsupp β₁ β₂) =
      P.coeff (Finsupp.equivFunOnFinite.symm β₁) * Q.coeff (Finsupp.equivFunOnFinite.symm β₂) := by
    intro P Q
    rw [MvPolynomial.coeff_mul]
    let d₁ : (Fin m ⊕ Fin m) →₀ ℕ := Finsupp.mapDomain Sum.inl (Finsupp.equivFunOnFinite.symm β₁)
    let d₂ : (Fin m ⊕ Fin m) →₀ ℕ := Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm β₂)
    have hsum_d : d₁ + d₂ = pairFinsupp β₁ β₂ := by
      ext x
      rcases x with i | j
      · have h0 : d₂ (Sum.inl i) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        simp only [Finsupp.add_apply, h0, add_zero, pairFinsupp_inl, d₁,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        rfl
      · have h0 : d₁ (Sum.inr j) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        simp only [Finsupp.add_apply, h0, zero_add, pairFinsupp_inr, d₂,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        rfl
    rw [Finset.sum_eq_single (d₁, d₂)]
    · rw [MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective,
        MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective]
    · rintro ⟨x₁, x₂⟩ hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : ∃ a, Finsupp.mapDomain Sum.inl a = x₁
      · obtain ⟨a, rfl⟩ := h1
        by_cases h2 : ∃ b, Finsupp.mapDomain Sum.inr b = x₂
        · obtain ⟨b, rfl⟩ := h2
          exfalso
          apply hne
          have ha : a = Finsupp.equivFunOnFinite.symm β₁ := by
            ext i
            have := congr_arg (fun f => f (Sum.inl i)) hx
            have h0 : Finsupp.mapDomain Sum.inr b (Sum.inl i) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            simp only [Finsupp.add_apply, h0, add_zero, pairFinsupp_inl,
              Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at this
            exact this
          have hb : b = Finsupp.equivFunOnFinite.symm β₂ := by
            ext j
            have := congr_arg (fun f => f (Sum.inr j)) hx
            have h0 : Finsupp.mapDomain Sum.inl a (Sum.inr j) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            simp only [Finsupp.add_apply, h0, zero_add, pairFinsupp_inr,
              Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at this
            exact this
          rw [ha, hb]
        · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun b hb => absurd ⟨b, hb⟩ h2), mul_zero]
      · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun a ha => absurd ⟨a, ha⟩ h1), zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum_d) hnot
  exact (hprod_coeff _ _).symm

end FrobeniusCharacters

/-! ## Part 5: Partitions, Hook Length Formula, and Murnaghan–Nakayama at `k`-cycles -/

section HookAndMN

/-- Validity predicate for a partition `l` of `n` (matches `Spectrum.parts_valid`). -/
def IsPartition (n : ℕ) (l : List ℕ) : Prop :=
  l.sum = n ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≥ ·)

/-- Padded beta-vector `β_i = l_i + (m - 1 - i)` of length `m ≥ l.length`. -/
def betaVec (m : ℕ) (l : List ℕ) (i : Fin m) : ℕ :=
  l.getD i.val 0 + (m - 1 - i.val)

lemma IsPartition.length_le {n : ℕ} {l : List ℕ} (hl : IsPartition n l) : l.length ≤ n := by
  have hle : ∀ (L : List ℕ), (∀ x ∈ L, 0 < x) → L.length ≤ L.sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      have ha : 0 < a := h a List.mem_cons_self
      have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [List.length_cons, List.sum_cons]; omega
  rw [← hl.1]
  exact hle l hl.2.1

lemma IsPartition.getD_antitone {n : ℕ} {l : List ℕ} (hl : IsPartition n l)
    {i j : ℕ} (hij : i ≤ j) : l.getD j 0 ≤ l.getD i 0 := by
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact List.pairwise_iff_getElem.mp hl.2.2 i j hi hj hlt
    · exact le_rfl
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    exact Nat.zero_le _

lemma betaVec_strictAnti {n m : ℕ} {l : List ℕ} (hl : IsPartition n l) :
    StrictAnti (betaVec m l) := by
  intro i j hij
  unfold betaVec
  have h1 := hl.getD_antitone (le_of_lt hij)
  have h2 : m - 1 - j.val < m - 1 - i.val := by
    have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega
  omega

lemma betaVec_sum {n m : ℕ} {l : List ℕ} (hl : IsPartition n l) (hm : l.length ≤ m) :
    ∑ i : Fin m, betaVec m l i = n + ∑ i : Fin m, (m - 1 - i.val) := by
  unfold betaVec
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0) m]
  have hsum : ∀ (L : List ℕ) (k : ℕ), L.length ≤ k →
      ∑ i ∈ Finset.range k, L.getD i 0 = L.sum := by
    intro L
    induction L with
    | nil => intro k _; simp
    | cons a t ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k' =>
        rw [Finset.sum_range_succ', List.sum_cons, add_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        congr 1
        exact ih k' (by simpa using hk)
  rw [hsum l m hm, hl.1]

lemma betaVec_injective {n m : ℕ} {l₁ l₂ : List ℕ} (h₁ : IsPartition n l₁) (h₂ : IsPartition n l₂)
    (hm₁ : l₁.length ≤ m) (hm₂ : l₂.length ≤ m) (heq : betaVec m l₁ = betaVec m l₂) :
    l₁ = l₂ := by
  have hgetD : ∀ i : ℕ, l₁.getD i 0 = l₂.getD i 0 := by
    intro i
    by_cases hi : i < m
    · have h := congr_fun heq ⟨i, hi⟩
      dsimp only [betaVec] at h
      omega
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hlen : l₁.length = l₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hgetD l₁.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at h1
      have hpos := h₂.2.1 _ (List.getElem_mem hlt)
      omega
    · have h1 := hgetD l₂.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hgt] at h1
      have hpos := h₁.2.1 _ (List.getElem_mem hgt)
      omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hgetD i
  rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h

/-- **Frobenius degree formula** at `g = 1`:
`frobChar m n β 1 * ∏ β_i! = n! * ∏_{i < j} (β_i - β_j)`. -/
theorem frobChar_one_mul_fact {m n : ℕ} (β : Fin m → ℕ)
    (hsum : ∑ i : Fin m, β i = n + ∑ i : Fin m, (m - 1 - i.val)) :
    frobChar m n β 1 * (∏ i : Fin m, ((β i).factorial : ℚ)) =
      (n.factorial : ℚ) *
        ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), ((β i : ℚ) - (β j : ℚ)) := by
  -- Evaluate `permChar (Fin m) n α 1` via `Nat.multinomial`
  have hperm1 : ∀ α : Fin m → ℕ, ∑ i : Fin m, α i = n →
      (permChar (Fin m) n α 1 : ℚ) * (∏ i : Fin m, ((α i).factorial : ℚ)) = (n.factorial : ℚ) := by
    intro α hα
    -- `permChar (Fin m) n α 1 = coeff α ((∑ i, X i)^n) = Nat.multinomial Finset.univ α`
    have h1 : (permChar (Fin m) n α 1 : ℚ) =
        ((∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ)) ^ n).coeff
          (Finsupp.equivFunOnFinite.symm α) := by
      rw [← coeff_permPowerSum, permPowerSum_one, MvPolynomial.psum]
      simp
    rw [h1, Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hcoeff : ∀ f ∈ Finset.piAntidiag Finset.univ n,
        ((Nat.multinomial Finset.univ f : MvPolynomial (Fin m) ℚ) *
          ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ f i).coeff
            (Finsupp.equivFunOnFinite.symm α) =
        if f = α then (Nat.multinomial Finset.univ α : ℚ) else 0 := by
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
      by_cases hfeq : f = α
      · subst hfeq; simp
      · have hne : Finsupp.equivFunOnFinite.symm f ≠ Finsupp.equivFunOnFinite.symm α :=
          fun h => hfeq (Finsupp.equivFunOnFinite.symm.injective h)
        rw [ite_eq_right hne, ite_eq_right hfeq, mul_zero]
    rw [Finset.sum_congr rfl hcoeff]
    have hα_mem : α ∈ Finset.piAntidiag Finset.univ n := by
      rw [Finset.mem_piAntidiag]
      exact ⟨hα, fun _ _ => Finset.mem_univ _⟩
    rw [Finset.sum_eq_single α (fun _ _ h => ite_eq_right h) (fun h => absurd hα_mem h),
      ite_eq_left rfl]
    rw [← Nat.cast_prod, ← Nat.cast_mul, mul_comm, Nat.multinomial_spec, hα]
  rw [frobChar_eq_sum_permChar, Finset.sum_mul, ← det_descFactorial_rev β, Matrix.det_apply,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun π => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hprod_reindex :
      (∏ i : Fin m, ((β (π⁻¹ i)).descFactorial (m - 1 - i.val) : ℚ)) =
      ∏ j : Fin m, ((β j).descFactorial (m - 1 - (π j).val) : ℚ) :=
    Fintype.prod_equiv π⁻¹ _ _ fun i => by simp
  rw [hprod_reindex]
  by_cases hle : ∀ i : Fin m, m - 1 - (π i).val ≤ β i
  · rw [ite_eq_left hle]
    let α : Fin m → ℕ := fun i => β i - (m - 1 - (π i).val)
    have hα_sum : ∑ i : Fin m, α i = n := by
      have h1 : ∑ i : Fin m, (α i + (m - 1 - (π i).val)) = ∑ i : Fin m, β i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      rw [Finset.sum_add_distrib, hsum] at h1
      have hπsum : ∑ i : Fin m, (m - 1 - (π i).val) = ∑ i : Fin m, (m - 1 - i.val) :=
        Fintype.sum_equiv π (fun i => m - 1 - (π i).val) (fun i => m - 1 - i.val) (fun _ => rfl)
      omega
    have hfact_split : (∏ i : Fin m, ((β i).factorial : ℚ)) =
        (∏ i : Fin m, ((α i).factorial : ℚ)) *
          (∏ i : Fin m, ((β i).descFactorial (m - 1 - (π i).val) : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial (hle i)]
    rw [hfact_split]
    have hp := hperm1 α hα_sum
    calc ((Equiv.Perm.sign π : ℤ) : ℚ) * (permChar (Fin m) n α 1 : ℚ) *
          ((∏ i : Fin m, ((α i).factorial : ℚ)) *
            ∏ i : Fin m, ((β i).descFactorial (m - 1 - (π i).val) : ℚ))
        = ((Equiv.Perm.sign π : ℤ) : ℚ) *
          ((permChar (Fin m) n α 1 : ℚ) * ∏ i : Fin m, ((α i).factorial : ℚ)) *
          ∏ i : Fin m, ((β i).descFactorial (m - 1 - (π i).val) : ℚ) := by ring
      _ = (n.factorial : ℚ) * (((Equiv.Perm.sign π : ℤ) : ℚ) *
            ∏ i : Fin m, ((β i).descFactorial (m - 1 - (π i).val) : ℚ)) := by
          rw [hp]; ring
  · rw [ite_eq_right hle, zero_mul]
    push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have h0 : ((β i₀).descFactorial (m - 1 - (π i₀).val) : ℚ) = 0 := by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero]
    have hprod0 : (∏ j : Fin m, ((β j).descFactorial (m - 1 - (π j).val) : ℚ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    rw [hprod0, mul_zero, mul_zero]

/-- Characterization of the `j`-th conjugate part of a valid partition `l`:
`j < l_r ↔ r < (conjP l)_j`. -/
lemma lt_conjP_iff {n : ℕ} {l : List ℕ} (hl : IsPartition n l) {j r : ℕ} :
    r < (Spectrum.conjP l).getD j 0 ↔ j < l.getD r 0 := by
  unfold Spectrum.conjP
  by_cases hj : j < l.headD 0
  · rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj),
      List.getElem_map, List.getElem_range]
    -- Count of elements `x ∈ l` with `j < x` equals `#{i < l.length | j < l[i]}`
    -- Since `l` is weakly decreasing, `{i < l.length | j < l[i]}` is a downward-closed prefix!
    have hcount : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) → ∀ (r : ℕ),
        r < (L.filter (fun x => j < x)).length ↔ j < L.getD r 0 := by
      intro L
      induction L with
      | nil => intro _ r; simp
      | cons a t ih =>
        intro hp r
        rw [List.pairwise_cons] at hp
        cases r with
        | zero =>
          simp only [List.getD_cons_zero]
          by_cases ha : j < a
          · simp [ha]
          · have ht_empty : t.filter (fun x => j < x) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              have hxa := hp.1 x hx
              simp; omega
            simp [ha, ht_empty]
        | succ r' =>
          simp only [List.getD_cons_succ]
          by_cases ha : j < a
          · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.length_cons]
            rw [Nat.succ_lt_succ_iff]
            exact ih hp.2 r'
          · have ht_empty : t.filter (fun x => j < x) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              have hxa := hp.1 x hx
              simp; omega
            have hnot : ¬ j < t.getD r' 0 := by
              by_cases hr' : r' < t.length
              · rw [List.getD_eq_getElem _ _ hr']
                have := hp.1 _ (List.getElem_mem hr'); omega
              · rw [List.getD_eq_default _ _ (not_lt.mp hr')]; omega
            simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte,
              ht_empty, List.length_nil, Nat.not_lt_zero, false_iff]
            exact hnot
    exact hcount l hl.2.2 r
  · rw [List.getD_eq_default _ _ (by simp only [List.length_map, List.length_range]; omega)]
    simp only [Nat.not_lt_zero, false_iff, not_lt]
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.headD_cons] at hj
      have hle := hl.getD_antitone (Nat.zero_le r)
      simp only [List.getD_cons_zero] at hle
      omega

/-- **Row-by-row Hook-Length Bijection**:
for every row `i < m`, the set `{1, ..., β_i}` is the disjoint union of the row-`i` hook lengths
`{h(i, j) : 0 ≤ j < l_i}` and the beta-differences `{β_i - β_r : i < r < m}`. -/
theorem row_hook_prod_mul_diff {n m : ℕ} {l : List ℕ} (hl : IsPartition n l) (hm : l.length ≤ m)
    (i : Fin m) :
    (((List.range (l.getD i.val 0)).map fun j =>
        (l.getD i.val 0 - j) + ((Spectrum.conjP l).getD j 0 - i.val) - 1).prod) *
      (∏ r ∈ Finset.univ.filter (i < ·), (betaVec m l i - betaVec m l r)) =
    (betaVec m l i).factorial := by
  let β := betaVec m l
  let li := l.getD i.val 0
  let hfun : ℕ → ℕ := fun j => (li - j) + ((Spectrum.conjP l).getD j 0 - i.val) - 1
  -- `hfun` is strictly decreasing on `Finset.range li`
  have hfun_anti : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ < li → hfun j₂ < hfun j₁ := by
    intro j₁ j₂ h12 h2
    have hconj_le : (Spectrum.conjP l).getD j₂ 0 ≤ (Spectrum.conjP l).getD j₁ 0 := by
      by_contra hlt
      push Not at hlt
      have hmem := (lt_conjP_iff hl).mp hlt
      have h1 : j₁ < l.getD ((Spectrum.conjP l).getD j₁ 0) 0 := lt_trans h12 hmem
      exact lt_irrefl _ ((lt_conjP_iff hl).mpr h1)
    have hpos₂ : i.val < (Spectrum.conjP l).getD j₂ 0 := (lt_conjP_iff hl).mpr h2
    dsimp [hfun]; omega
  let A : Finset ℕ := (Finset.range li).image hfun
  let B : Finset ℕ := (Finset.univ.filter (i < ·)).image (fun r => β i - β r)
  have hA_card : A.card = li := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_gt (hfun_anti hlt (Finset.mem_range.mp hj₂)) heq
    · exact ne_of_lt (hfun_anti hgt (Finset.mem_range.mp hj₁)) heq
  have hB_card : B.card = m - 1 - i.val := by
    rw [Finset.card_image_of_injOn]
    · have hcard_filt : (Finset.univ.filter (i < ·)).card = m - 1 - i.val := by
        have hbij : (Finset.univ.filter (i < ·)).card = (Finset.Ioo i.val m).card := by
          refine Finset.card_bij (fun r _ => r.val)
            (fun r hr => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ioo]; omega
      exact hcard_filt
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 : β r₁ < β i := betaVec_strictAnti hl (Finset.mem_filter.mp hr₁).2
      have h2 : β r₂ < β i := betaVec_strictAnti hl (Finset.mem_filter.mp hr₂).2
      have hβ : β r₁ = β r₂ := by omega
      exact (betaVec_strictAnti hl).injective hβ
  have hA_sub : A ⊆ Finset.Icc 1 (β i) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    have hgt : i.val < (Spectrum.conjP l).getD j 0 := (lt_conjP_iff hl).mpr hj
    have hle_m : (Spectrum.conjP l).getD j 0 ≤ m := by
      by_contra hlt
      push Not at hlt
      have h1 := (lt_conjP_iff hl).mp hlt
      have : l.getD m 0 = 0 := List.getD_eq_default _ _ hm
      omega
    rw [Finset.mem_Icc]
    dsimp [hfun, β, betaVec, li]
    omega
  have hB_sub : B ⊆ Finset.Icc 1 (β i) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hlt : β r < β i := betaVec_strictAnti hl (Finset.mem_filter.mp hr).2
    rw [Finset.mem_Icc]; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_image] at hxA hxB
    obtain ⟨j, hj, rfl⟩ := hxA
    obtain ⟨r, hr, heq⟩ := hxB
    rw [Finset.mem_range] at hj
    have hir : i.val < r.val := (Finset.mem_filter.mp hr).2
    have hgt : i.val < (Spectrum.conjP l).getD j 0 := (lt_conjP_iff hl).mpr hj
    have hle_β : β r < β i := betaVec_strictAnti hl hir
    -- `hfun j = β i - β r ↔ (conjP l)_j - r - 1 = j - l_r`
    by_cases hjr : j < l.getD r.val 0
    · have hr_lt : r.val < (Spectrum.conjP l).getD j 0 := (lt_conjP_iff hl).mpr hjr
      dsimp [hfun, β, betaVec, li] at heq; omega
    · have hconj_le : (Spectrum.conjP l).getD j 0 ≤ r.val := by
        by_contra hlt; push Not at hlt
        exact hjr ((lt_conjP_iff hl).mp hlt)
      dsimp [hfun, β, betaVec, li] at heq; omega
  have hunion : A ∪ B = Finset.Icc 1 (β i) := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Nat.card_Icc]
    dsimp [β, betaVec, li]; omega
  have hprod_union : (∏ x ∈ A, x) * (∏ x ∈ B, x) = (β i).factorial := by
    rw [← Finset.prod_union hdisj, hunion]
    clear * -
    generalize β i = k
    induction k with
    | zero => simp
    | succ k ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
  rw [← hprod_union]
  congr 1
  · rw [Finset.prod_image]
    · have hlist : ∀ (N : ℕ) (f : ℕ → ℕ), ((List.range N).map f).prod = ∏ j ∈ Finset.range N, f j := by
        intro N f
        induction N with
        | zero => simp
        | succ N ih =>
          rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, ih, Finset.prod_range_succ]
      exact hlist li hfun
    · intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_gt (hfun_anti hlt (Finset.mem_range.mp hj₂)) heq
      · exact ne_of_lt (hfun_anti hgt (Finset.mem_range.mp hj₁)) heq
  · rw [Finset.prod_image]
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have h1 : β r₁ < β i := betaVec_strictAnti hl (Finset.mem_filter.mp hr₁).2
    have h2 : β r₂ < β i := betaVec_strictAnti hl (Finset.mem_filter.mp hr₂).2
    have hβ : β r₁ = β r₂ := by omega
    exact (betaVec_strictAnti hl).injective hβ

/-- Product of all row hook-length bijections:
`hookProd l * ∏_{i < j} (β_i - β_j) = ∏_i β_i!`. -/
theorem hookProd_mul_vandermonde_eq_fact {n m : ℕ} {l : List ℕ}
    (hl : IsPartition n l) (hm : l.length ≤ m) :
    Spectrum.hookProd l *
      (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), (betaVec m l i - betaVec m l j)) =
    ∏ i : Fin m, (betaVec m l i).factorial := by
  have hprod : ∏ i : Fin m,
      ((((List.range (l.getD i.val 0)).map fun j =>
          (l.getD i.val 0 - j) + ((Spectrum.conjP l).getD j 0 - i.val) - 1).prod) *
        (∏ r ∈ Finset.univ.filter (i < ·), (betaVec m l i - betaVec m l r))) =
      ∏ i : Fin m, (betaVec m l i).factorial :=
    Finset.prod_congr rfl fun i _ => row_hook_prod_mul_diff hl hm i
  rw [Finset.prod_mul_distrib] at hprod
  rw [← hprod]
  congr 1
  -- Show `Spectrum.hookProd l = ∏ i : Fin m, rowProd i` (rows `i ≥ l.length` have empty range → `1`)
  unfold Spectrum.hookProd
  rw [Fin.prod_univ_eq_prod_range (fun i =>
    ((List.range (l.getD i 0)).map fun j =>
      (l.getD i 0 - j) + ((Spectrum.conjP l).getD j 0 - i) - 1).prod) m]
  have hlist : ∀ (N : ℕ) (f : ℕ → ℕ), ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, Finset.prod_range_succ]
  rw [hlist]
  refine Finset.prod_subset (Finset.range_mono hm) fun i _ hi => ?_
  have hge : l.length ≤ i := not_lt.mp (by simpa using hi)
  rw [List.getD_eq_default _ _ hge]
  simp

/-- **Hook Length Formula**: for every valid partition `l` of `n` and `m ≥ l.length`,
`frobChar m n (betaVec m l) 1 = Spectrum.dim l` and `0 < Spectrum.dim l`. -/
theorem frobChar_one_eq_dim {n m : ℕ} {l : List ℕ} (hl : IsPartition n l) (hm : l.length ≤ m) :
    frobChar m n (betaVec m l) 1 = (Spectrum.dim l : ℚ) ∧ 0 < Spectrum.dim l := by
  let β := betaVec m l
  let V : ℕ := ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), (β i - β j)
  have hV_pos : 0 < V := by
    apply Finset.prod_pos; intro i _
    apply Finset.prod_pos; intro j hj
    have hlt : β j < β i := betaVec_strictAnti hl (Finset.mem_filter.mp hj).2
    omega
  have hV_cast : (V : ℚ) =
      ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), ((β i : ℚ) - (β j : ℚ)) := by
    simp only [V, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    have hlt := betaVec_strictAnti hl (Finset.mem_filter.mp hj).2
    rw [Nat.cast_sub (le_of_lt hlt)]
  have hfrob := frobChar_one_mul_fact β (betaVec_sum hl hm)
  have hhook := hookProd_mul_vandermonde_eq_fact hl hm
  have hhook_q : (Spectrum.hookProd l : ℚ) * (V : ℚ) = ∏ i : Fin m, ((β i).factorial : ℚ) := by
    have := congr_arg (Nat.cast (R := ℚ)) hhook
    simpa [V] using this
  rw [← hV_cast, ← hhook_q] at hfrob
  have hV_ne : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV_pos.ne'
  have hmul_eq : frobChar m n β 1 * (Spectrum.hookProd l : ℚ) = (n.factorial : ℚ) := by
    apply mul_right_cancel₀ hV_ne
    linarith
  have hhook_pos : 0 < Spectrum.hookProd l := by
    by_contra h0
    have h0' : Spectrum.hookProd l = 0 := by omega
    rw [h0', Nat.cast_zero, mul_zero] at hmul_eq
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hmul_eq.symm
  -- `frobChar m n β 1` is an integer (from `frobChar_eq_sum_permChar`), and positive, so `hookProd l ∣ n!`
  have hint : ∃ z : ℤ, frobChar m n β 1 = (z : ℚ) := by
    rw [frobChar_eq_sum_permChar]
    refine ⟨∑ π : Equiv.Perm (Fin m),
      if ∀ i : Fin m, m - 1 - (π i).val ≤ β i then
        (Equiv.Perm.sign π : ℤ) * (permChar (Fin m) n (fun i => β i - (m - 1 - (π i).val)) 1 : ℤ)
      else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
  obtain ⟨z, hz⟩ := hint
  have hz_mul : z * (Spectrum.hookProd l : ℤ) = (n.factorial : ℤ) := by
    have : ((z * (Spectrum.hookProd l : ℤ) : ℤ) : ℚ) = ((n.factorial : ℤ) : ℚ) := by
      push_cast; rw [← hz, hmul_eq]
    exact_mod_cast this
  have hz_pos : 0 < z := by
    have h1 : (0 : ℤ) < (n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos n
    have h2 : (0 : ℤ) < (Spectrum.hookProd l : ℤ) := by exact_mod_cast hhook_pos
    nlinarith
  have hnat_mul : z.toNat * Spectrum.hookProd l = n.factorial := by
    have : ((z.toNat * Spectrum.hookProd l : ℕ) : ℤ) = (n.factorial : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (le_of_lt hz_pos), hz_mul]
    exact_mod_cast this
  have hdim_eq : Spectrum.dim l = z.toNat := by
    unfold Spectrum.dim
    rw [hl.1, ← hnat_mul, Nat.mul_div_cancel _ hhook_pos]
  refine ⟨?_, ?_⟩
  · rw [hz, hdim_eq]
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hz_pos)).symm
  · rw [hdim_eq]; omega

/-! ### Alternating-polynomial extraction and the Murnaghan–Nakayama rule -/

/-- If `f ∈ MvPolynomial (Fin m) ℚ` is alternating (`rename σ f = sign σ • f`),
then `coeff (γ ∘ σ) f = sign σ * coeff γ f`. -/
lemma coeff_alternating_comp {m : ℕ} {f : MvPolynomial (Fin m) ℚ}
    (hf : ∀ σ : Equiv.Perm (Fin m), MvPolynomial.rename σ f = ((Equiv.Perm.sign σ : ℤ) : ℚ) • f)
    (σ : Equiv.Perm (Fin m)) (γ : Fin m → ℕ) :
    f.coeff (Finsupp.equivFunOnFinite.symm (γ ∘ σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * f.coeff (Finsupp.equivFunOnFinite.symm γ) := by
  have h1 := congr_arg
    (fun p : MvPolynomial (Fin m) ℚ => p.coeff (Finsupp.equivFunOnFinite.symm γ)) (hf σ)
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at h1
  rw [← h1]
  have hmap : Finsupp.equivFunOnFinite.symm γ =
      Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm (γ ∘ σ)) := by
    ext i
    have h := Finsupp.mapDomain_apply_of_injective σ.injective
      (Finsupp.equivFunOnFinite.symm (γ ∘ σ)) (σ.symm i)
    change (Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm (γ ∘ σ))) (σ (σ.symm i)) =
      γ (σ (σ.symm i)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  conv_rhs => rw [hmap]
  rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective]

/-- If `f` is alternating and `γ` has a repeated entry, then `coeff γ f = 0`. -/
lemma coeff_alternating_eq_zero_of_rep {m : ℕ} {f : MvPolynomial (Fin m) ℚ}
    (hf : ∀ σ : Equiv.Perm (Fin m), MvPolynomial.rename σ f = ((Equiv.Perm.sign σ : ℤ) : ℚ) • f)
    {γ : Fin m → ℕ} {a b : Fin m} (hab : a ≠ b) (hγ : γ a = γ b) :
    f.coeff (Finsupp.equivFunOnFinite.symm γ) = 0 := by
  have hcomp : γ ∘ Equiv.swap a b = γ := by
    ext i
    simp only [Function.comp_apply]
    by_cases ha : i = a
    · subst ha; simp [hγ]
    · by_cases hb : i = b
      · subst hb; simp [hγ]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  have h1 := coeff_alternating_comp hf (Equiv.swap a b) γ
  rw [hcomp, Equiv.Perm.sign_swap hab] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
  linarith

/-- Helper: `beta l` has length `l.length` and `i`-th entry `betaVec l.length l i`. -/
lemma beta_getD_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (Spectrum.beta l).getD i 0 = l.getD i 0 + (l.length - 1 - i) := by
  unfold Spectrum.beta
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

lemma beta_length (l : List ℕ) : (Spectrum.beta l).length = l.length := by
  simp [Spectrum.beta]

/-- The list step behind one move `x ↦ x - k` on beta-numbers in the Murnaghan–Nakayama rule. It is
needed to read the moved list as the beta-numbers of a partition again. The sign of the move is not
part of this lemma: it is computed in the proof of `frobChar_cycle_eq_mnCycle`. -/
lemma insertDesc_erase_props {b : List ℕ} (hb : b.Pairwise (· > ·)) {x k : ℕ}
    (hx : x ∈ b) (hk : k ≤ x) (hfree : x - k ∉ b) :
    let b' := Spectrum.insertDesc (x - k) (b.erase x)
    b'.length = b.length ∧
      b'.Pairwise (· > ·) ∧
      (∀ z, z ∈ b' ↔ z = x - k ∨ (z ∈ b ∧ z ≠ x)) ∧
      b'.sum + k = b.sum := by
  have hnodup : b.Nodup := hb.imp ne_of_gt
  have herase_pw : (b.erase x).Pairwise (· > ·) := hb.sublist List.erase_sublist
  have herase_len : (b.erase x).length + 1 = b.length := by
    rw [List.length_erase_of_mem hx]
    have hpos : 0 < b.length := List.length_pos_of_mem hx
    omega
  have hins_props : ∀ (L : List ℕ) (v : ℕ), L.Pairwise (· > ·) → v ∉ L →
      (Spectrum.insertDesc v L).length = L.length + 1 ∧
        (Spectrum.insertDesc v L).Pairwise (· > ·) ∧
        (∀ z, z ∈ Spectrum.insertDesc v L ↔ z = v ∨ z ∈ L) ∧
        (Spectrum.insertDesc v L).sum = v + L.sum := by
    intro L
    induction L with
    | nil =>
      intro v _ _
      simp [Spectrum.insertDesc]
    | cons y ys ih =>
      intro v hpw hnot
      rw [List.pairwise_cons] at hpw
      have hvne : v ≠ y := fun h => hnot (h ▸ List.mem_cons_self)
      have hvys : v ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
      unfold Spectrum.insertDesc
      by_cases hyv : y < v
      · rw [ite_eq_left hyv]
        refine ⟨by simp, ?_, by simp, by simp⟩
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hyv
        · exact lt_trans (hpw.1 z hzys) hyv
      · rw [ite_eq_right hyv]
        have hvy : v < y := by omega
        obtain ⟨hlen, hpw', hmem, hsum⟩ := ih v hpw.2 hvys
        refine ⟨by simp [hlen], ?_, ?_, by simp [hsum]; omega⟩
        · rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hpw'⟩
          rcases (hmem z).mp hz with rfl | hzys
          · exact hvy
          · exact hpw.1 z hzys
        · intro z
          simp only [List.mem_cons, hmem]
          tauto
  have hfree' : x - k ∉ b.erase x := fun h => hfree (List.mem_of_mem_erase h)
  obtain ⟨hlen, hpw', hmem, hsum⟩ := hins_props (b.erase x) (x - k) herase_pw hfree'
  refine ⟨by omega, hpw', fun z => ?_, ?_⟩
  · rw [hmem, hnodup.mem_erase_iff]; tauto
  · have hsum_erase : (b.erase x).sum + x = b.sum := by
      have haux : ∀ (L : List ℕ), x ∈ L → (L.erase x).sum + x = L.sum := by
        intro L
        induction L with
        | nil => intro h; cases h
        | cons a t ih =>
          intro h
          by_cases hax : a = x
          · subst hax; simp [Nat.add_comm]
          · have hxt : x ∈ t := by rcases List.mem_cons.mp h with rfl | ht; exact absurd rfl hax; exact ht
            rw [List.erase_cons_tail (by simp [hax]), List.sum_cons, List.sum_cons]
            have := ih hxt; omega
      exact haux b hx
    omega

/-- `unbeta b'` of a strictly decreasing list `b'` with `b'.length = r` produces a valid partition
whose `r`-padded `betaVec` recovers `b'`. -/
lemma unbeta_isPartition_and_betaVec {b : List ℕ} (hb : b.Pairwise (· > ·)) :
    let u := Spectrum.unbeta b
    u.length ≤ b.length ∧
      IsPartition (b.sum - ∑ i : Fin b.length, (b.length - 1 - i.val)) u ∧
      (∀ i : Fin b.length, betaVec b.length u i = b.getD i.val 0) := by
  have hb_ge : ∀ (i : ℕ) (hi : i < b.length), b.length - 1 - i ≤ b[i] := by
    have haux : ∀ (L : List ℕ), L.Pairwise (· > ·) → ∀ (i : ℕ) (hi : i < L.length),
        L.length - 1 - i ≤ L[i] := by
      intro L
      induction L with
      | nil => intro _ i hi; simp at hi
      | cons a t ih =>
        intro hp i hi
        rw [List.pairwise_cons] at hp
        cases i with
        | zero =>
          cases t with
          | nil => simp
          | cons c cs =>
            have hlt : c < a := hp.1 c List.mem_cons_self
            have hc := ih hp.2 0 (by simp)
            simp only [List.length_cons, List.getElem_cons_zero] at hc ⊢
            omega
        | succ i' =>
          have hi' : i' < t.length := by simpa using hi
          have h := ih hp.2 i' hi'
          simp only [List.length_cons, List.getElem_cons_succ] at h ⊢
          omega
    exact haux b hb
  let raw : List ℕ := (List.range b.length).map fun i => b.getD i 0 - (b.length - 1 - i)
  have hraw_len : raw.length = b.length := by simp [raw]
  have hraw_pw : raw.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < b.length := by simpa [raw] using hi
    have hj' : j < b.length := by simpa [raw] using hj
    simp only [raw, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
    have hstep : ∀ (k : ℕ) (hk : i + k < b.length), b[i + k]'hk + k ≤ b[i]'hi' := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt := List.pairwise_iff_getElem.mp hb (i + k) (i + k + 1) (by omega) (by omega) (by omega)
        have hprev := ih (by omega)
        have hget : b[i + (k + 1)]'hk = b[i + k + 1]'(by omega) := by congr 1
        rw [hget]
        omega
    have hdiff := hstep (j - i) (by omega)
    have hget_eq : b[i + (j - i)]'(by omega) = b[j]'hj' := by congr 1; omega
    rw [hget_eq] at hdiff
    omega
  -- Since `raw` is weakly decreasing, filtering `(· ≠ 0)` just drops trailing zeros!
  have hzero_sum : ∀ (L : List ℕ), (∀ x ∈ L, x = 0) → L.sum = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons c cs ihc =>
      intro h
      simp [h c List.mem_cons_self, ihc fun x hx => h x (List.mem_cons_of_mem c hx)]
  have hfilter_prefix : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
      (L.filter (fun x => decide (x ≠ 0))).length ≤ L.length ∧
      (∀ i < L.length, (L.filter (fun x => decide (x ≠ 0))).getD i 0 = L.getD i 0) ∧
      (L.filter (fun x => decide (x ≠ 0))).sum = L.sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hp
      rw [List.pairwise_cons] at hp
      obtain ⟨hlen, hget, hsum⟩ := ih hp.2
      by_cases ha : a = 0
      · subst ha
        have ht0 : ∀ x ∈ t, x = 0 := fun x hx => by have := hp.1 x hx; omega
        have hfilt_nil : t.filter (fun x => decide (x ≠ 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp [ht0 x hx]
        have htsum : t.sum = 0 := hzero_sum t ht0
        have hcons_filt : ((0 :: t).filter (fun x => decide (x ≠ 0))) = [] := by
          rw [List.filter_cons, decide_eq_false (by omega), hfilt_nil]; rfl
        refine ⟨by rw [hcons_filt]; simp, ?_, by rw [hcons_filt]; simp [htsum]⟩
        intro i hi
        rw [hcons_filt, List.getD_nil]
        cases i with
        | zero => simp
        | succ i' =>
          have hi' : i' < t.length := by simpa using hi
          rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hi']
          exact (ht0 _ (List.getElem_mem hi')).symm
      · have hcons_filt : ((a :: t).filter (fun x => decide (x ≠ 0))) =
            a :: t.filter (fun x => decide (x ≠ 0)) := by
          rw [List.filter_cons, decide_eq_true ha]; rfl
        refine ⟨by rw [hcons_filt, List.length_cons, List.length_cons]; omega, ?_,
          by rw [hcons_filt, List.sum_cons, List.sum_cons, hsum]⟩
        intro i hi
        rw [hcons_filt]
        cases i with
        | zero => simp
        | succ i' =>
          simp only [List.getD_cons_succ]
          exact hget i' (by simpa using hi)
  obtain ⟨hulen, huget, husum⟩ := hfilter_prefix raw hraw_pw
  have hraw_sum : raw.sum + ∑ i : Fin b.length, (b.length - 1 - i.val) = b.sum := by
    have h1 : ∀ (N : ℕ) (f : ℕ → ℕ), ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
      intro N f
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]
    simp only [raw, h1, Fin.sum_univ_eq_sum_range]
    rw [← Finset.sum_add_distrib]
    have hb_sum : ∑ i ∈ Finset.range b.length, b.getD i 0 = b.sum := by
      have haux : ∀ (L : List ℕ), ∑ i ∈ Finset.range L.length, L.getD i 0 = L.sum := by
        intro L
        induction L with
        | nil => simp
        | cons a t ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
          simpa using congr_arg (a + ·) ih
      exact haux b
    rw [← hb_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hi']
    exact Nat.sub_add_cancel (hb_ge i hi')
  refine ⟨by simpa [Spectrum.unbeta, raw] using hulen, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change (raw.filter (fun x => decide (x ≠ 0))).sum = _
      rw [husum]; omega
    · intro x hx
      have hne : x ≠ 0 := by simpa [Spectrum.unbeta, raw] using (List.mem_filter.mp hx).2
      omega
    · exact hraw_pw.filter _
  · intro i
    unfold betaVec Spectrum.unbeta
    change (raw.filter (fun x => decide (x ≠ 0))).getD i.val 0 + (b.length - 1 - i.val) =
      b.getD i.val 0
    rw [huget i.val (by simp [raw])]
    simp only [raw]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ i.isLt]
    exact Nat.sub_add_cancel (hb_ge i.val i.isLt)

/-- Two strictly decreasing functions `Fin m → ℕ` with the same range are equal. -/
lemma strictAnti_eq_of_range_eq {m : ℕ} {f g : Fin m → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g) (hrange : Set.range f = Set.range g) :
    f = g := by
  have hstep : ∀ k : ℕ, ∀ hk : k < m, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hf_mem : f ⟨k, hk⟩ ∈ Set.range g := hrange ▸ Set.mem_range_self (⟨k, hk⟩ : Fin m)
      have hg_mem : g ⟨k, hk⟩ ∈ Set.range f := hrange.symm ▸ Set.mem_range_self (⟨k, hk⟩ : Fin m)
      obtain ⟨j, hj⟩ := hf_mem
      obtain ⟨i, hi⟩ := hg_mem
      have hj_ge : k ≤ j.val := by
        by_contra hlt; push Not at hlt
        have heq := ih j.val hlt j.isLt
        rw [Fin.eta] at heq
        rw [← heq] at hj
        exact ne_of_gt (hf (show j < ⟨k, hk⟩ from hlt)) hj
      have hi_ge : k ≤ i.val := by
        by_contra hlt; push Not at hlt
        have heq := ih i.val hlt i.isLt
        rw [Fin.eta] at heq
        rw [heq] at hi
        exact ne_of_gt (hg (show i < ⟨k, hk⟩ from hlt)) hi
      have hle1 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := by
        rw [← hj]
        rcases lt_or_eq_of_le hj_ge with hlt | heq
        · exact le_of_lt (hg (show (⟨k, hk⟩ : Fin m) < j from hlt))
        · have : j = ⟨k, hk⟩ := Fin.ext heq.symm; rw [this]
      have hle2 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := by
        rw [← hi]
        rcases lt_or_eq_of_le hi_ge with hlt | heq
        · exact le_of_lt (hf (show (⟨k, hk⟩ : Fin m) < i from hlt))
        · have : i = ⟨k, hk⟩ := Fin.ext heq.symm; rw [this]
      exact le_antisymm hle1 hle2
  ext i
  exact hstep i.val i.isLt

/-- A function `Fin m → ℕ` decreasing at every adjacent step is `StrictAnti`. -/
lemma strictAnti_of_step {m : ℕ} {f : Fin m → ℕ}
    (h : ∀ (i : ℕ) (hi : i + 1 < m), f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩) :
    StrictAnti f := by
  intro a b hab
  have hstep : ∀ (d : ℕ) (hd : a.val + d + 1 < m), f ⟨a.val + d + 1, hd⟩ < f a := by
    intro d
    induction d with
    | zero => intro hd; exact h a.val hd
    | succ d ih =>
      intro hd
      exact lt_trans (h (a.val + d + 1) hd) (ih (by omega))
  have ha_lt : a.val < b.val := hab
  have hres := hstep (b.val - a.val - 1) (by omega)
  have hfin : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
  rwa [hfin] at hres

/-- Product of `h` adjacent swaps moving index `j` down to `j + h` and shifting `j+1..j+h` up by `1`. -/
def slidePerm (m j : ℕ) : (h : ℕ) → j + h < m → Equiv.Perm (Fin m)
  | 0, _ => 1
  | h + 1, hj =>
    Equiv.swap ⟨j + h, by omega⟩ ⟨j + h + 1, hj⟩ * slidePerm m j h (by omega)

lemma sign_slidePerm (m j : ℕ) : ∀ (h : ℕ) (hj : j + h < m),
    Equiv.Perm.sign (slidePerm m j h hj) = (-1 : ℤˣ) ^ h
  | 0, _ => by simp [slidePerm]
  | h + 1, hj => by
    simp only [slidePerm, map_mul, sign_slidePerm m j h (by omega), pow_succ]
    rw [Equiv.Perm.sign_swap (by intro heq; have := congr_arg Fin.val heq; simp at this),
      mul_comm]

lemma slidePerm_symm_apply (m j : ℕ) : ∀ (h : ℕ) (hj : j + h < m) (i : Fin m),
    ((slidePerm m j h hj)⁻¹ i).val =
      if i.val < j then i.val
      else if i.val < j + h then i.val + 1
      else if i.val = j + h then j
      else i.val
  | 0, _, i => by
    simp only [slidePerm, inv_one, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | h + 1, hj, i => by
    simp only [slidePerm, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
    let a : Fin m := ⟨j + h, by omega⟩
    let b : Fin m := ⟨j + h + 1, hj⟩
    have hih := slidePerm_symm_apply m j h (by omega) (Equiv.swap a b i)
    rw [hih]
    by_cases hia : i = a
    · subst hia
      rw [Equiv.swap_apply_left]
      simp only [a, b]; split_ifs <;> omega
    · by_cases hib : i = b
      · subst hib
        rw [Equiv.swap_apply_right]
        simp only [a, b]; split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
        have hne1 : i.val ≠ j + h := fun heq => hia (Fin.ext heq)
        have hne2 : i.val ≠ j + h + 1 := fun heq => hib (Fin.ext heq)
        split_ifs <;> omega

lemma length_filter_ofFn {m : ℕ} (f : Fin m → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i : Fin m => p (f i) = true).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons]
    have hcard : (Finset.univ.filter fun i : Fin (m + 1) => p (f i) = true).card =
        (if p (f 0) = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin m => p (f i.succ) = true).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
    rw [hcard, ← ih (fun i => f i.succ)]
    cases h0 : p (f 0) <;> simp [Nat.add_comm]

lemma neg_one_pow_cast_rat (h : ℕ) :
    ((((-1 : ℤˣ) ^ h : ℤˣ) : ℤ) : ℚ) = if h % 2 = 0 then (1 : ℚ) else -1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Units.val_mul, Int.cast_mul, ih]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    by_cases he : h % 2 = 0
    · have h1 : (h + 1) % 2 ≠ 0 := by omega
      simp [he, h1]
    · have h1 : (h + 1) % 2 = 0 := by omega
      simp [he, h1]

/-- **Murnaghan–Nakayama Rule at a `k`-cycle** (for any padding length `m ≥ l.length`):
for every valid partition `l` of `n`, `l.length ≤ m`, `2 ≤ k ≤ n`, and every `k`-cycle
`g : Equiv.Perm (Fin n)` (`g.cycleType = {k}`),
`frobChar m n (betaVec m l) g = Spectrum.mnCycle l k`. -/
theorem frobChar_cycle_eq_mnCycle {n m k : ℕ} {l : List ℕ} (hl : IsPartition n l)
    (hm : l.length ≤ m) (hk2 : 2 ≤ k) (hkn : k ≤ n) {g : Equiv.Perm (Fin n)}
    (hg : g.cycleType = {k}) :
    frobChar m n (betaVec m l) g = (Spectrum.mnCycle l k : ℚ) := by
  let r := l.length
  let d := m - r
  let β := betaVec m l
  let f : MvPolynomial (Fin m) ℚ := vanderRev m * (MvPolynomial.psum (Fin m) ℚ 1) ^ (n - k)
  have hf_alt : ∀ σ : Equiv.Perm (Fin m),
      MvPolynomial.rename σ f = ((Equiv.Perm.sign σ : ℤ) : ℚ) • f := by
    intro σ
    simp only [f, map_mul, map_pow, rename_vanderRev, MvPolynomial.rename_psum, smul_mul_assoc]
  -- Expand `frobChar m n β g = [X^β](p_k * f) = ∑ j : Fin m, if k ≤ β j then f.coeff (β - k e_j) else 0`
  have hstep1 : frobChar m n β g = ∑ j : Fin m,
      if k ≤ β j then
        f.coeff (Finsupp.equivFunOnFinite.symm (Function.update β j (β j - k)))
      else 0 := by
    unfold frobChar
    rw [permPowerSum_cycle (Fin m) hg]
    have hrearr : vanderRev m * (MvPolynomial.psum (Fin m) ℚ k * (MvPolynomial.psum (Fin m) ℚ 1) ^ (n - k)) =
        MvPolynomial.psum (Fin m) ℚ k * f := by dsimp [f]; ring
    rw [hrearr, MvPolynomial.psum, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]
    have hle_iff : Finsupp.single j k ≤ Finsupp.equivFunOnFinite.symm β ↔ k ≤ β j := by
      constructor
      · intro h; simpa using h j
      · intro h i; by_cases hij : i = j <;> simp [hij, h]
    by_cases hkj : k ≤ β j
    · rw [ite_eq_left (hle_iff.mpr hkj), ite_eq_left hkj]
      congr 1
      ext i
      by_cases hij : i = j <;> simp [hij]
    · rw [ite_eq_right (fun hc => hkj (hle_iff.mp hc)), ite_eq_right hkj]
  rw [hstep1]
  -- Relation between `β` (`m`-padded) and `Spectrum.beta l` (`r`-padded)
  have hβ_list : Spectrum.beta l = List.ofFn (betaVec r l) := by
    refine List.ext_getElem (by simp [beta_length, r]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    have := beta_getD_eq (l := l) (by simpa [beta_length] using hi)
    rw [List.getD_eq_getElem _ _ hi] at this
    exact this
  have hβ_pw : (Spectrum.beta l).Pairwise (· > ·) := by
    rw [hβ_list, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact betaVec_strictAnti hl
      (show (⟨i, by simpa using hi⟩ : Fin r) < ⟨j, by simpa using hj⟩ from hij)
  have hβ_lt : ∀ (i : Fin m), i.val < r → β i = (Spectrum.beta l).getD i.val 0 + d := by
    intro i hi
    rw [beta_getD_eq hi]
    dsimp [β, betaVec, d, r]; omega
  have hβ_ge : ∀ (i : Fin m), r ≤ i.val → β i = m - 1 - i.val := by
    intro i hi
    dsimp [β, betaVec, r] at hi ⊢
    rw [List.getD_eq_default _ _ hi]; omega
  have hβ_ge_d : ∀ (i : Fin m), i.val < r → d < β i := by
    intro i hi
    have hpos : 0 < l.getD i.val 0 := by
      rw [List.getD_eq_getElem _ _ hi]
      exact hl.2.1 _ (List.getElem_mem hi)
    dsimp [β, betaVec, d, r] at hi ⊢; omega
  have htail_hit : ∀ v : ℕ, v < d → ∃ j' : Fin m, r ≤ j'.val ∧ β j' = v := by
    intro v hv
    refine ⟨⟨m - 1 - v, by omega⟩, by dsimp [d, r] at hv ⊢; omega, ?_⟩
    rw [hβ_ge ⟨m - 1 - v, by omega⟩ (by dsimp [d, r] at hv ⊢; omega)]
    dsimp [d, r] at hv ⊢; omega
  -- Rewrite `(Spectrum.mnCycle l k : ℚ)` as a sum over `j : Fin m` supported on `j.val < r`
  have hmn_sum : (Spectrum.mnCycle l k : ℚ) = ∑ j : Fin m,
      if hj : j.val < r then
        let x := (Spectrum.beta l).getD j.val 0
        if k ≤ x ∧ x - k ∉ Spectrum.beta l then
          (if ((Spectrum.beta l).filter fun y => x - k < y ∧ y < x).length % 2 = 0
            then (1 : ℚ) else -1) *
            (Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x))) : ℚ)
        else 0
      else 0 := by
    unfold Spectrum.mnCycle
    have hcast : ∀ (L : List ℕ) (F : ℕ → ℤ),
        ((L.map F).sum : ℚ) = (L.map fun x => (F x : ℚ)).sum := by
      intro L F
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hcast]
    have hlist_sum : ∀ (L : List ℕ) (F : ℕ → ℚ),
        (L.map F).sum = ∑ i : Fin L.length, F (L.getD i.val 0) := by
      intro L F
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, ih]
        symm
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp
    rw [hlist_sum]
    have h1 : ∑ i : Fin (Spectrum.beta l).length,
          ((if k ≤ (Spectrum.beta l).getD i.val 0 ∧ (Spectrum.beta l).getD i.val 0 - k ∉ Spectrum.beta l then
            (if ((Spectrum.beta l).filter fun y => (Spectrum.beta l).getD i.val 0 - k < y ∧
                y < (Spectrum.beta l).getD i.val 0).length % 2 = 0 then (1 : ℤ) else -1) *
              (Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc ((Spectrum.beta l).getD i.val 0 - k)
                ((Spectrum.beta l).erase ((Spectrum.beta l).getD i.val 0)))) : ℤ)
            else 0 : ℤ) : ℚ) =
        ∑ j : Fin r,
          let x := (Spectrum.beta l).getD j.val 0
          if k ≤ x ∧ x - k ∉ Spectrum.beta l then
            (if ((Spectrum.beta l).filter fun y => x - k < y ∧ y < x).length % 2 = 0
              then (1 : ℚ) else -1) *
              (Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x))) : ℚ)
          else 0 := by
      refine Fintype.sum_equiv (finCongr (beta_length l)) _ _ fun i => ?_
      simp only [finCongr_apply, Fin.val_cast]
      split_ifs <;> push_cast <;> rfl
    have hsum_embed : ∀ (F : Fin r → ℚ),
        ∑ j : Fin r, F j = ∑ j : Fin m, if hj : j.val < r then F ⟨j.val, hj⟩ else 0 := by
      intro F
      have hf : ∑ j : Fin m, (if hj : j.val < r then F ⟨j.val, hj⟩ else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
            if hj : j.val < r then F ⟨j.val, hj⟩ else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        have hnot : ¬ j.val < r := by simpa [Finset.mem_filter] using hj
        rw [dite_eq_right (fun hc => absurd hc hnot)]
      rw [hf]
      refine Finset.sum_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp [j.isLt])
    rw [h1]
    exact hsum_embed (fun j =>
      let x := (Spectrum.beta l).getD j.val 0
      if k ≤ x ∧ x - k ∉ Spectrum.beta l then
        (if ((Spectrum.beta l).filter fun y => x - k < y ∧ y < x).length % 2 = 0
          then (1 : ℚ) else -1) *
          (Spectrum.dim (Spectrum.unbeta (Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x))) : ℚ)
      else 0)
  rw [hmn_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjr : j.val < r
  · simp only [hjr, ↓reduceDIte]
    set x := (Spectrum.beta l).getD j.val 0
    have hβj : β j = x + d := hβ_lt j hjr
    by_cases hkx : k ≤ x
    · have hkj : k ≤ β j := by omega
      rw [ite_eq_left hkj]
      by_cases hfree : x - k ∉ Spectrum.beta l
      · rw [ite_eq_left ⟨hkx, hfree⟩]
        -- Construct the sorted beta-vector `β' = betaVec m (unbeta b')`
        let b' := Spectrum.insertDesc (x - k) ((Spectrum.beta l).erase x)
        have hj_mem : x ∈ Spectrum.beta l := by
          change (Spectrum.beta l).getD j.val 0 ∈ Spectrum.beta l
          rw [List.getD_eq_getElem _ _ (by rw [beta_length]; exact hjr)]
          exact List.getElem_mem _
        obtain ⟨hb'_len, hb'_pw, hb'_mem, hb'_sum⟩ :=
          insertDesc_erase_props hβ_pw hj_mem hkx hfree
        have hb'_len_r : b'.length = r := hb'_len.trans (beta_length l)
        obtain ⟨hu_len, hu_part, hu_beta⟩ := unbeta_isPartition_and_betaVec hb'_pw
        have hu_len_r : (Spectrum.unbeta b').length ≤ r := hb'_len_r ▸ hu_len
        have hu_sum_eq : b'.sum - ∑ i : Fin b'.length, (b'.length - 1 - i.val) = n - k := by
          have hβ_sum : (Spectrum.beta l).sum = n + ∑ i : Fin r, (r - 1 - i.val) := by
            rw [hβ_list, List.sum_ofFn]
            exact betaVec_sum hl le_rfl
          have hδ_eq : ∑ i : Fin b'.length, (b'.length - 1 - i.val) =
              ∑ i : Fin r, (r - 1 - i.val) := by rw [hb'_len_r]
          have hb'_sum' : b'.sum + k = (Spectrum.beta l).sum := hb'_sum
          rw [hδ_eq]; omega
        rw [hu_sum_eq] at hu_part
        let u := Spectrum.unbeta b'
        let β' : Fin m → ℕ := betaVec m u
        have hβ'_lt : ∀ (i : Fin m), i.val < r → β' i = b'.getD i.val 0 + d := by
          intro i hi
          have h := hu_beta ⟨i.val, hb'_len_r.symm ▸ hi⟩
          change betaVec b'.length u ⟨i.val, hb'_len_r.symm ▸ hi⟩ = b'.getD i.val 0 at h
          dsimp only [β', betaVec, d, r] at h ⊢
          rw [hb'_len_r] at h
          omega
        have hβ'_ge : ∀ (i : Fin m), r ≤ i.val → β' i = m - 1 - i.val := by
          intro i hi
          dsimp [β', betaVec, u]
          rw [List.getD_eq_default _ _ (le_trans hu_len_r hi)]; omega
        have hnot_range : β j - k ∉ Set.range β := by
          rintro ⟨i, hi⟩
          by_cases hir : i.val < r
          · rw [hβ_lt i hir] at hi
            have hxk : (Spectrum.beta l).getD i.val 0 = x - k := by omega
            apply hfree
            rw [← hxk, List.getD_eq_getElem _ _ (by rw [beta_length]; exact hir)]
            exact List.getElem_mem _
          · have hlt := hβ_ge i (not_lt.mp hir)
            have : β i < d := by dsimp [d, r] at hir ⊢; omega
            omega
        -- Match filter length `h` with the set `S = {i : Fin m | β j - k < β i < β j}`
        let h : ℕ := ((Spectrum.beta l).filter fun y => x - k < y ∧ y < x).length
        let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => β j - k < β i ∧ β i < β j
        have hS_card : S.card = h := by
          dsimp [h, S]
          rw [hβ_list, length_filter_ofFn]
          symm
          refine Finset.card_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
            (fun i hi => ?_)
            (fun _ _ _ _ heq => Fin.ext (by simpa using congr_arg Fin.val heq))
            (fun i hi => ?_)
          · rw [Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hbi : β ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = betaVec r l i + d := by
              rw [hβ_lt ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ i.isLt, hβ_list,
                List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
            have hcond : x - k < betaVec r l i ∧ betaVec r l i < x := by simpa using hi.2
            omega
          · rw [Finset.mem_filter] at hi
            have hir : i.val < r := by
              by_contra hge
              have := hβ_ge i (not_lt.mp hge)
              dsimp [d, r] at hge ⊢; omega
            refine ⟨⟨i.val, hir⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
            have hbi : β i = betaVec r l ⟨i.val, hir⟩ + d := by
              rw [hβ_lt i hir, hβ_list, List.getD_eq_getElem _ _ (by simp [hir]), List.getElem_ofFn]
            simp only [decide_eq_true_eq]
            omega
        have hS_sub_gt : S ⊆ Finset.univ.filter (fun i : Fin m => j < i) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hle; push Not at hle
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact lt_asymm hi.2.2 (betaVec_strictAnti hl hlt)
          · exact lt_irrefl _ hi.2.2
        have hj_add_h : j.val + h < m := by
          have hle := Finset.card_le_card hS_sub_gt
          rw [hS_card] at hle
          have hcard_gt : (Finset.univ.filter fun i : Fin m => j < i).card = m - 1 - j.val := by
            have hbij : (Finset.univ.filter fun i : Fin m => j < i).card = (Finset.Ioo j.val m).card := by
              refine Finset.card_bij (fun i _ => i.val)
                (fun i hi => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
                (fun _ _ _ _ heq => Fin.ext heq)
                (fun t ht => ⟨⟨t, (Finset.mem_Ioo.mp ht).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp ht).1⟩, rfl⟩)
            rw [hbij, Nat.card_Ioo]; omega
          have := j.isLt; omega
        -- Exact characterization: `S = {i : Fin m | j.val < i.val ∧ i.val ≤ j.val + h}`
        let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m => j.val < i.val ∧ i.val ≤ j.val + h
        have hT_card : T.card = h := by
          have hbij : T.card = (Finset.Ioc j.val (j.val + h)).card := by
            refine Finset.card_bij (fun i _ => i.val)
              (fun i hi => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ heq => Fin.ext heq)
              (fun t ht => ⟨⟨t, by have := (Finset.mem_Ioc.mp ht).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mp ht⟩, rfl⟩)
          rw [hbij, Nat.card_Ioc]; omega
        have hST : S = T := by
          apply Finset.eq_of_subset_of_card_le _ (by rw [hS_card, hT_card])
          by_contra hnsub
          rw [Finset.not_subset] at hnsub
          obtain ⟨b, hbS, hbT⟩ := hnsub
          have hT_nsub : ¬ T ⊆ S := fun hsub => by
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hT_card])
            exact hbT (heq ▸ hbS)
          rw [Finset.not_subset] at hT_nsub
          obtain ⟨a, haT, haS⟩ := hT_nsub
          have ha_bounds := (Finset.mem_filter.mp haT).2
          have hb_gt : j < b := (Finset.mem_filter.mp (hS_sub_gt hbS)).2
          have hb_ge : j.val + h < b.val := by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hbT
            have : j.val < b.val := hb_gt
            omega
          have hab : a < b := show a.val < b.val by omega
          have hja : j < a := ha_bounds.1
          have hβ_ba : β b < β a := betaVec_strictAnti hl hab
          have hβ_aj : β a < β j := betaVec_strictAnti hl hja
          have hb_cond := (Finset.mem_filter.mp hbS).2
          exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hb_cond.1 hβ_ba, hβ_aj⟩)
        -- Apply `slidePerm` and identify `Function.update β j (β j - k) = β' ∘ σ`
        let σ : Equiv.Perm (Fin m) := slidePerm m j.val h hj_add_h
        let γ : Fin m → ℕ := Function.update β j (β j - k)
        let γ' : Fin m → ℕ := fun i => γ (σ⁻¹ i)
        have hγσ_val : ∀ i : Fin m, γ' i =
            if i.val < j.val then β i
            else if hi1 : i.val < j.val + h then β ⟨i.val + 1, by omega⟩
            else if i.val = j.val + h then β j - k
            else β i := by
          intro i
          dsimp only [γ', γ]
          have hidx := slidePerm_symm_apply m j.val h hj_add_h i
          split_ifs at hidx with h1 h2 h3
          · have hne : σ⁻¹ i ≠ j := fun heq => by rw [heq] at hidx; omega
            rw [ite_eq_left h1, Function.update_of_ne hne]
            congr 1; exact Fin.ext hidx
          · have hne : σ⁻¹ i ≠ j := fun heq => by rw [heq] at hidx; omega
            simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            rw [Function.update_of_ne hne]
            congr 1; exact Fin.ext hidx
          · have heq : σ⁻¹ i = j := Fin.ext hidx
            simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            rw [ite_eq_left h3, heq, Function.update_self]
          · have hne : σ⁻¹ i ≠ j := fun heq => by rw [heq] at hidx; omega
            simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            rw [Function.update_of_ne hne]
            congr 1; exact Fin.ext hidx
        have hγσ_anti : StrictAnti γ' := by
          apply strictAnti_of_step
          intro i hi
          have hv1 := hγσ_val ⟨i, by omega⟩
          have hv2 := hγσ_val ⟨i + 1, hi⟩
          rw [hv1, hv2]
          dsimp only
          by_cases h1 : i + 1 < j.val
          · have h0 : i < j.val := by omega
            simp only [h0, h1, ↓reduceIte]
            exact betaVec_strictAnti hl (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])
          · by_cases h2 : i < j.val
            · -- `i + 1 = j.val`
              have hj_eq : (⟨i + 1, hi⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              simp only [h2, h1, ↓reduceIte]
              by_cases hh : 0 < h
              · have hlt_jh : i + 1 < j.val + h := by omega
                simp only [hlt_jh, ↓reduceDIte]
                exact lt_trans
                  (betaVec_strictAnti hl (show (⟨i + 1, hi⟩ : Fin m) < ⟨i + 2, by omega⟩ by simp [Fin.lt_def]))
                  (betaVec_strictAnti hl (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by simp [Fin.lt_def]))
              · have hnot_lt : ¬ i + 1 < j.val + h := by omega
                have heq_jh : i + 1 = j.val + h := by omega
                simp only [hnot_lt, ↓reduceDIte]
                rw [ite_eq_left heq_jh]
                have hklt : β j - k < β ⟨i + 1, hi⟩ := by rw [hj_eq]; omega
                exact lt_trans hklt
                  (betaVec_strictAnti hl (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by simp [Fin.lt_def]))
            · by_cases h3 : i + 1 < j.val + h
              · have h3' : i < j.val + h := by omega
                simp only [h1, h2, h3, h3', ↓reduceIte, ↓reduceDIte]
                exact betaVec_strictAnti hl
                  (show (⟨i + 1, by omega⟩ : Fin m) < ⟨i + 2, by omega⟩ by simp [Fin.lt_def])
              · by_cases h4 : i < j.val + h
                · -- `i + 1 = j.val + h`, `h > 0`
                  have heq4 : i + 1 = j.val + h := by omega
                  simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
                  rw [ite_eq_left heq4]
                  have hmemT : (⟨i + 1, by omega⟩ : Fin m) ∈ T :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
                  rw [← hST, Finset.mem_filter] at hmemT
                  exact hmemT.2.1
                · by_cases h5 : i = j.val + h
                  · have hne5 : ¬ i + 1 = j.val + h := by omega
                    simp only [h1, h2, h3, h4, hne5, ↓reduceIte, ↓reduceDIte]
                    rw [ite_eq_left h5]
                    have hnotT : (⟨i + 1, hi⟩ : Fin m) ∉ T := by
                      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                    rw [← hST, Finset.mem_filter] at hnotT
                    have hlt_j : β ⟨i + 1, hi⟩ < β j :=
                      betaVec_strictAnti hl (show j < ⟨i + 1, hi⟩ by simp [Fin.lt_def]; omega)
                    have hne_k : β ⟨i + 1, hi⟩ ≠ β j - k := fun heq => hnot_range ⟨⟨i + 1, hi⟩, heq⟩
                    have hle_k : β ⟨i + 1, hi⟩ ≤ β j - k := by
                      by_contra hgt; push Not at hgt
                      exact hnotT ⟨Finset.mem_univ _, hgt, hlt_j⟩
                    omega
                  · have hne6 : ¬ i + 1 = j.val + h := by omega
                    simp only [h1, h2, h3, h4, h5, hne6, ↓reduceIte, ↓reduceDIte]
                    exact betaVec_strictAnti hl
                      (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])
        have hrange : Set.range γ' = Set.range β' := by
          ext y
          have hrg1 : y ∈ Set.range γ' ↔ y = β j - k ∨ (y ∈ Set.range β ∧ y ≠ β j) := by
            constructor
            · rintro ⟨i, rfl⟩
              by_cases h1 : σ⁻¹ i = j
              · left
                change Function.update β j (β j - k) (σ⁻¹ i) = β j - k
                rw [h1, Function.update_self]
              · right
                refine ⟨⟨σ⁻¹ i, ?_⟩, ?_⟩
                · change β (σ⁻¹ i) = Function.update β j (β j - k) (σ⁻¹ i)
                  rw [Function.update_of_ne h1]
                · change Function.update β j (β j - k) (σ⁻¹ i) ≠ β j
                  rw [Function.update_of_ne h1]
                  exact fun heq => h1 ((betaVec_strictAnti hl).injective heq)
            · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
              · exact ⟨σ j, by simp [γ', γ]⟩
              · have hij : i ≠ j := fun h => hne (by rw [h])
                exact ⟨σ i, by simp [γ', γ, hij]⟩
          have hrg2 : y ∈ Set.range β' ↔ y = β j - k ∨ (y ∈ Set.range β ∧ y ≠ β j) := by
            constructor
            · rintro ⟨i, rfl⟩
              by_cases hir : i.val < r
              · rw [hβ'_lt i hir]
                have hmem_b' : b'.getD i.val 0 ∈ b' := by
                  rw [List.getD_eq_getElem _ _ (by omega)]
                  exact List.getElem_mem _
                rcases (hb'_mem _).mp hmem_b' with hxk | ⟨hmem_b, hnex⟩
                · left; omega
                · right
                  rw [hβ_list, List.mem_ofFn] at hmem_b
                  obtain ⟨i₀, hi₀⟩ := hmem_b
                  refine ⟨⟨⟨i₀.val, lt_of_lt_of_le i₀.isLt hm⟩, ?_⟩, by omega⟩
                  rw [hβ_lt ⟨i₀.val, lt_of_lt_of_le i₀.isLt hm⟩ i₀.isLt, hβ_list,
                    List.getD_eq_getElem _ _ (by simp [i₀.isLt]), List.getElem_ofFn, hi₀]
              · rw [hβ'_ge i (not_lt.mp hir)]
                right
                refine ⟨⟨i, hβ_ge i (not_lt.mp hir)⟩, ?_⟩
                have := hβ_ge_d j hjr
                dsimp [d, r] at hir ⊢; omega
            · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
              · have hmem_b' : x - k ∈ b' := (hb'_mem (x - k)).mpr (Or.inl rfl)
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_b'
                refine ⟨⟨idx, by omega⟩, ?_⟩
                rw [hβ'_lt ⟨idx, by omega⟩ (by dsimp; omega), List.getD_eq_getElem _ _ hidx, hget]
                omega
              · by_cases hir : i.val < r
                · rw [hβ_lt i hir] at hne ⊢
                  have hmem_b : (Spectrum.beta l).getD i.val 0 ∈ Spectrum.beta l := by
                    rw [List.getD_eq_getElem _ _ (by rw [beta_length]; exact hir)]
                    exact List.getElem_mem _
                  have hmem_b' : (Spectrum.beta l).getD i.val 0 ∈ b' :=
                    (hb'_mem _).mpr (Or.inr ⟨hmem_b, by omega⟩)
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_b'
                  refine ⟨⟨idx, by omega⟩, ?_⟩
                  rw [hβ'_lt ⟨idx, by omega⟩ (by dsimp; omega), List.getD_eq_getElem _ _ hidx, hget]
                · refine ⟨i, ?_⟩
                  rw [hβ'_ge i (not_lt.mp hir), hβ_ge i (not_lt.mp hir)]
          rw [hrg1, hrg2]
        have hcomp_inv : γ' = β' :=
          strictAnti_eq_of_range_eq hγσ_anti (betaVec_strictAnti hu_part) hrange
        have hγ_eq : γ = β' ∘ σ := by
          ext i
          have := congr_fun hcomp_inv (σ i)
          simpa [γ'] using this
        change f.coeff (Finsupp.equivFunOnFinite.symm γ) = _
        rw [hγ_eq, coeff_alternating_comp hf_alt σ β']
        have hf_eq : f.coeff (Finsupp.equivFunOnFinite.symm β') = frobChar m (n - k) β' 1 := by
          unfold frobChar
          rw [permPowerSum_one]
        rw [hf_eq, (frobChar_one_eq_dim hu_part (le_trans hu_len_r hm)).1]
        congr 1
        dsimp [σ]
        rw [sign_slidePerm, neg_one_pow_cast_rat]
      · rw [ite_eq_right (fun hc => hfree hc.2)]
        push Not at hfree
        rw [hβ_list, List.mem_ofFn] at hfree
        obtain ⟨i₀, hi₀⟩ := hfree
        let j' : Fin m := ⟨i₀.val, lt_of_lt_of_le i₀.isLt hm⟩
        have hβj' : β j' = β j - k := by
          rw [hβ_lt j' i₀.isLt, hβ_list]
          dsimp only [j']
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, hi₀]; omega
        have hjne : j' ≠ j := fun heq => by rw [heq] at hβj'; omega
        have hrep : Function.update β j (β j - k) j' = Function.update β j (β j - k) j := by
          simp [hjne, hβj']
        exact coeff_alternating_eq_zero_of_rep hf_alt hjne hrep
    · by_cases hkj : k ≤ β j
      · rw [ite_eq_left hkj, ite_eq_right (fun hc => hkx hc.1)]
        have hv : β j - k < d := by omega
        obtain ⟨j', hj'r, hβj'⟩ := htail_hit (β j - k) hv
        have hjne : j' ≠ j := fun heq => by rw [heq] at hj'r; omega
        have hrep : Function.update β j (β j - k) j' = Function.update β j (β j - k) j := by
          simp [hjne, hβj']
        exact coeff_alternating_eq_zero_of_rep hf_alt hjne hrep
      · rw [ite_eq_right hkj, ite_eq_right (fun hc => hkx hc.1)]
  · simp only [hjr, ↓reduceDIte]
    by_cases hkj : k ≤ β j
    · rw [ite_eq_left hkj]
      have hβj : β j = m - 1 - j.val := hβ_ge j (not_lt.mp hjr)
      have hv : β j - k < d := by dsimp [d, r] at hjr ⊢; omega
      obtain ⟨j', _, hβj'⟩ := htail_hit (β j - k) hv
      have hjne : j' ≠ j := fun heq => by rw [heq] at hβj'; omega
      have hrep : Function.update β j (β j - k) j' = Function.update β j (β j - k) j := by
        simp [hjne, hβj']
      exact coeff_alternating_eq_zero_of_rep hf_alt hjne hrep
    · rw [ite_eq_right hkj]

end HookAndMN

end CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters
