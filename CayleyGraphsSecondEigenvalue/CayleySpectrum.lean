/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Spectral Decomposition of Normal Cayley Graphs via Wedderburn–Artin

This module proves the Frobenius–Babai–Diaconis–Shahshahani spectral theorem for
normal Cayley graphs `SimpleGraph.mulCayley (S : Set G)` of any finite group `G`
over an algebraically closed field `K` of characteristic zero (in particular `ℂ`),
together with exact base-change invariance of eigenspace dimensions over subfields
such as `ℚ` and `ℝ`.

## Main results

* `GroupAlgebraBlocks K G`: packages the Wedderburn–Artin decomposition
  `K[G] ≃ₐ[K] Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K` obtained from Maschke's
  theorem and `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`.
* `GroupAlgebraBlocks.rep_isIrreducible` and `GroupAlgebraBlocks.rep_noniso`:
  the `r` matrix blocks give pairwise non-isomorphic irreducible representations of `G`
  of dimensions `d i` satisfying `∑ i, (d i)^2 = Fintype.card G`.
* `GroupAlgebraBlocks.character_eq_sum_nat`: every finite-dimensional representation
  of `G` has character equal to an `ℕ`-linear combination of the block characters
  (proved explicitly via matrix units `E_{a,0}` / `E_{0,a}`).
* `GroupAlgebraBlocks.virtual_character_is_irrep`: any `ℤ`-linear combination of
  characters of finite-dimensional representations having norm `1` and positive
  degree at `1` equals the character of a unique block `i : Fin r`.
* `GroupAlgebraBlocks.cayley_spectrum_of_complete_family`: given any duplicate-free list `L`
  of pairwise orthogonal unit-norm virtual characters of positive integer degrees
  whose squared degrees sum to `|G|`, the eigenvalues of the adjacency matrix of
  `SimpleGraph.mulCayley (S : Set G)` (for any conjugacy-invariant symmetric
  `S : Finset G` with `1 ∉ S`) are precisely the normalized character sums
  `λ p = (deg p)⁻¹ * ∑ s ∈ S, chi p s`, and the geometric multiplicity (eigenspace
  dimension) of each `μ : K` is precisely `∑_{p ∈ L, λ p = μ} (deg p)^2`.
* `finrank_eigenspace_map`: eigenspace dimensions of a matrix are invariant under
  field extensions `F →+* K`.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.CayleySpectrum

open scoped BigOperators MonoidAlgebra Matrix

private lemma monoidAlgebra_single_eq_smul {K G : Type*} [Semiring K] (g : G) (c : K) :
    (MonoidAlgebra.single g c : MonoidAlgebra K G) = c • MonoidAlgebra.single g (1 : K) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext x
  by_cases h : x = g <;> simp [h]

private lemma finrank_pos_iff_ne_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) :
    0 < Module.finrank K W ↔ W ≠ ⊥ := by
  rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]

section MatrixCenter

variable {K : Type*} [Field K]

/-- Every matrix commuting with all matrices over a field is a scalar multiple of the identity. -/
theorem matrix_comm_eq_scalar {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) K}
    (hM : ∀ N : Matrix (Fin m) (Fin m) K, N * M = M * N) :
    M = Matrix.scalar (Fin m) (M 0 0) := by
  ext a b
  have h2 := congr_fun (congr_fun (hM (Matrix.single (0 : Fin m) a (1 : K))) 0) a
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    simpa [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same] using h2
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab]
    have h3 := congr_fun (congr_fun (hM (Matrix.single a a (1 : K))) a) b
    rw [Matrix.single_mul_apply_same,
      Matrix.mul_single_apply_of_ne (hbj := Ne.symm hab)] at h3
    simpa using h3

end MatrixCenter

section NormalCayley

/-- A finite subset `S ⊆ G` is a normal Cayley generating set if it is conjugacy-invariant,
symmetric (`s ∈ S → s⁻¹ ∈ S`), and does not contain `1`. -/
structure IsNormalGenSet {G : Type*} [Group G] (S : Finset G) : Prop where
  conj_mem : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S
  inv_mem : ∀ s ∈ S, s⁻¹ ∈ S
  one_notMem : (1 : G) ∉ S

/-- The adjacency relation of `SimpleGraph.mulCayley (S : Set G)` simplifies to `u⁻¹ * v ∈ S`. -/
theorem mulCayley_adj_iff {G : Type*} [Group G] {S : Finset G} (hS : IsNormalGenSet S) (u v : G) :
    (SimpleGraph.mulCayley (S : Set G)).Adj u v ↔ u⁻¹ * v ∈ S := by
  rw [SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have := hS.inv_mem _ h
      simpa [mul_inv_rev] using this
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp only [inv_mul_cancel] at h
    exact hS.one_notMem h

/-- For a normal generating set, `u⁻¹ * v ∈ S ↔ u * v⁻¹ ∈ S`. -/
theorem normalGenSet_inv_mul_iff {G : Type*} [Group G] {S : Finset G} (hS : IsNormalGenSet S)
    (u v : G) : u⁻¹ * v ∈ S ↔ u * v⁻¹ ∈ S := by
  constructor
  · intro h
    have h1 := hS.inv_mem _ h
    have h2 := hS.conj_mem u _ h1
    simpa [mul_assoc, mul_inv_rev] using h2
  · intro h
    have h1 := hS.conj_mem u⁻¹ _ h
    have h2 := hS.inv_mem _ h1
    simpa [mul_assoc, mul_inv_rev] using h2

/-- Linear equivalence between `MonoidAlgebra K G` and `G → K` for finite `G`. -/
noncomputable def monoidAlgebraEquivFun (K G : Type*) [Semiring K] [Fintype G] :
    MonoidAlgebra K G ≃ₗ[K] (G → K) where
  toFun a g := a.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
  left_inv a := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp
  right_inv f := by
    ext g
    simp

/-- The central group-algebra element `z_S = ∑_{s ∈ S} s ∈ K[G]`. -/
noncomputable def cayleyElem (K : Type*) [Field K] {G : Type*} [Group G] (S : Finset G) :
    MonoidAlgebra K G :=
  ∑ s ∈ S, MonoidAlgebra.single s (1 : K)

/-- `cayleyElem K S` lies in the center of `MonoidAlgebra K G`. -/
theorem cayleyElem_comm {G K : Type*} [Group G] [Field K] {S : Finset G} (hS : IsNormalGenSet S)
    (a : MonoidAlgebra K G) :
    a * cayleyElem K S = cayleyElem K S * a := by
  have hsingle : ∀ g : G,
      MonoidAlgebra.single g (1 : K) * cayleyElem K S =
        cayleyElem K S * MonoidAlgebra.single g (1 : K) := by
    intro g
    simp only [cayleyElem, Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
    refine Finset.sum_bij (fun s _ => g * s * g⁻¹)
      (fun s hs => hS.conj_mem g s hs)
      (fun s₁ _ s₂ _ h => by
        have := congr_arg (fun x => g⁻¹ * x * g) h
        simpa [mul_assoc] using this)
      (fun t ht => ⟨g⁻¹ * t * g, by
        have := hS.conj_mem g⁻¹ t ht
        simpa using this, by group⟩)
      (fun s _ => by group)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | single g c =>
    rw [monoidAlgebra_single_eq_smul, smul_mul_assoc, mul_smul_comm, hsingle g]

/-- Left multiplication by `cayleyElem K S` on `K[G]` is conjugate, via `monoidAlgebraEquivFun`,
to the adjacency operator of `SimpleGraph.mulCayley S`. -/
theorem mulLeft_cayleyElem_eq_adjMatrix {G K : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Field K] {S : Finset G} (hS : IsNormalGenSet S)
    [DecidableRel (SimpleGraph.mulCayley (S : Set G)).Adj] (f : MonoidAlgebra K G) :
    monoidAlgebraEquivFun K G (cayleyElem K S * f) =
      ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K).toLin'
        (monoidAlgebraEquivFun K G f) := by
  ext x
  change (cayleyElem K S * f).coeff x =
    ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K *ᵥ (fun y => f.coeff y)) x
  rw [cayleyElem, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hsingle : ∀ s : G, (MonoidAlgebra.single s (1 : K) * f).coeff x = f.coeff (s⁻¹ * x) := by
    intro s
    rw [MonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    rw [Finset.sum_eq_single s]
    · rw [Finsupp.sum_fintype _ _ (by intro; simp)]
      rw [Finset.sum_eq_single (s⁻¹ * x)]
      · simp
      · intro y _ hy
        have : s * y ≠ x := fun h => hy (by rw [← h, inv_mul_cancel_left])
        simp [this]
      · simp
    · intro g _ hg
      simp [Ne.symm hg]
    · simp
  simp_rw [hsingle]
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  symm
  refine Finset.sum_bij (fun y _ => x * y⁻¹)
    (fun y hy => by
      rw [SimpleGraph.mem_neighborFinset, mulCayley_adj_iff hS, normalGenSet_inv_mul_iff hS] at hy
      exact hy)
    (fun y₁ _ y₂ _ h => by
      have := congr_arg (fun z => (x⁻¹ * z)⁻¹) h
      simpa [mul_assoc] using this)
    (fun s hs => ⟨s⁻¹ * x, by
      rw [SimpleGraph.mem_neighborFinset, mulCayley_adj_iff hS, normalGenSet_inv_mul_iff hS]
      simpa [mul_assoc] using hs, by group⟩)
    (fun y _ => by group)

end NormalCayley

section WedderburnBlocks

/-- The Wedderburn–Artin block decomposition of the group algebra `K[G]`. -/
structure GroupAlgebraBlocks (K G : Type*) [Field K] [Group G] where
  r : ℕ
  d : Fin r → ℕ
  hd : ∀ i, NeZero (d i)
  Φ : MonoidAlgebra K G ≃ₐ[K] Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K

/-- Existence of `GroupAlgebraBlocks K G` via Maschke's theorem and Wedderburn–Artin. -/
theorem existsGroupAlgebraBlocks (K G : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [Group G] [Fintype G] : Nonempty (GroupAlgebraBlocks K G) := by
  have hne : NeZero (Nat.card G : K) := by
    rw [neZero_iff, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  have : IsSemisimpleRing (MonoidAlgebra K G) := inferInstance
  have : FiniteDimensional K (MonoidAlgebra K G) :=
    Module.Finite.equiv (monoidAlgebraEquivFun K G).symm
  obtain ⟨r, d, hd, ⟨Φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K G)
  exact ⟨⟨r, d, hd, Φ⟩⟩

namespace GroupAlgebraBlocks

variable {K G : Type*} [Field K] [Group G] (B : GroupAlgebraBlocks K G)

instance (i : Fin B.r) : NeZero (B.d i) := B.hd i

/-- The matrix of `g : G` in block `i`. -/
noncomputable def mat (i : Fin B.r) (g : G) : Matrix (Fin (B.d i)) (Fin (B.d i)) K :=
  B.Φ (MonoidAlgebra.single g (1 : K)) i

/-- The representation of `G` on `Fin (B.d i) → K` coming from block `i`. -/
noncomputable def rep (i : Fin B.r) : Representation K G (Fin (B.d i) → K) where
  toFun g := (B.mat i g).toLin'
  map_one' := by
    change (B.Φ (MonoidAlgebra.single (1 : G) (1 : K)) i).toLin' = 1
    have h1 : (MonoidAlgebra.single (1 : G) (1 : K) : MonoidAlgebra K G) = 1 := rfl
    rw [h1, map_one, Pi.one_apply, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    change (B.Φ (MonoidAlgebra.single (g * h) (1 : K)) i).toLin' =
      (B.Φ (MonoidAlgebra.single g (1 : K)) i).toLin' *
        (B.Φ (MonoidAlgebra.single h (1 : K)) i).toLin'
    have hm : MonoidAlgebra.single (g * h) (1 : K) =
        MonoidAlgebra.single g (1 : K) * MonoidAlgebra.single h (1 : K) := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
    rw [hm, map_mul, Pi.mul_apply, Matrix.toLin'_mul]
    rfl

/-- The character of block `i` is the trace of the `i`-th matrix block. -/
theorem rep_character (i : Fin B.r) (g : G) :
    (B.rep i).character g = Matrix.trace (B.mat i g) := by
  simp [Representation.character, rep, Matrix.trace_toLin'_eq]

/-- Evaluating the character of block `i` at `1` gives `B.d i`. -/
theorem rep_character_one (i : Fin B.r) :
    (B.rep i).character 1 = (B.d i : K) := by
  rw [Representation.char_one, Module.finrank_fin_fun]

/-- The algebra hom of `B.rep i` agrees with projection to block `i`. -/
theorem asAlgebraHom_rep (i : Fin B.r) (a : MonoidAlgebra K G) :
    Representation.asAlgebraHom (B.rep i) a = (B.Φ a i).toLin' := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c =>
    rw [Representation.asAlgebraHom_single, monoidAlgebra_single_eq_smul, map_smul,
      Pi.smul_apply, map_smul]
    rfl

/-- Every block representation `B.rep i` is irreducible. -/
theorem rep_isIrreducible (i : Fin B.r) : (B.rep i).IsIrreducible := by
  have hsub : ∀ W : Subrepresentation (B.rep i), W = ⊥ ∨ W = ⊤ := by
    intro W
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      apply Subrepresentation.toSubmodule_injective
      change W.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      have hne : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        apply Subrepresentation.toSubmodule_injective
        ext x
        change x ∈ W.toSubmodule ↔ x = 0
        exact ⟨fun hx => h x hx, fun hx => hx ▸ W.toSubmodule.zero_mem⟩
      obtain ⟨v, hvW, hv0⟩ := hne
      have hcoord : ∃ b : Fin (B.d i), v b ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (funext h)
      obtain ⟨b, hvb⟩ := hcoord
      let M : Matrix (Fin (B.d i)) (Fin (B.d i)) K :=
        Matrix.of fun r c => if c = b then (v b)⁻¹ * w r else 0
      have hMv : M.toLin' v = w := by
        ext r
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        rw [Finset.sum_eq_single b]
        · simp [mul_assoc, mul_left_comm, inv_mul_cancel₀ hvb]
        · intro c _ hcb; simp [hcb]
        · simp
      let a : MonoidAlgebra K G := B.Φ.symm (Pi.single i M)
      have hW_alg : ∀ x : MonoidAlgebra K G,
          Representation.asAlgebraHom (B.rep i) x v ∈ W.toSubmodule := by
        intro x
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp [W.toSubmodule.zero_mem]
        | add x₁ x₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply]
          exact W.toSubmodule.add_mem h₁ h₂
        | single g c =>
          rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
          exact W.toSubmodule.smul_mem c (W.apply_mem_toSubmodule g hvW)
      have ha : Representation.asAlgebraHom (B.rep i) a v = w := by
        rw [asAlgebraHom_rep, AlgEquiv.apply_symm_apply, Pi.single_eq_same, hMv]
      rw [← ha]
      exact hW_alg a
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := hsub }
  intro h
  have htop : (Pi.single (0 : Fin (B.d i)) (1 : K) : Fin (B.d i) → K) ∈
      (⊤ : Subrepresentation (B.rep i)).toSubmodule := trivial
  rw [← h] at htop
  have h0 : Pi.single (0 : Fin (B.d i)) (1 : K) = (0 : Fin (B.d i) → K) := htop
  have := congr_fun h0 0
  simp at this

/-- Distinct blocks yield non-isomorphic representations. -/
theorem rep_noniso {i j : Fin B.r} (hij : i ≠ j) :
    IsEmpty (Representation.Equiv (B.rep i) (B.rep j)) := by
  refine ⟨fun e => ?_⟩
  let a : MonoidAlgebra K G := B.Φ.symm (Pi.single i (1 : Matrix (Fin (B.d i)) (Fin (B.d i)) K))
  have hint : ∀ x : MonoidAlgebra K G, ∀ v : Fin (B.d i) → K,
      e (Representation.asAlgebraHom (B.rep i) x v) =
        Representation.asAlgebraHom (B.rep j) x (e v) := by
    intro x v
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
    | single g c =>
      simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul]
      congr 1
      have hcomm := congr_arg (fun f : (Fin (B.d i) → K) →ₗ[K] (Fin (B.d j) → K) => f v)
        (e.toIntertwiningMap.isIntertwining' g)
      simpa using hcomm
  have h0 := hint a (Pi.single (0 : Fin (B.d i)) (1 : K))
  rw [asAlgebraHom_rep, asAlgebraHom_rep, AlgEquiv.apply_symm_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Matrix.toLin'_one,
    LinearMap.id_apply, map_zero, LinearMap.zero_apply] at h0
  have heq : Pi.single (0 : Fin (B.d i)) (1 : K) = (0 : Fin (B.d i) → K) :=
    e.toLinearEquiv.injective (h0.trans (map_zero e.toLinearEquiv).symm)
  have := congr_fun heq 0
  simp at this

/-- Orthonormality of block characters. -/
theorem block_char_orthonormal [IsAlgClosed K] [CharZero K] [Fintype G] (i j : Fin B.r) :
    (Fintype.card G : K)⁻¹ * ∑ g : G, (B.rep i).character g * (B.rep j).character g⁻¹ =
      if i = j then 1 else 0 := by
  have : (B.rep i).IsIrreducible := B.rep_isIrreducible i
  have : (B.rep j).IsIrreducible := B.rep_isIrreducible j
  have hne : (Nat.card G : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  let : Invertible (Nat.card G : K) := invertibleOfNonzero hne
  have h := Representation.char_orthonormal (B.rep i) (B.rep j)
  rw [Nat.card_eq_fintype_card] at h
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp [Nonempty.intro (Representation.Equiv.refl (B.rep i))]
  · have : IsEmpty (Representation.Equiv (B.rep j) (B.rep i)) := B.rep_noniso (Ne.symm hij)
    simp [hij, not_nonempty_iff.mpr this]

/-- Sum of squared block dimensions equals `|G|`. -/
theorem sum_dim_sq [Fintype G] : ∑ i : Fin B.r, (B.d i) ^ 2 = Fintype.card G := by
  have h1 : Module.finrank K (MonoidAlgebra K G) = Fintype.card G := by
    rw [LinearEquiv.finrank_eq (monoidAlgebraEquivFun K G), Module.finrank_fintype_fun_eq_card]
  have h2 : Module.finrank K (Π i : Fin B.r, Matrix (Fin (B.d i)) (Fin (B.d i)) K) =
      ∑ i : Fin B.r, (B.d i) ^ 2 := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  rw [← h2, ← LinearEquiv.finrank_eq B.Φ.toLinearEquiv, h1]

private lemma pi_single_mul_single_same {r : ℕ} {M : Fin r → Type*}
    [∀ i, NonUnitalNonAssocSemiring (M i)] (i : Fin r) (x y : M i) :
    (Pi.single i x : Π k, M k) * Pi.single i y = Pi.single i (x * y) := by
  ext k
  by_cases h : k = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma pi_single_mul_single_of_ne {r : ℕ} {M : Fin r → Type*}
    [∀ i, NonUnitalNonAssocSemiring (M i)] {i j : Fin r} (hij : i ≠ j) (x : M i) (y : M j) :
    (Pi.single i x : Π k, M k) * Pi.single j y = 0 := by
  ext k
  by_cases h : k = i
  · subst h; simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne h]

/-- Every finite-dimensional representation of `G` has character equal to an `ℕ`-linear
combination of the block characters (explicit Morita matrix-unit splitting). -/
theorem character_eq_sum_nat {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (σ : Representation K G V) :
    ∃ m : Fin B.r → ℕ, ∀ g : G, σ.character g = ∑ i : Fin B.r, (m i : K) * (B.rep i).character g := by
  let f := Representation.asAlgebraHom σ
  let E : ∀ (i : Fin B.r), Fin (B.d i) → Fin (B.d i) → Module.End K V :=
    fun i a b => f (B.Φ.symm (Pi.single i (Matrix.single a b (1 : K))))
  have hE_mul_same : ∀ (i : Fin B.r) (a b e : Fin (B.d i)),
      E i a b * E i b e = E i a e := by
    intro i a b e
    simp only [E, ← map_mul, pi_single_mul_single_same, Matrix.single_mul_single_same, mul_one]
  have hE_mul_ne_idx : ∀ {i j : Fin B.r}, i ≠ j → ∀ a b c e, E i a b * E j c e = 0 := by
    intro i j hij a b c e
    simp only [E, ← map_mul, pi_single_mul_single_of_ne hij, map_zero]
  have hE_mul_ne_mid : ∀ (i : Fin B.r) (a : Fin (B.d i)) {b c : Fin (B.d i)}, b ≠ c →
      ∀ e, E i a b * E i c e = 0 := by
    intro i a b c hbc e
    simp only [E, ← map_mul, pi_single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hbc,
      Pi.single_zero, map_zero]
  have hE_sum : ∑ i : Fin B.r, ∑ a : Fin (B.d i), E i a a = 1 := by
    simp only [E, ← map_sum]
    have h1 : ∀ i : Fin B.r,
        ∑ a : Fin (B.d i), (Pi.single i (Matrix.single a a (1 : K)) :
          Π k : Fin B.r, Matrix (Fin (B.d k)) (Fin (B.d k)) K) =
          Pi.single i (1 : Matrix (Fin (B.d i)) (Fin (B.d i)) K) := by
      intro i
      ext k r c
      simp only [Finset.sum_apply, Matrix.sum_apply]
      by_cases hik : k = i
      · subst hik
        simp only [Pi.single_eq_same, Matrix.one_apply]
        rw [Finset.sum_eq_single r]
        · by_cases hrc : r = c
          · subst hrc; simp
          · simp [hrc]
        · intro a _ har; simp [har]
        · simp
      · simp [Pi.single_eq_of_ne hik]
    simp_rw [h1]
    have h2 : ∑ i : Fin B.r, (Pi.single i (1 : Matrix (Fin (B.d i)) (Fin (B.d i)) K) :
        Π k : Fin B.r, Matrix (Fin (B.d k)) (Fin (B.d k)) K) = 1 := by
      ext k r c
      simp only [Finset.sum_apply, Matrix.sum_apply, Pi.one_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · simp
    rw [h2, map_one, map_one]
  let W : Fin B.r → Submodule K V := fun i => LinearMap.range (E i 0 0)
  have hE_mem : ∀ (i : Fin B.r) (a : Fin (B.d i)) (v : V), E i 0 a v ∈ W i := by
    intro i a v
    refine ⟨E i 0 a v, ?_⟩
    change (E i 0 0 * E i 0 a) v = E i 0 a v
    rw [hE_mul_same]
  have hE00_fix : ∀ (i : Fin B.r) (w : W i), E i 0 0 w.1 = w.1 := by
    intro i w
    obtain ⟨u, hu⟩ := w.2
    rw [← hu]
    change (E i 0 0 * E i 0 0) u = E i 0 0 u
    rw [hE_mul_same]
  let Ψ : (Π i : Fin B.r, Fin (B.d i) → W i) ≃ₗ[K] V :=
    { toFun := fun u => ∑ i : Fin B.r, ∑ a : Fin (B.d i), E i a 0 (u i a).1
      map_add' := fun u₁ u₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum]
      invFun := fun v i a => ⟨E i 0 a v, hE_mem i a v⟩
      left_inv := fun u => by
        ext i a
        simp only [map_sum]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single a]
          · change (E i 0 a * E i a 0) (u i a).1 = (u i a).1
            rw [hE_mul_same, hE00_fix]
          · intro b _ hba
            change (E i 0 a * E i b 0) (u i b).1 = 0
            rw [hE_mul_ne_mid i 0 (Ne.symm hba) 0]; rfl
          · simp
        · intro j _ hji
          apply Finset.sum_eq_zero
          intro b _
          change (E i 0 a * E j b 0) (u j b).1 = 0
          rw [hE_mul_ne_idx (Ne.symm hji)]; rfl
        · simp
      right_inv := fun v => by
        simp only []
        have hstep : ∀ i : Fin B.r, ∀ a : Fin (B.d i), E i a 0 (E i 0 a v) = E i a a v := by
          intro i a
          change (E i a 0 * E i 0 a) v = E i a a v
          rw [hE_mul_same]
        simp_rw [hstep]
        have := congr_arg (fun T : Module.End K V => T v) hE_sum
        simpa [LinearMap.sum_apply] using this }
  refine ⟨fun i => Module.finrank K (W i), fun g => ?_⟩
  have hsingle_decomp : MonoidAlgebra.single g (1 : K) =
      B.Φ.symm (∑ i : Fin B.r, ∑ a : Fin (B.d i), ∑ b : Fin (B.d i),
        B.mat i g a b • Pi.single i (Matrix.single a b (1 : K))) := by
    apply B.Φ.injective
    rw [AlgEquiv.apply_symm_apply]
    ext i a b
    simp only [mat, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · simp
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro b' _; simp [ha']
      · simp
    · intro j _ hji
      apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro b' _
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  have hσg : σ g = ∑ i : Fin B.r, ∑ a : Fin (B.d i), ∑ b : Fin (B.d i),
      B.mat i g a b • E i a b := by
    rw [← Representation.asAlgebraHom_single_one σ g]
    conv_lhs => rw [hsingle_decomp]
    simp [f, E]
  have hconj : ∀ u : Π i : Fin B.r, Fin (B.d i) → W i, ∀ i a,
      (Ψ.symm (σ g (Ψ u))) i a = ∑ b : Fin (B.d i), B.mat i g a b • u i b := by
    intro u i a
    ext
    change E i 0 a (σ g (∑ j, ∑ c, E j c 0 (u j c).1)) =
      (∑ b : Fin (B.d i), B.mat i g a b • u i b).1
    have hstep : ∀ (j : Fin B.r) (c : Fin (B.d j)) (v : W j),
        E i 0 a (σ g (E j c 0 v.1)) = if h : j = i then B.mat i g a (h ▸ c) • (h ▸ v).1 else 0 := by
      intro j c v
      rw [hσg]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · by_cases hji : j = i
          · subst hji
            simp only [↓reduceDIte]
            rw [Finset.sum_eq_single c]
            · congr 1
              change (E j 0 a * (E j a c * E j c 0)) v.1 = v.1
              rw [hE_mul_same, hE_mul_same, hE00_fix]
            · intro b _ hbc
              have h0 : E j 0 a (E j a b (E j c 0 v.1)) = 0 := by
                change (E j 0 a * (E j a b * E j c 0)) v.1 = 0
                rw [hE_mul_ne_mid j a hbc 0]; simp
              simp [h0]
            · simp
          · simp only [hji, ↓reduceDIte]
            apply Finset.sum_eq_zero; intro b _
            have h0 : E i 0 a (E i a b (E j c 0 v.1)) = 0 := by
              change (E i 0 a * (E i a b * E j c 0)) v.1 = 0
              rw [hE_mul_ne_idx (Ne.symm hji)]; simp
            simp [h0]
        · intro a' _ ha'
          apply Finset.sum_eq_zero; intro b _
          have h0 : E i 0 a (E i a' b (E j c 0 v.1)) = 0 := by
            change ((E i 0 a * E i a' b) * E j c 0) v.1 = 0
            rw [hE_mul_ne_mid i 0 (Ne.symm ha') b]; simp
          simp [h0]
        · simp
      · intro k _ hki
        apply Finset.sum_eq_zero; intro a' _
        apply Finset.sum_eq_zero; intro b _
        have h0 : E i 0 a (E k a' b (E j c 0 v.1)) = 0 := by
          change ((E i 0 a * E k a' b) * E j c 0) v.1 = 0
          rw [hE_mul_ne_idx (Ne.symm hki)]; simp
        simp [h0]
      · simp
    simp only [map_sum, Submodule.coe_sum, Submodule.coe_smul]
    simp_rw [hstep]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · simp
  let T : Module.End K (Π i : Fin B.r, Fin (B.d i) → W i) :=
    Ψ.symm.toLinearMap ∘ₗ σ g ∘ₗ Ψ.toLinearMap
  have htr : σ.character g = LinearMap.trace K _ T := by
    rw [Representation.character]
    exact (LinearMap.trace_conj' (σ g) Ψ.symm).symm
  rw [htr]
  let bW : ∀ i : Fin B.r, Module.Basis (Fin (Module.finrank K (W i))) K (W i) :=
    fun i => Module.finBasis K (W i)
  let bInner : ∀ i : Fin B.r, Module.Basis (Fin (B.d i) × Fin (Module.finrank K (W i))) K
      (Fin (B.d i) → W i) :=
    fun i => (Pi.basis fun _ : Fin (B.d i) => bW i).reindex
      (Equiv.sigmaEquivProd (Fin (B.d i)) (Fin (Module.finrank K (W i))))
  let bAll : Module.Basis (Σ i : Fin B.r, Fin (B.d i) × Fin (Module.finrank K (W i))) K
      (Π i : Fin B.r, Fin (B.d i) → W i) :=
    Pi.basis bInner
  rw [LinearMap.trace_eq_matrix_trace K bAll T, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.rep_character, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hentry : ∀ t : Fin (Module.finrank K (W i)),
      LinearMap.toMatrix bAll bAll T ⟨i, (a, t)⟩ ⟨i, (a, t)⟩ = B.mat i g a a := by
    intro t
    rw [LinearMap.toMatrix_apply]
    have hb_apply : bAll ⟨i, (a, t)⟩ = Pi.single i (Pi.single a (bW i t)) := by
      ext j c
      simp only [bAll, bInner, Pi.basis_apply, Module.Basis.reindex_apply,
        Equiv.sigmaEquivProd_symm_apply]
    have hT : T (bAll ⟨i, (a, t)⟩) =
        Pi.single i (fun r => B.mat i g r a • bW i t) := by
      ext j r
      change ((Ψ.symm (σ g (Ψ (bAll ⟨i, (a, t)⟩)))) j r).1 = _
      rw [hconj, hb_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · simp
      · simp [Pi.single_eq_of_ne hji]
    rw [hT]
    simp only [bAll, bInner, Pi.basis_repr, Module.Basis.repr_reindex_apply,
      Equiv.sigmaEquivProd_symm_apply, Pi.single_eq_same, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  simp_rw [hentry]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- A `K`-valued function on `G` is a virtual character if it is a `ℤ`-linear combination of
block characters. -/
def IsVirtualCharacter (ψ : G → K) : Prop :=
  ∃ (m : Fin B.r → ℤ), ∀ g : G, ψ g = ∑ i : Fin B.r, (m i : K) * (B.rep i).character g

/-- Every actual finite-dimensional representation character is a virtual character. -/
theorem isVirtualCharacter_of_rep {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (σ : Representation K G V) : B.IsVirtualCharacter σ.character := by
  obtain ⟨m, hm⟩ := B.character_eq_sum_nat σ
  exact ⟨fun i => (m i : ℤ), fun g => by simpa using hm g⟩

/-- Virtual characters are closed under `ℤ`-linear combinations. -/
theorem isVirtualCharacter_sum_zsmul {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (ψ : ι → G → K) (hψ : ∀ a ∈ s, B.IsVirtualCharacter (ψ a)) :
    B.IsVirtualCharacter (fun g => ∑ a ∈ s, (c a : K) * ψ a g) := by
  classical
  choose m hm using fun a : s => hψ a.1 a.2
  refine ⟨fun i => ∑ a ∈ s.attach, c a.1 * m a i, fun g => ?_⟩
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hm a g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Inner product of two virtual characters given by integer multiplicities. -/
theorem inner_eq_sum_mul [IsAlgClosed K] [CharZero K] [Fintype G]
    {m₁ m₂ : Fin B.r → ℤ} {ψ₁ ψ₂ : G → K}
    (h₁ : ∀ g, ψ₁ g = ∑ i, (m₁ i : K) * (B.rep i).character g)
    (h₂ : ∀ g, ψ₂ g = ∑ j, (m₂ j : K) * (B.rep j).character g) :
    (Fintype.card G : K)⁻¹ * ∑ g : G, ψ₁ g * ψ₂ g⁻¹ =
      ∑ i : Fin B.r, (m₁ i : K) * (m₂ i : K) := by
  have hexp : ∑ g : G, ψ₁ g * ψ₂ g⁻¹ =
      ∑ i : Fin B.r, ∑ j : Fin B.r, (m₁ i : K) * (m₂ j : K) *
        ∑ g : G, (B.rep i).character g * (B.rep j).character g⁻¹ := by
    calc ∑ g : G, ψ₁ g * ψ₂ g⁻¹
        = ∑ g : G, (∑ i, (m₁ i : K) * (B.rep i).character g) *
            (∑ j, (m₂ j : K) * (B.rep j).character g⁻¹) := by
              refine Finset.sum_congr rfl fun g _ => by rw [h₁ g, h₂ g⁻¹]
      _ = ∑ g : G, ∑ i : Fin B.r, ∑ j : Fin B.r,
            (m₁ i : K) * (m₂ j : K) * ((B.rep i).character g * (B.rep j).character g⁻¹) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin B.r, ∑ j : Fin B.r, ∑ g : G,
            (m₁ i : K) * (m₂ j : K) * ((B.rep i).character g * (B.rep j).character g⁻¹) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have hterm : ∀ j : Fin B.r,
      (Fintype.card G : K)⁻¹ *
        ((m₁ i : K) * (m₂ j : K) * ∑ g : G, (B.rep i).character g * (B.rep j).character g⁻¹) =
      if i = j then (m₁ i : K) * (m₂ i : K) else 0 := by
    intro j
    have hortho := B.block_char_orthonormal i j
    calc (Fintype.card G : K)⁻¹ *
          ((m₁ i : K) * (m₂ j : K) * ∑ g : G, (B.rep i).character g * (B.rep j).character g⁻¹)
        = (m₁ i : K) * (m₂ j : K) *
            ((Fintype.card G : K)⁻¹ * ∑ g : G, (B.rep i).character g * (B.rep j).character g⁻¹) := by
          ring
      _ = (m₁ i : K) * (m₂ j : K) * (if i = j then 1 else 0) := by rw [hortho]
      _ = if i = j then (m₁ i : K) * (m₂ i : K) else 0 := by split_ifs with h <;> simp [h]
  simp_rw [hterm]
  simp

/-- Any virtual character of unit norm and positive integer value at `1` equals the character
of a unique irreducible block `i : Fin B.r`. -/
theorem virtual_character_is_irrep [IsAlgClosed K] [CharZero K] [Fintype G]
    {ψ : G → K} (hψ : B.IsVirtualCharacter ψ)
    (hnorm : (Fintype.card G : K)⁻¹ * ∑ g : G, ψ g * ψ g⁻¹ = 1)
    {deg : ℕ} (hdeg_pos : 0 < deg) (hdeg : ψ 1 = (deg : K)) :
    ∃! i : Fin B.r, ∀ g : G, ψ g = (B.rep i).character g := by
  obtain ⟨m, hm⟩ := hψ
  have hsqK : (∑ i : Fin B.r, (m i : K) * (m i : K)) = 1 := by
    rw [← B.inner_eq_sum_mul hm hm, hnorm]
  have hsqZ : (∑ i : Fin B.r, m i ^ 2) = 1 := by
    have : ((∑ i : Fin B.r, m i ^ 2 : ℤ) : K) = (1 : K) := by
      simpa [sq] using hsqK
    exact_mod_cast this
  have hnonneg : ∀ i : Fin B.r, 0 ≤ m i ^ 2 := fun i => sq_nonneg (m i)
  have hex : ∃ i₀ : Fin B.r, m i₀ ^ 2 = 1 ∧ ∀ j : Fin B.r, j ≠ i₀ → m j = 0 := by
    have hpos : ∃ i₀ : Fin B.r, 0 < m i₀ ^ 2 := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin B.r, m i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hnonneg i)
      omega
    obtain ⟨i₀, hi₀⟩ := hpos
    have hsplit : m i₀ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, m j ^ 2 = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun j => m j ^ 2) (Finset.mem_univ i₀), hsqZ]
    have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, m j ^ 2 :=
      Finset.sum_nonneg fun j _ => hnonneg j
    have hi₀_eq : m i₀ ^ 2 = 1 := by omega
    have hrest_zero : ∑ j ∈ Finset.univ.erase i₀, m j ^ 2 = 0 := by omega
    refine ⟨i₀, hi₀_eq, fun j hji => ?_⟩
    have hj_sq : m j ^ 2 = 0 := by
      have hle := Finset.single_le_sum (fun x _ => hnonneg x)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      linarith [hnonneg j]
    exact sq_eq_zero_iff.mp hj_sq
  obtain ⟨i₀, hi₀_sq, hrest⟩ := hex
  have hmi₀ : m i₀ = 1 ∨ m i₀ = -1 := by
    have : (m i₀ - 1) * (m i₀ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  have hval : ∀ g, ψ g = (m i₀ : K) * (B.rep i₀).character g := by
    intro g
    rw [hm g, Finset.sum_eq_single i₀]
    · intro j _ hji; simp [hrest j hji]
    · simp
  have hm1 : m i₀ = 1 := by
    rcases hmi₀ with h | h
    · exact h
    · exfalso
      have h1 := hval 1
      rw [hdeg, h, Int.cast_neg, Int.cast_one, neg_one_mul, B.rep_character_one] at h1
      have hsum : ((deg + B.d i₀ : ℕ) : K) = 0 := by
        push_cast; linear_combination h1
      have hsum0 : deg + B.d i₀ = 0 := by exact_mod_cast hsum
      omega
  refine ⟨i₀, fun g => by rw [hval g, hm1, Int.cast_one, one_mul], fun j hj => ?_⟩
  by_contra hji
  have h1 := B.block_char_orthonormal i₀ j
  have h2 := B.block_char_orthonormal i₀ i₀
  have heq : ∀ g, (B.rep j).character g = (B.rep i₀).character g := fun g => by
    rw [← hj g, hval g, hm1, Int.cast_one, one_mul]
  simp_rw [heq] at h1
  rw [h2] at h1
  simp [Ne.symm hji] at h1

/-- The eigenvalue scalar attached to block `i` for a normal generating set `S`. -/
noncomputable def blockEig (S : Finset G) (i : Fin B.r) : K :=
  (B.d i : K)⁻¹ * ∑ s ∈ S, (B.rep i).character s

/-- On block `i`, `B.Φ (cayleyElem K S)` is the scalar matrix `blockEig S i • 1`. -/
theorem phi_cayleyElem_eq_scalar [CharZero K] {S : Finset G} (hS : IsNormalGenSet S) (i : Fin B.r) :
    B.Φ (cayleyElem K S) i = Matrix.scalar (Fin (B.d i)) (B.blockEig S i) := by
  have hcomm : ∀ N : Matrix (Fin (B.d i)) (Fin (B.d i)) K,
      N * B.Φ (cayleyElem K S) i = B.Φ (cayleyElem K S) i * N := by
    intro N
    have h := congr_arg (fun x => B.Φ x i) (cayleyElem_comm (K := K) hS (B.Φ.symm (Pi.single i N)))
    simpa [map_mul, AlgEquiv.apply_symm_apply, Pi.single_eq_same] using h
  have hsc := matrix_comm_eq_scalar hcomm
  set c : K := B.Φ (cayleyElem K S) i 0 0
  have htr : Matrix.trace (B.Φ (cayleyElem K S) i) = (B.d i : K) * c := by
    rw [hsc]
    simp [Matrix.trace, Matrix.scalar_apply, Finset.sum_const, nsmul_eq_mul]
  have htr2 : Matrix.trace (B.Φ (cayleyElem K S) i) = ∑ s ∈ S, (B.rep i).character s := by
    simp only [cayleyElem, map_sum, Finset.sum_apply, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [B.rep_character]; rfl
  have hd_ne : (B.d i : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact NeZero.ne (B.d i)
  have hc : c = B.blockEig S i := by
    rw [blockEig, ← htr2, htr, inv_mul_cancel_left₀ hd_ne]
  rwa [← hc]

/-- Exact eigenspace dimension of `(mulCayley S).adjMatrix K` in terms of the Wedderburn blocks. -/
theorem cayley_eigenspace_finrank [CharZero K] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : IsNormalGenSet S)
    [DecidableRel (SimpleGraph.mulCayley (S : Set G)).Adj] (μ : K) :
    letI := Classical.decEq K
    Module.finrank K
        (Module.End.eigenspace ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K).toLin' μ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin B.r => B.blockEig S i = μ), (B.d i) ^ 2 := by
  classical
  let e : MonoidAlgebra K G ≃ₗ[K] (G → K) := monoidAlgebraEquivFun K G
  let A : Module.End K (G → K) := ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K).toLin'
  let L : Module.End K (MonoidAlgebra K G) := LinearMap.mulLeft K (cayleyElem K S)
  let R : Module.End K (Π i : Fin B.r, Matrix (Fin (B.d i)) (Fin (B.d i)) K) :=
    LinearMap.mulLeft K (B.Φ (cayleyElem K S))
  have hEA : ∀ f, e (L f) = A (e f) := fun f => mulLeft_cayleyElem_eq_adjMatrix hS f
  have hPhi : ∀ f, B.Φ (L f) = R (B.Φ f) := fun f => map_mul B.Φ (cayleyElem K S) f
  let eq1 : Module.End.eigenspace L μ ≃ₗ[K] Module.End.eigenspace A μ :=
    { toFun := fun v => ⟨e v.1, by
        rw [Module.End.mem_eigenspace_iff]
        rw [← hEA, Module.End.mem_eigenspace_iff.mp v.2, map_smul]⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
      invFun := fun v => ⟨e.symm v.1, by
        rw [Module.End.mem_eigenspace_iff]
        apply e.injective
        rw [hEA, LinearEquiv.apply_symm_apply, Module.End.mem_eigenspace_iff.mp v.2, map_smul,
          LinearEquiv.apply_symm_apply]⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1) }
  let eq2 : Module.End.eigenspace L μ ≃ₗ[K] Module.End.eigenspace R μ :=
    { toFun := fun v => ⟨B.Φ v.1, by
        rw [Module.End.mem_eigenspace_iff]
        rw [← hPhi, Module.End.mem_eigenspace_iff.mp v.2, map_smul]⟩
      map_add' := fun _ _ => Subtype.ext (map_add B.Φ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul B.Φ _ _)
      invFun := fun v => ⟨B.Φ.symm v.1, by
        rw [Module.End.mem_eigenspace_iff]
        apply B.Φ.injective
        rw [hPhi, AlgEquiv.apply_symm_apply, Module.End.mem_eigenspace_iff.mp v.2, map_smul,
          AlgEquiv.apply_symm_apply]⟩
      left_inv := fun v => Subtype.ext (B.Φ.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (B.Φ.apply_symm_apply v.1) }
  rw [← LinearEquiv.finrank_eq eq1, LinearEquiv.finrank_eq eq2]
  have hR_apply : ∀ (v : Π i : Fin B.r, Matrix (Fin (B.d i)) (Fin (B.d i)) K) (i : Fin B.r),
      R v i = B.blockEig S i • v i := by
    intro v i
    change (B.Φ (cayleyElem K S) * v) i = B.blockEig S i • v i
    rw [Pi.mul_apply, B.phi_cayleyElem_eq_scalar hS i, Matrix.scalar_apply]
    ext a b
    rw [Matrix.diagonal_mul]
    simp [smul_eq_mul]
  let idx := {i : Fin B.r // B.blockEig S i = μ}
  let eq3 : Module.End.eigenspace R μ ≃ₗ[K]
      Π i : idx, Matrix (Fin (B.d i.1)) (Fin (B.d i.1)) K :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun i => if h : B.blockEig S i = μ then w ⟨i, h⟩ else 0, by
        rw [Module.End.mem_eigenspace_iff]
        ext i a b
        rw [hR_apply]
        by_cases h : B.blockEig S i = μ
        · simp [h]
        · simp [h]⟩
      left_inv := fun v => by
        ext i a b
        by_cases h : B.blockEig S i = μ
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hv := congr_fun (Module.End.mem_eigenspace_iff.mp v.2) i
          rw [hR_apply, Pi.smul_apply] at hv
          have hsub : (B.blockEig S i - μ) • v.1 i = 0 := by
            rw [sub_smul, hv, sub_self]
          have h0 : v.1 i = 0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h)
          rw [h0]
      right_inv := fun w => by
        ext ⟨i, hi⟩ a b
        simp [hi] }
  rw [LinearEquiv.finrank_eq eq3, Module.finrank_pi_fintype]
  have hsum_sub :
      (∑ i : idx, Module.finrank K (Matrix (Fin (B.d i.1)) (Fin (B.d i.1)) K)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin B.r => B.blockEig S i = μ),
          Module.finrank K (Matrix (Fin (B.d i)) (Fin (B.d i)) K) := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun i : Fin B.r => B.blockEig S i = μ))
      (p := fun i => B.blockEig S i = μ) (fun i => by simp)]
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

/-- Exact eigenvalue characterization for `(mulCayley S).adjMatrix K`. -/
theorem cayley_hasEigenvalue_iff [CharZero K] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : IsNormalGenSet S)
    [DecidableRel (SimpleGraph.mulCayley (S : Set G)).Adj] (μ : K) :
    Module.End.HasEigenvalue ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K).toLin' μ ↔
      ∃ i : Fin B.r, B.blockEig S i = μ := by
  classical
  rw [Module.End.hasEigenvalue_iff, ← finrank_pos_iff_ne_bot, B.cayley_eigenspace_finrank hS μ]
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have hempty : Finset.univ.filter (fun i : Fin B.r => B.blockEig S i = μ) = ∅ := by
      ext i; simp [h i]
    rw [hempty, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨i, hi⟩
    have hdi : 0 < (B.d i) ^ 2 := by
      have : 0 < B.d i := Nat.pos_of_ne_zero (NeZero.ne (B.d i))
      positivity
    exact lt_of_lt_of_le hdi
      (Finset.single_le_sum (f := fun j : Fin B.r => (B.d j) ^ 2)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

private lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] (L : List α) (h : L.Nodup)
    (f : α → ℕ) : ∑ p ∈ L.toFinset, f p = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.map_cons, List.sum_cons,
      ih h.2]

/-- **Complete-family Normal Cayley Spectrum Theorem.**
Given a duplicate-free list `L` of pairwise orthogonal unit-norm virtual characters
of `G` with positive integer degrees `deg p` whose squared degrees sum to `|G|`,
these characters exhaust all irreducible characters of `G`, and the spectrum of
`SimpleGraph.mulCayley (S : Set G)` (both eigenvalues and exact eigenspace dimensions)
is completely determined by `L`. -/
theorem cayley_spectrum_of_complete_family [IsAlgClosed K] [CharZero K] [Fintype G] [DecidableEq G]
    {α : Type*} [DecidableEq α]
    {S : Finset G} (hS : IsNormalGenSet S)
    [DecidableRel (SimpleGraph.mulCayley (S : Set G)).Adj]
    (L : List α) (hL_nodup : L.Nodup)
    (deg : α → ℕ) (chi : α → G → K)
    (hvirt : ∀ p ∈ L, B.IsVirtualCharacter (chi p))
    (hdeg_pos : ∀ p ∈ L, 0 < deg p)
    (hdeg_val : ∀ p ∈ L, chi p 1 = (deg p : K))
    (hortho : ∀ p ∈ L, ∀ q ∈ L,
      (Fintype.card G : K)⁻¹ * ∑ g : G, chi p g * chi q g⁻¹ = if p = q then 1 else 0)
    (hsum_sq : (L.map fun p => (deg p) ^ 2).sum = Fintype.card G) :
    (∀ μ : K,
      Module.End.HasEigenvalue ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K).toLin' μ ↔
        ∃ p ∈ L, (deg p : K)⁻¹ * ∑ s ∈ S, chi p s = μ) ∧
    (∀ μ : K,
      letI := Classical.decEq K
      Module.finrank K
          (Module.End.eigenspace ((SimpleGraph.mulCayley (S : Set G)).adjMatrix K).toLin' μ) =
        ((L.filter fun p => decide ((deg p : K)⁻¹ * ∑ s ∈ S, chi p s = μ)).map
          fun p => (deg p) ^ 2).sum) := by
  classical
  have hex : ∀ p : {p // p ∈ L}, ∃! i : Fin B.r, ∀ g : G, chi p.1 g = (B.rep i).character g :=
    fun p => B.virtual_character_is_irrep (hvirt p.1 p.2)
      (by simpa using hortho p.1 p.2 p.1 p.2) (hdeg_pos p.1 p.2) (hdeg_val p.1 p.2)
  choose idx hidx _ using hex
  have hdeg_eq : ∀ p : {p // p ∈ L}, B.d (idx p) = deg p.1 := by
    intro p
    have h1 := hidx p 1
    rw [hdeg_val p.1 p.2, B.rep_character_one] at h1
    exact_mod_cast h1.symm
  have hidx_inj : Function.Injective idx := by
    intro p q hpq
    by_contra hne
    have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    have h1 := hortho p.1 p.2 q.1 q.2
    simp only [hne', ↓reduceIte] at h1
    have h2 : (Fintype.card G : K)⁻¹ * ∑ g : G, chi p.1 g * chi q.1 g⁻¹ = 1 := by
      have hsum : ∑ g : G, chi p.1 g * chi q.1 g⁻¹ =
          ∑ g : G, (B.rep (idx q)).character g * (B.rep (idx q)).character g⁻¹ :=
        Finset.sum_congr rfl fun g _ => by rw [hidx p g, hidx q g⁻¹, hpq]
      rw [hsum]
      simpa using B.block_char_orthonormal (idx q) (idx q)
    rw [h2] at h1
    exact one_ne_zero h1
  have hL_toFinset_sum : ∑ p ∈ L.toFinset, (deg p) ^ 2 = Fintype.card G := by
    rw [sum_toFinset_of_nodup L hL_nodup, hsum_sq]
  have himg_sum : ∑ i ∈ Finset.univ.image idx, (B.d i) ^ 2 = ∑ i : Fin B.r, (B.d i) ^ 2 := by
    rw [Finset.sum_image (fun p _ q _ h => hidx_inj h), B.sum_dim_sq]
    have hsub_sum : ∑ p : {p // p ∈ L}, (B.d (idx p)) ^ 2 = ∑ p ∈ L.toFinset, (deg p) ^ 2 := by
      simp_rw [hdeg_eq]
      rw [Finset.sum_subtype L.toFinset (p := fun p => p ∈ L) (fun p => by simp)]
    rw [hsub_sum, hL_toFinset_sum]
  have hidx_surj : Function.Surjective idx := by
    intro i
    by_contra hi
    have hnot : i ∉ Finset.univ.image idx := by
      simpa [Finset.mem_image] using hi
    have hlt : ∑ j ∈ Finset.univ.image idx, (B.d j) ^ 2 < ∑ j : Fin B.r, (B.d j) ^ 2 := by
      have hsub : Finset.univ.image idx ⊆ Finset.univ.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun hji => hnot (hji ▸ hj), Finset.mem_univ j⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun j => (B.d j) ^ 2)
      have hadd := Finset.add_sum_erase Finset.univ (fun j => (B.d j) ^ 2) (Finset.mem_univ i)
      have hpos : 0 < (B.d i) ^ 2 := by
        have := Nat.pos_of_ne_zero (NeZero.ne (B.d i)); positivity
      omega
    exact lt_irrefl _ (himg_sum ▸ hlt)
  let e : {p // p ∈ L} ≃ Fin B.r := Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩
  have he_apply : ∀ p : {p // p ∈ L}, e p = idx p := fun _ => rfl
  have heig_eq : ∀ p : {p // p ∈ L},
      B.blockEig S (e p) = (deg p.1 : K)⁻¹ * ∑ s ∈ S, chi p.1 s := by
    intro p
    rw [he_apply p, blockEig]
    congr 1
    · rw [hdeg_eq p]
    · exact Finset.sum_congr rfl fun s _ => (hidx p s).symm
  constructor
  · intro μ
    rw [B.cayley_hasEigenvalue_iff hS μ]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨(e.symm i).1, (e.symm i).2, ?_⟩
      rw [← heig_eq (e.symm i), Equiv.apply_symm_apply, hi]
    · rintro ⟨p, hp, hμ⟩
      exact ⟨e ⟨p, hp⟩, by rw [heig_eq ⟨p, hp⟩, hμ]⟩
  · intro μ
    rw [B.cayley_eigenspace_finrank hS μ]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin B.r => B.blockEig S i = μ), (B.d i) ^ 2 =
        ∑ p : {p // p ∈ L}, if (deg p.1 : K)⁻¹ * ∑ s ∈ S, chi p.1 s = μ then (deg p.1) ^ 2 else 0 := by
      rw [Finset.sum_filter, ← e.sum_comp]
      refine Finset.sum_congr rfl fun p _ => by
        rw [heig_eq p, show B.d (e p) = deg p.1 from hdeg_eq p]
    rw [h1]
    have h2 : (∑ p : {p // p ∈ L},
          if (deg p.1 : K)⁻¹ * ∑ s ∈ S, chi p.1 s = μ then (deg p.1) ^ 2 else 0) =
        ∑ p ∈ L.toFinset.filter (fun p => (deg p : K)⁻¹ * ∑ s ∈ S, chi p s = μ), (deg p) ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_subtype L.toFinset (p := fun p => p ∈ L) (fun p => by simp)]
    rw [h2]
    have hfilt_nodup : (L.filter fun p => decide ((deg p : K)⁻¹ * ∑ s ∈ S, chi p s = μ)).Nodup :=
      hL_nodup.filter _
    rw [← sum_toFinset_of_nodup _ hfilt_nodup]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp

end GroupAlgebraBlocks

end WedderburnBlocks

section BaseChange

variable {F K V : Type*} [Field F] [Field K] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Mapping an `F`-linearly independent family of vectors `V → F` along a field homomorphism
`ι : F →+* K` preserves linear independence over `K` (by Gaussian elimination on `k`). -/
theorem linearIndependent_map_field (ι : F →+* K) :
    ∀ {k : ℕ} (v : Fin k → (V → F)), LinearIndependent F v →
      LinearIndependent K (fun i x => ι (v i x))
  | 0, _, _ => linearIndependent_empty_type
  | k + 1, v, hv => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv0 : v 0 ≠ 0 := hv.ne_zero 0
    have hex0 : ∃ x₀ : V, v 0 x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    obtain ⟨x₀, hx₀⟩ := hex0
    let α : Fin k → F := fun i => v i.succ x₀ / v 0 x₀
    let w : Fin k → (V → F) := fun i => v i.succ - α i • v 0
    have hw_li : LinearIndependent F w := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      let d' : Fin (k + 1) → F := Fin.cons (- ∑ i : Fin k, d i * α i) d
      have hd' : ∑ j : Fin (k + 1), d' j • v j = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [d', Fin.cons_zero, Fin.cons_succ]
        calc (- ∑ i : Fin k, d i * α i) • v 0 + ∑ i : Fin k, d i • v i.succ
            = ∑ i : Fin k, d i • (v i.succ - α i • v 0) := by
              simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, neg_smul]
              abel
          _ = 0 := hd
      have h0 := (Fintype.linearIndependent_iff.mp hv) d' hd'
      intro i
      exact h0 i.succ
    have hcx₀ : c 0 * ι (v 0 x₀) + ∑ i : Fin k, c i.succ * ι (v i.succ x₀) = 0 := by
      have := congr_fun hc x₀
      rw [Fin.sum_univ_succ] at this
      simpa [Finset.sum_apply] using this
    have hιx₀ : ι (v 0 x₀) ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors ι ι.injective
      (mem_nonZeroDivisors_of_ne_zero hx₀)
    have hc0 : c 0 = - ∑ i : Fin k, c i.succ * ι (α i) := by
      apply mul_right_cancel₀ hιx₀
      calc c 0 * ι (v 0 x₀)
          = - ∑ i : Fin k, c i.succ * ι (v i.succ x₀) := eq_neg_of_add_eq_zero_left hcx₀
        _ = (- ∑ i : Fin k, c i.succ * ι (α i)) * ι (v 0 x₀) := by
            rw [neg_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_assoc, ← map_mul, div_mul_cancel₀ _ hx₀]
    have hcw : ∑ i : Fin k, c i.succ • (fun x => ι (w i x)) = 0 := by
      ext x
      have hcx := congr_fun hc x
      rw [Fin.sum_univ_succ, hc0] at hcx
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcx ⊢
      have hterm : ∀ i : Fin k, c i.succ * ι (w i x) =
          c i.succ * ι (v i.succ x) - c i.succ * ι (α i) * ι (v 0 x) := by
        intro i
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination hcx
    have hc_succ : ∀ i : Fin k, c i.succ = 0 :=
      (Fintype.linearIndependent_iff.mp (linearIndependent_map_field ι w hw_li)) (fun i => c i.succ) hcw
    intro j
    refine Fin.cases ?_ hc_succ j
    rw [hc0]
    simp [hc_succ]

/-- Under any field homomorphism `ι : F →+* K`, mapping a matrix preserves eigenspace dimensions. -/
theorem finrank_eigenspace_map (ι : F →+* K) (A : Matrix V V F) (μ : F) :
    Module.finrank K (Module.End.eigenspace (A.map ι).toLin' (ι μ)) =
      Module.finrank F (Module.End.eigenspace A.toLin' μ) := by
  let M : Matrix V V F := A - μ • (1 : Matrix V V F)
  have hM : A.map ι - (ι μ) • (1 : Matrix V V K) = M.map ι := by
    ext i j
    by_cases h : i = j <;> simp [M, h]
  have hkerF : Module.End.eigenspace A.toLin' μ = LinearMap.ker M.toLin' := by
    ext v
    simp [M, sub_eq_zero]
  have hkerK : Module.End.eigenspace (A.map ι).toLin' (ι μ) = LinearMap.ker (M.map ι).toLin' := by
    ext v
    simp [← hM, sub_eq_zero]
  rw [hkerF, hkerK]
  let d := Module.finrank F (LinearMap.ker M.toLin')
  let r := Module.finrank F (LinearMap.range M.toLin')
  have hker_le : d ≤ Module.finrank K (LinearMap.ker (M.map ι).toLin') := by
    let bK := Module.finBasis F (LinearMap.ker M.toLin')
    let v : Fin d → (V → F) := fun i => (bK i).1
    have hv_li : LinearIndependent F v :=
      bK.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have hv_mem : ∀ i, (fun x => ι (v i x)) ∈ LinearMap.ker (M.map ι).toLin' := by
      intro i
      rw [LinearMap.mem_ker]
      ext x
      have h0 := congr_fun (LinearMap.mem_ker.mp (bK i).2) x
      change ((M.map ι) *ᵥ (fun y => ι (v i y))) x = 0
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum]
      rw [show ∑ y, M x y * v i y = 0 from h0, map_zero]
    have hliK : LinearIndependent K (fun i : Fin d =>
        (⟨fun x => ι (v i x), hv_mem i⟩ : LinearMap.ker (M.map ι).toLin')) := by
      have h := linearIndependent_map_field ι v hv_li
      exact LinearIndependent.of_comp (Submodule.subtype _) h
    simpa [Fintype.card_fin] using hliK.fintype_card_le_finrank
  have hrange_le : r ≤ Module.finrank K (LinearMap.range (M.map ι).toLin') := by
    let bR := Module.finBasis F (LinearMap.range M.toLin')
    let w : Fin r → (V → F) := fun i => (bR i).1
    have hw_li : LinearIndependent F w :=
      bR.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have hw_mem : ∀ i, (fun x => ι (w i x)) ∈ LinearMap.range (M.map ι).toLin' := by
      intro i
      obtain ⟨u, hu⟩ := (bR i).2
      refine ⟨fun y => ι (u y), ?_⟩
      ext x
      have hux := congr_fun hu x
      change ((M.map ι) *ᵥ (fun y => ι (u y))) x = ι (w i x)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum]
      exact congr_arg ι hux
    have hliK : LinearIndependent K (fun i : Fin r =>
        (⟨fun x => ι (w i x), hw_mem i⟩ : LinearMap.range (M.map ι).toLin')) := by
      have h := linearIndependent_map_field ι w hw_li
      exact LinearIndependent.of_comp (Submodule.subtype _) h
    simpa [Fintype.card_fin] using hliK.fintype_card_le_finrank
  have hrnF : r + d = Fintype.card V := by
    have := LinearMap.finrank_range_add_finrank_ker M.toLin'
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hrnK : Module.finrank K (LinearMap.range (M.map ι).toLin') +
      Module.finrank K (LinearMap.ker (M.map ι).toLin') = Fintype.card V := by
    have := LinearMap.finrank_range_add_finrank_ker (M.map ι).toLin'
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- Under any field homomorphism `ι : F →+* K`, `μ : F` is an eigenvalue of `A` iff `ι μ` is an
eigenvalue of `A.map ι`. -/
theorem hasEigenvalue_map_iff (ι : F →+* K) (A : Matrix V V F) (μ : F) :
    Module.End.HasEigenvalue (A.map ι).toLin' (ι μ) ↔ Module.End.HasEigenvalue A.toLin' μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    ← finrank_pos_iff_ne_bot, ← finrank_pos_iff_ne_bot, finrank_eigenspace_map]

end BaseChange

end CayleyGraphsSecondEigenvalue.CayleySpectrum
