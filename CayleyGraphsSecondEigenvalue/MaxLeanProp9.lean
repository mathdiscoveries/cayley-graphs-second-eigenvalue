/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/
module

public import CayleyGraphsSecondEigenvalue.CayleySpectrum
public import CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters
public import CayleyGraphsSecondEigenvalue.Spectrum
public import CayleyGraphsSecondEigenvalue.Table1Uniform
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Unconditional Pure-Kernel Proof of Proposition 9 and Table 1 Irreducible Characters

This module assembles:
1. `CayleySpectrum`: the Normal Cayley Graph Spectrum Theorem via Maschke and Wedderburn–Artin,
   together with base change (`ℂ`, `ℝ`, `ℚ`) for matrix eigenspaces.
2. `SymmetricGroupCharacters`: Frobenius's character theory of `Equiv.Perm (Fin n)`, including
   orthonormality, the Hook Length Formula (`frobChar_one_eq_dim`), and the Murnaghan–Nakayama rule
   at `k`-cycles (`frobChar_cycle_eq_mnCycle`).
3. `Spectrum`: the kernel-checked partition and eigenvalue certificate at `n = 23`
   (`spectrum23_certificate`) and the Table 1 window (`table1_window`).

The main deliverables are:
* `proposition_9_complex`, `proposition_9_real`, and `proposition_9_rat`: completely unconditional
  pure-kernel proofs (zero external hypotheses, zero `sorry`, zero `native_decide`) of parts of
  Proposition 9 for the actual normal Cayley graph `Cay(S_23, C(23, {19, 22, 23}))` on
  `Equiv.Perm (Fin 23)`. All three show that `2355785416891146240000`,
  `875 * 18! = 5602076992512000000` and `384142422343680000` are eigenvalues, with multiplicities
  `1`, `159623` and `(dim [20, 2, 1])^2`.
  - `proposition_9_complex` also shows that the graph is regular of degree
    `2355785416891146240000` and that every complex eigenvalue is a rational number at most this
    degree. It does not order the other eigenvalues.
  - `proposition_9_real` also shows the regularity, that the three numbers are the three largest
    real eigenvalues, and that the ratio of the second to the third is `175/12`.
  - `proposition_9_rat` also shows that the three numbers are the three largest rational
    eigenvalues.
  The partitions that attain these eigenvalues are identified in
  `PaperMaxLean.paper_proposition_9`.
* `table1_irreducible_characters` (and its specialization `table1_irreducible_characters_window`):
  unconditional proof that for every `n ≥ 5`, each of the seven closed forms `chiB`, `chiA`,
  `chiT`, `chiH`, `chiSgn`, `chiTc`, `chiHc` is the normalized character of an actual irreducible
  representation of `Equiv.Perm (Fin n)` at every `k`-cycle (`2 ≤ k ≤ n`).
* `cayleyCycleGraph_hasEigenvalue_of_partition` and `cayleyCycleGraph_table1_eigenvalues`:
  for every `n ≥ 5` and `I ⊆ Finset.Icc 2 n`, every valid partition produces an actual adjacency
  eigenvalue of `cayleyCycleGraph n I`, and all seven Table 1 Frobenius sums `cayleyEig chi* n I`
  equal their partition Murnaghan–Nakayama sums and are actual real adjacency eigenvalues of
  `cayleyCycleGraph n I`.
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.MaxLeanProp9

open scoped BigOperators
open CayleyGraphsSecondEigenvalue.CayleySpectrum
open CayleyGraphsSecondEigenvalue.CauchyFrobenius
open CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters
open CayleyGraphsSecondEigenvalue.Spectrum

section CycleCayleyGraphs

/-- The conjugacy class of `k`-cycles in `Equiv.Perm (Fin n)`. -/
def cycleClassFinset (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun g => g.cycleType = {k}

/-- The union `C(n, I)` of conjugacy classes of `k`-cycles in `Equiv.Perm (Fin n)` for `k ∈ I`. -/
def cycleUnionFinset (n : ℕ) (I : Finset ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun g => ∃ k ∈ I, g.cycleType = {k}

/-- The normal Cayley graph `Cay(S_n, C(n, I))` on `Equiv.Perm (Fin n)`. -/
def cayleyCycleGraph (n : ℕ) (I : Finset ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.mulCayley (cycleUnionFinset n I : Set (Equiv.Perm (Fin n)))

/-- The specific counterexample Cayley graph `Cay(S_23, C(23, {19, 22, 23}))` of Proposition 9. -/
def cayley23Graph : SimpleGraph (Equiv.Perm (Fin 23)) :=
  cayleyCycleGraph 23 {19, 22, 23}

/-- `C(n, I)` is a normal generating set (`1 ∉ S`, symmetric, conjugation-invariant) whenever
`I ⊆ [2, n]`. -/
theorem cycleUnionFinset_isNormalGenSet {n : ℕ} {I : Finset ℕ} (_hI : I ⊆ Finset.Icc 2 n) :
    IsNormalGenSet (cycleUnionFinset n I) := by
  refine { conj_mem := ?_, inv_mem := ?_, one_notMem := ?_ }
  · intro g s hs
    rw [cycleUnionFinset, Finset.mem_filter] at hs ⊢
    obtain ⟨k, hkI, hk⟩ := hs.2
    have hconj : IsConj s (g * s * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
    have hct : (g * s * g⁻¹).cycleType = s.cycleType :=
      (Equiv.Perm.isConj_iff_cycleType_eq.mp hconj).symm
    exact ⟨Finset.mem_univ _, k, hkI, hct.trans hk⟩
  · intro s hs
    rw [cycleUnionFinset, Finset.mem_filter] at hs ⊢
    obtain ⟨k, hkI, hk⟩ := hs.2
    exact ⟨Finset.mem_univ _, k, hkI, by rwa [Equiv.Perm.cycleType_inv]⟩
  · intro h1
    rw [cycleUnionFinset, Finset.mem_filter] at h1
    obtain ⟨k, _, hk⟩ := h1.2
    rw [Equiv.Perm.cycleType_one] at hk
    exact Multiset.singleton_ne_zero k hk.symm

/-- Cardinality of the `k`-cycle class matches `cycleClassCard n k` in `ℚ`. -/
theorem card_cycleClassFinset_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ((cycleClassFinset n k).card : ℚ) = cycleClassCard n k := by
  have hcard : (cycleClassFinset n k).card = (k - 1).factorial * n.choose k := by
    simpa [cycleClassFinset, Fintype.card_fin] using
      Equiv.Perm.card_of_cycleType_singleton (α := Fin n) hk2 (by simpa using hkn)
  rw [hcard, cycleClassCard]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply eq_div_of_mul_eq hk_ne
  have hnat : (k - 1).factorial * n.choose k * k = n.descFactorial k := by
    have hkfact : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
    calc (k - 1).factorial * n.choose k * k
        = (k * (k - 1).factorial) * n.choose k := by ring
      _ = k.factorial * n.choose k := by rw [hkfact]
      _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  exact_mod_cast hnat

lemma cycleUnionFinset_eq_biUnion (n : ℕ) (I : Finset ℕ) :
    cycleUnionFinset n I = I.biUnion (cycleClassFinset n) := by
  ext g
  simp [cycleUnionFinset, cycleClassFinset]

lemma pairwiseDisjoint_cycleClassFinset (n : ℕ) (I : Finset ℕ) :
    (I : Set ℕ).PairwiseDisjoint (cycleClassFinset n) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (cycleClassFinset n k₁) (cycleClassFinset n k₂)
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rw [cycleClassFinset, Finset.mem_filter] at hg₁ hg₂
  have hsing : ({k₁} : Multiset ℕ) = {k₂} := hg₁.2.symm.trans hg₂.2
  exact hne (Multiset.singleton_inj.mp hsing)

/-- Cardinality of `C(n, I)` equals `∑_{k ∈ I} cycleClassCard n k` in `ℚ`. -/
theorem card_cycleUnionFinset_eq {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 2 n) :
    ((cycleUnionFinset n I).card : ℚ) = ∑ k ∈ I, cycleClassCard n k := by
  rw [cycleUnionFinset_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_cycleClassFinset n I),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_mem := Finset.mem_Icc.mp (hI hk)
  exact card_cycleClassFinset_eq hk_mem.1 hk_mem.2

/-- `Cay(S_n, C(n, I))` is regular of degree `#(cycleUnionFinset n I)`. -/
theorem cayleyCycleGraph_isRegularOfDegree {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 2 n)
    [DecidableRel (cayleyCycleGraph n I).Adj] :
    (cayleyCycleGraph n I).IsRegularOfDegree (cycleUnionFinset n I).card := by
  have hS := cycleUnionFinset_isNormalGenSet hI
  intro x
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun y _ => x * y⁻¹)
    (fun y hy => by
      rw [SimpleGraph.mem_neighborFinset, cayleyCycleGraph,
        mulCayley_adj_iff hS, normalGenSet_inv_mul_iff hS] at hy
      exact hy)
    (fun y₁ _ y₂ _ h => by
      have := congr_arg (fun z => (x⁻¹ * z)⁻¹) h
      simpa [mul_assoc] using this)
    (fun s hs => ⟨s⁻¹ * x, by
      rw [SimpleGraph.mem_neighborFinset, cayleyCycleGraph,
        mulCayley_adj_iff hS, normalGenSet_inv_mul_iff hS]
      simpa [mul_assoc] using hs, by group⟩)

/-- Exact degree of `Cay(S_23, C(23, {19, 22, 23}))` is `2355785416891146240000`. -/
theorem cayley23Graph_degree :
    (cycleUnionFinset 23 {19, 22, 23}).card = 2355785416891146240000 := by
  have hI : ({19, 22, 23} : Finset ℕ) ⊆ Finset.Icc 2 23 := by decide
  have hq := card_cycleUnionFinset_eq hI
  have hsum : ∑ k ∈ ({19, 22, 23} : Finset ℕ), cycleClassCard 23 k = 2355785416891146240000 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [← add_assoc]
    exact Spectrum.eig_top.2
  rw [hsum] at hq
  exact_mod_cast hq

/-- Normalized Frobenius character sum over `C(n, I)` equals `cayleyEig (mnChi l) n I`. -/
theorem sum_frobChar_cycleUnion {n m : ℕ} {l : List ℕ} (hl : IsPartition n l) (hm : l.length ≤ m)
    {I : Finset ℕ} (hI : I ⊆ Finset.Icc 2 n) :
    (Spectrum.dim l : ℂ)⁻¹ *
        ∑ s ∈ cycleUnionFinset n I, (frobChar m n (betaVec m l) s : ℂ) =
      (cayleyEig (Spectrum.mnChi l) n I : ℂ) := by
  rw [cycleUnionFinset_eq_biUnion,
    Finset.sum_biUnion (pairwiseDisjoint_cycleClassFinset n I),
    Finset.mul_sum, cayleyEig, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_mem := Finset.mem_Icc.mp (hI hk)
  have hconst : ∀ s ∈ cycleClassFinset n k,
      (frobChar m n (betaVec m l) s : ℂ) = ((Spectrum.mnCycle l k : ℚ) : ℂ) := by
    intro s hs
    rw [cycleClassFinset, Finset.mem_filter] at hs
    rw [frobChar_cycle_eq_mnCycle hl hm hk_mem.1 hk_mem.2 hs.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((cycleClassFinset n k).card : ℂ) = (cycleClassCard n k : ℂ) := by
    have := congr_arg (Rat.cast (K := ℂ)) (card_cycleClassFinset_eq hk_mem.1 hk_mem.2)
    simpa using this
  rw [hcard, Spectrum.mnChi, Rat.cast_mul, Rat.cast_div]
  simp only [Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
  ring

/-- Mapping the adjacency matrix of a `SimpleGraph` along any ring homomorphism yields its
adjacency matrix over the target ring. -/
lemma adjMatrix_map_ringHom {V F K : Type*} [Ring F] [Ring K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ι : F →+* K) :
    (G.adjMatrix F).map ι = G.adjMatrix K := by
  ext v w
  simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

end CycleCayleyGraphs

section Prop9

/-- **Complete Complex Spectrum of `Cay(S_23, C(23, {19, 22, 23}))`:**
every eigenvalue and every eigenspace dimension is completely determined by the `1255`
partitions `Spectrum.parts 23` and their Murnaghan–Nakayama eigenvalues. -/
theorem cayley23_spectrum_complex [DecidableRel cayley23Graph.Adj] :
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' μ ↔
        ∃ p ∈ Spectrum.parts 23,
          (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} : ℂ) = μ) ∧
    (∀ μ : ℂ,
      letI := Classical.decEq ℂ
      Module.finrank ℂ (Module.End.eigenspace (cayley23Graph.adjMatrix ℂ).toLin' μ) =
        ((Spectrum.parts 23).filter (fun p =>
            decide ((cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} : ℂ) = μ)) |>.map
          fun p => (Spectrum.dim p) ^ 2).sum) := by
  obtain ⟨B⟩ := existsGroupAlgebraBlocks ℂ (Equiv.Perm (Fin 23))
  have hI : ({19, 22, 23} : Finset ℕ) ⊆ Finset.Icc 2 23 := by decide
  have hS := cycleUnionFinset_isNormalGenSet hI
  have hpart : ∀ p ∈ Spectrum.parts 23, IsPartition 23 p := fun p hp => Spectrum.parts_valid p hp
  have hlen : ∀ p ∈ Spectrum.parts 23, p.length ≤ 23 := fun p hp => (hpart p hp).length_le
  have hspec := B.cayley_spectrum_of_complete_family hS (Spectrum.parts 23) Spectrum.parts_nodup
    Spectrum.dim (fun p g => (frobChar 23 23 (betaVec 23 p) g : ℂ))
    (fun p _ => frobChar_isVirtualCharacter B 23 (betaVec 23 p))
    (fun p hp => (frobChar_one_eq_dim (hpart p hp) (hlen p hp)).2)
    (fun p hp => by
      have h1 := (frobChar_one_eq_dim (hpart p hp) (hlen p hp)).1
      exact_mod_cast h1)
    (fun p hp q hq => by
      have hor := frobChar_orthonormal
        (betaVec_strictAnti (hpart p hp))
        (betaVec_strictAnti (hpart q hq))
        (betaVec_sum (hpart p hp) (hlen p hp))
      have hcast := congr_arg (Rat.cast (K := ℂ)) hor
      simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] at hcast
      have hinv : ∑ g : Equiv.Perm (Fin 23),
            (frobChar 23 23 (betaVec 23 p) g : ℂ) *
              (frobChar 23 23 (betaVec 23 q) g⁻¹ : ℂ) =
          ∑ g : Equiv.Perm (Fin 23),
            (frobChar 23 23 (betaVec 23 p) g : ℂ) *
              (frobChar 23 23 (betaVec 23 q) g : ℂ) := by
        refine Finset.sum_congr rfl fun g _ => by rw [frobChar_inv]
      rw [hinv, Fintype.card_perm, Fintype.card_fin]
      rw [hcast]
      have hiff : betaVec 23 p = betaVec 23 q ↔ p = q :=
        ⟨betaVec_injective (hpart p hp) (hpart q hq) (hlen p hp) (hlen q hq), fun h => by rw [h]⟩
      by_cases hpq : p = q
      · simp [hpq]
      · have hne : betaVec 23 p ≠ betaVec 23 q := fun h => hpq (hiff.mp h)
        simp [hpq, hne])
    (by rw [Spectrum.dim_sq_sum, Fintype.card_perm, Fintype.card_fin])
  have heig_eq : ∀ p ∈ Spectrum.parts 23,
      (Spectrum.dim p : ℂ)⁻¹ *
          ∑ s ∈ cycleUnionFinset 23 {19, 22, 23}, (frobChar 23 23 (betaVec 23 p) s : ℂ) =
        (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} : ℂ) :=
    fun p hp => sum_frobChar_cycleUnion (hpart p hp) (hlen p hp) hI
  have hadj_eq : cayley23Graph.adjMatrix ℂ =
      (SimpleGraph.mulCayley
        (cycleUnionFinset 23 {19, 22, 23} : Set (Equiv.Perm (Fin 23)))).adjMatrix ℂ := by
    ext u v
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : cayley23Graph.Adj u v
    · rw [ite_eq_left h]
      exact (ite_eq_left (show (SimpleGraph.mulCayley
        (cycleUnionFinset 23 {19, 22, 23} : Set (Equiv.Perm (Fin 23)))).Adj u v from h)).symm
    · rw [ite_eq_right h]
      exact (ite_eq_right (show ¬ (SimpleGraph.mulCayley
        (cycleUnionFinset 23 {19, 22, 23} : Set (Equiv.Perm (Fin 23)))).Adj u v from h)).symm
  refine ⟨fun μ => ?_, fun μ => ?_⟩
  · rw [hadj_eq, hspec.1 μ]
    constructor
    · rintro ⟨p, hp, hμ⟩
      exact ⟨p, hp, (heig_eq p hp).symm.trans hμ⟩
    · rintro ⟨p, hp, hμ⟩
      exact ⟨p, hp, (heig_eq p hp).trans hμ⟩
  · classical
    rw [hadj_eq, hspec.2 μ]
    congr 2
    refine List.filter_congr fun p hp => ?_
    rw [heig_eq p hp]

private lemma sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (L : List α) (h : L.Nodup)
    (f : α → ℕ) : (L.map f).sum = ∑ p ∈ L.toFinset, f p := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using h.1),
      ih h.2]

/-- Every valid partition of `23` lies in `Spectrum.parts 23` (completeness of the partition list,
proved instantaneously from `dim_sq_sum` and character orthogonality — zero kernel list search). -/
theorem mem_parts23_of_isPartition {p : List ℕ} (hp : IsPartition 23 p) :
    p ∈ Spectrum.parts 23 := by
  by_contra hnot
  obtain ⟨B⟩ := existsGroupAlgebraBlocks ℂ (Equiv.Perm (Fin 23))
  have hpart : ∀ q ∈ Spectrum.parts 23, IsPartition 23 q := fun q hq => Spectrum.parts_valid q hq
  have hlen : ∀ q ∈ Spectrum.parts 23, q.length ≤ 23 := fun q hq => (hpart q hq).length_le
  have hortho : ∀ {q₁ q₂ : List ℕ} (hq₁ : IsPartition 23 q₁) (hq₂ : IsPartition 23 q₂),
      (Fintype.card (Equiv.Perm (Fin 23)) : ℂ)⁻¹ *
        ∑ g : Equiv.Perm (Fin 23),
          (frobChar 23 23 (betaVec 23 q₁) g : ℂ) * (frobChar 23 23 (betaVec 23 q₂) g⁻¹ : ℂ) =
        if q₁ = q₂ then 1 else 0 := by
    intro q₁ q₂ hq₁ hq₂
    have hor := frobChar_orthonormal
      (betaVec_strictAnti hq₁) (betaVec_strictAnti hq₂) (betaVec_sum hq₁ hq₁.length_le)
    have hcast := congr_arg (Rat.cast (K := ℂ)) hor
    simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] at hcast
    have hinv : ∑ g : Equiv.Perm (Fin 23),
          (frobChar 23 23 (betaVec 23 q₁) g : ℂ) * (frobChar 23 23 (betaVec 23 q₂) g⁻¹ : ℂ) =
        ∑ g : Equiv.Perm (Fin 23),
          (frobChar 23 23 (betaVec 23 q₁) g : ℂ) * (frobChar 23 23 (betaVec 23 q₂) g : ℂ) :=
      Finset.sum_congr rfl fun g _ => by rw [frobChar_inv]
    rw [hinv, Fintype.card_perm, Fintype.card_fin, hcast]
    have hiff : betaVec 23 q₁ = betaVec 23 q₂ ↔ q₁ = q₂ :=
      ⟨betaVec_injective hq₁ hq₂ hq₁.length_le hq₂.length_le, fun h => by rw [h]⟩
    by_cases heq : q₁ = q₂
    · simp [heq]
    · have hne : betaVec 23 q₁ ≠ betaVec 23 q₂ := fun h => heq (hiff.mp h)
      simp [heq, hne]
  let L' : List (List ℕ) := p :: Spectrum.parts 23
  have hL'_nodup : L'.Nodup := List.nodup_cons.mpr ⟨hnot, Spectrum.parts_nodup⟩
  have hL'_part : ∀ q ∈ L', IsPartition 23 q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp
    · exact hpart q hq'
  have hex : ∀ q : {q // q ∈ L'}, ∃! i : Fin B.r,
      ∀ g : Equiv.Perm (Fin 23), (frobChar 23 23 (betaVec 23 q.1) g : ℂ) = (B.rep i).character g :=
    fun q => B.virtual_character_is_irrep (frobChar_isVirtualCharacter B 23 (betaVec 23 q.1))
      (by simpa using hortho (hL'_part q.1 q.2) (hL'_part q.1 q.2))
      (frobChar_one_eq_dim (hL'_part q.1 q.2) (hL'_part q.1 q.2).length_le).2
      (by exact_mod_cast (frobChar_one_eq_dim (hL'_part q.1 q.2) (hL'_part q.1 q.2).length_le).1)
  choose idx hidx _ using hex
  have hdeg_eq : ∀ q : {q // q ∈ L'}, B.d (idx q) = Spectrum.dim q.1 := by
    intro q
    have h1 := hidx q 1
    rw [B.rep_character_one] at h1
    have hdim := (frobChar_one_eq_dim (hL'_part q.1 q.2) (hL'_part q.1 q.2).length_le).1
    have h1' : (Spectrum.dim q.1 : ℂ) = (B.d (idx q) : ℂ) := by
      rw [← h1]; exact_mod_cast hdim.symm
    exact_mod_cast h1'.symm
  have hidx_inj : Function.Injective idx := by
    intro q₁ q₂ hq
    by_contra hne
    have hne' : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
    have h0 := hortho (hL'_part q₁.1 q₁.2) (hL'_part q₂.1 q₂.2)
    simp only [hne', ↓reduceIte] at h0
    have h1 : (Fintype.card (Equiv.Perm (Fin 23)) : ℂ)⁻¹ *
        ∑ g : Equiv.Perm (Fin 23),
          (frobChar 23 23 (betaVec 23 q₁.1) g : ℂ) *
            (frobChar 23 23 (betaVec 23 q₂.1) g⁻¹ : ℂ) = 1 := by
      have hsum : ∑ g : Equiv.Perm (Fin 23),
            (frobChar 23 23 (betaVec 23 q₁.1) g : ℂ) *
              (frobChar 23 23 (betaVec 23 q₂.1) g⁻¹ : ℂ) =
          ∑ g : Equiv.Perm (Fin 23),
            (B.rep (idx q₂)).character g * (B.rep (idx q₂)).character g⁻¹ :=
        Finset.sum_congr rfl fun g _ => by rw [hidx q₁ g, hidx q₂ g⁻¹, hq]
      rw [hsum]
      simpa using B.block_char_orthonormal (idx q₂) (idx q₂)
    rw [h1] at h0
    exact one_ne_zero h0
  have hsum_le : ∑ i ∈ Finset.univ.image idx, (B.d i) ^ 2 ≤ Fintype.card (Equiv.Perm (Fin 23)) := by
    rw [← B.sum_dim_sq]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_image (fun _ _ _ _ h => hidx_inj h)] at hsum_le
  have hsum_L' : ∑ q : {q // q ∈ L'}, (B.d (idx q)) ^ 2 = (L'.map fun q => Spectrum.dim q ^ 2).sum := by
    simp_rw [hdeg_eq]
    rw [sum_map_eq_sum_toFinset L' hL'_nodup,
      Finset.sum_subtype L'.toFinset (p := fun q => q ∈ L') (fun q => by simp)]
  rw [hsum_L', List.map_cons, List.sum_cons, Spectrum.dim_sq_sum, Fintype.card_perm,
    Fintype.card_fin] at hsum_le
  have hp_pos : 0 < Spectrum.dim p ^ 2 := by
    have := (frobChar_one_eq_dim hp hp.length_le).2
    positivity
  omega

private lemma top_mem_parts23 : ([23] : List ℕ) ∈ Spectrum.parts 23 :=
  mem_parts23_of_isPartition ⟨by simp, by intro x hx; simp at hx; omega, by simp⟩

private lemma third_mem_parts23 : ([20, 2, 1] : List ℕ) ∈ Spectrum.parts 23 :=
  mem_parts23_of_isPartition
    ⟨by simp, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp⟩

private lemma dim_top23 : Spectrum.dim [23] = 1 := by decide
private lemma tied23_nodup : Spectrum.tied23.Nodup := by decide

private lemma parts23_filter_top_sum :
    (((Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = 2355785416891146240000))).map
        fun p => Spectrum.dim p ^ 2).sum = 1 := by
  rw [sum_map_eq_sum_toFinset _ (Spectrum.parts_nodup.filter _)]
  have hset : ((Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = 2355785416891146240000))).toFinset =
      {[23]} := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, heq⟩
      by_contra hne
      exact ne_of_lt (Spectrum.eig_lt_top p hp hne) heq
    · rintro rfl
      exact ⟨top_mem_parts23, Spectrum.eig_top.1⟩
  rw [hset, Finset.sum_singleton, dim_top23]
  norm_num

private lemma parts23_filter_second_sum :
    (((Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ)))).map
        fun p => Spectrum.dim p ^ 2).sum = 159623 := by
  rw [sum_map_eq_sum_toFinset _ (Spectrum.parts_nodup.filter _)]
  have hset : ((Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ)))).toFinset =
      Spectrum.tied23.toFinset := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hp, heq⟩
      exact (Spectrum.eig_eq_second p hp).mp heq
    · intro ht
      have hp := Spectrum.tied23_facts.1 p ht
      exact ⟨hp, (Spectrum.eig_eq_second p hp).mpr ht⟩
  rw [hset, ← sum_map_eq_sum_toFinset _ tied23_nodup, Spectrum.tied23_facts.2.2]

private lemma parts23_filter_third_sum :
    (((Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = 384142422343680000))).map
        fun p => Spectrum.dim p ^ 2).sum = (Spectrum.dim [20, 2, 1]) ^ 2 := by
  rw [sum_map_eq_sum_toFinset _ (Spectrum.parts_nodup.filter _)]
  have hset : ((Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = 384142422343680000))).toFinset =
      {[20, 2, 1]} := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, heq⟩
      have hne1 : p ≠ [23] := by
        rintro rfl
        rw [Spectrum.eig_top.1] at heq
        norm_num at heq
      have hne2 : p ∉ Spectrum.tied23 := by
        intro ht
        rw [(Spectrum.eig_eq_second p hp).mpr ht] at heq
        have hratio := Spectrum.eig_third.2
        rw [heq] at hratio
        norm_num at hratio
      exact ((Spectrum.eig_third.1 p hp hne1 hne2).2).mp heq
    · rintro rfl
      have hne1 : ([20, 2, 1] : List ℕ) ≠ [23] := by decide
      have hne2 : ([20, 2, 1] : List ℕ) ∉ Spectrum.tied23 := by decide
      exact ⟨third_mem_parts23, ((Spectrum.eig_third.1 [20, 2, 1] third_mem_parts23 hne1 hne2).2).mpr rfl⟩
  rw [hset, Finset.sum_singleton]

private lemma filter_ratCast_eq {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] (q : ℚ) :
    (Spectrum.parts 23).filter (fun p =>
      decide ((cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} : K) = (q : K))) =
    (Spectrum.parts 23).filter (fun p =>
      decide (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} = q)) := by
  refine List.filter_congr fun p _ => ?_
  simp only [Rat.cast_inj]

/-- **Proposition 9 (over `ℂ`):** Unconditional pure-kernel verification for
`Cay(S_23, C(23, {19, 22, 23}))` that the graph is regular of degree `2355785416891146240000`, that
every complex eigenvalue is a rational number at most this degree, and that
`2355785416891146240000`, `875 * 18!` and `384142422343680000` are eigenvalues with multiplicities
`1`, `159623` and `(dim [20, 2, 1])^2`. That no eigenvalue lies between these three is part of
`proposition_9_real`, not of this theorem. -/
theorem proposition_9_complex [DecidableRel cayley23Graph.Adj] :
    cayley23Graph.IsRegularOfDegree 2355785416891146240000 ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' μ →
      ∃ q : ℚ, (q : ℂ) = μ ∧ q ≤ 2355785416891146240000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' (2355785416891146240000 : ℂ) ∧
    Module.finrank ℂ (Module.End.eigenspace (cayley23Graph.adjMatrix ℂ).toLin'
      (2355785416891146240000 : ℂ)) = 1 ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin'
      ((875 * (Nat.factorial 18 : ℚ) : ℚ) : ℂ) ∧
    Module.finrank ℂ (Module.End.eigenspace (cayley23Graph.adjMatrix ℂ).toLin'
      ((875 * (Nat.factorial 18 : ℚ) : ℚ) : ℂ)) = 159623 ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' (384142422343680000 : ℂ) ∧
    Module.finrank ℂ (Module.End.eigenspace (cayley23Graph.adjMatrix ℂ).toLin'
      (384142422343680000 : ℂ)) = (Spectrum.dim [20, 2, 1]) ^ 2 := by
  have hI : ({19, 22, 23} : Finset ℕ) ⊆ Finset.Icc 2 23 := by decide
  have hreg : cayley23Graph.IsRegularOfDegree 2355785416891146240000 := by
    rw [← cayley23Graph_degree]
    exact @cayleyCycleGraph_isRegularOfDegree 23 {19, 22, 23} hI ‹_›
  classical
  have hspec := cayley23_spectrum_complex
  refine ⟨hreg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨p, hp, rfl⟩ := (hspec.1 μ).mp hμ
    refine ⟨cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23}, rfl, ?_⟩
    by_cases hp23 : p = [23]
    · subst hp23; rw [Spectrum.eig_top.1]
    · exact le_of_lt (Spectrum.eig_lt_top p hp hp23)
  · rw [hspec.1]
    exact ⟨[23], top_mem_parts23, by rw [Spectrum.eig_top.1]; norm_num⟩
  · have hcast : (2355785416891146240000 : ℂ) = ((2355785416891146240000 : ℚ) : ℂ) := by norm_num
    rw [hcast, hspec.2, filter_ratCast_eq, parts23_filter_top_sum]
  · rw [hspec.1]
    have hmem : List.replicate 23 1 ∈ Spectrum.tied23 := by simp [Spectrum.tied23]
    refine ⟨List.replicate 23 1, Spectrum.tied23_facts.1 _ hmem, ?_⟩
    rw [(Spectrum.eig_eq_second _ (Spectrum.tied23_facts.1 _ hmem)).mpr hmem]
  · rw [hspec.2, filter_ratCast_eq, parts23_filter_second_sum]
  · rw [hspec.1]
    refine ⟨[20, 2, 1], third_mem_parts23, ?_⟩
    have hne1 : ([20, 2, 1] : List ℕ) ≠ [23] := by decide
    have hne2 : ([20, 2, 1] : List ℕ) ∉ Spectrum.tied23 := by decide
    have h3 := ((Spectrum.eig_third.1 [20, 2, 1] third_mem_parts23 hne1 hne2).2).mpr rfl
    rw [h3]; norm_num
  · have hcast : (384142422343680000 : ℂ) = ((384142422343680000 : ℚ) : ℂ) := by norm_num
    rw [hcast, hspec.2, filter_ratCast_eq, parts23_filter_third_sum]

/-- **Proposition 9 (over `ℝ`):** Unconditional pure-kernel verification of the ordered real
spectrum of `Cay(S_23, C(23, {19, 22, 23}))` — largest eigenvalue = degree
`2355785416891146240000` (multiplicity `1`), true second largest eigenvalue
`875 * 18! = 5602076992512000000` (multiplicity `159623`), and third largest eigenvalue
`384142422343680000` (multiplicity `(dim [20, 2, 1])^2`, ratio `175/12`). -/
theorem proposition_9_real [DecidableRel cayley23Graph.Adj] :
    cayley23Graph.IsRegularOfDegree 2355785416891146240000 ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ ≤ 2355785416891146240000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' 2355785416891146240000 ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      2355785416891146240000) = 1 ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ < 2355785416891146240000 → μ ≤ 875 * (Nat.factorial 18 : ℝ)) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' (875 * (Nat.factorial 18 : ℝ)) ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      (875 * (Nat.factorial 18 : ℝ))) = 159623 ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ < 875 * (Nat.factorial 18 : ℝ) → μ ≤ 384142422343680000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' 384142422343680000 ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      384142422343680000) = (Spectrum.dim [20, 2, 1]) ^ 2 ∧
    (875 * (Nat.factorial 18 : ℝ)) / 384142422343680000 = 175 / 12 := by
  have hmap : (cayley23Graph.adjMatrix ℝ).map (algebraMap ℝ ℂ) = cayley23Graph.adjMatrix ℂ :=
    adjMatrix_map_ringHom cayley23Graph (algebraMap ℝ ℂ)
  have heig_iff : ∀ μ : ℝ,
      Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ ↔
        Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' (algebraMap ℝ ℂ μ) := fun μ => by
    rw [← hmap, hasEigenvalue_map_iff (algebraMap ℝ ℂ)]
  have hfin_eq : ∀ μ : ℝ,
      Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin' μ) =
        Module.finrank ℂ (Module.End.eigenspace (cayley23Graph.adjMatrix ℂ).toLin'
          (algebraMap ℝ ℂ μ)) := fun μ => by
    rw [← hmap, finrank_eigenspace_map (algebraMap ℝ ℂ)]
  have hspec := cayley23_spectrum_complex
  have hp9 := proposition_9_complex
  have hμ_part : ∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      ∃ p ∈ Spectrum.parts 23, (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} : ℝ) = μ := by
    intro μ hμ
    obtain ⟨p, hp, hpeq⟩ := (hspec.1 (algebraMap ℝ ℂ μ)).mp ((heig_iff μ).mp hμ)
    refine ⟨p, hp, ?_⟩
    have : (algebraMap ℝ ℂ) (cayleyEig (Spectrum.mnChi p) 23 {19, 22, 23} : ℝ) =
        (algebraMap ℝ ℂ) μ := by
      simpa using hpeq
    exact Complex.ofReal_injective this
  refine ⟨hp9.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨p, hp, rfl⟩ := hμ_part μ hμ
    by_cases hp23 : p = [23]
    · subst hp23; rw [Spectrum.eig_top.1]; norm_num
    · have := le_of_lt (Spectrum.eig_lt_top p hp hp23)
      exact_mod_cast this
  · rw [heig_iff]; simpa using hp9.2.2.1
  · rw [hfin_eq]; simpa using hp9.2.2.2.1
  · intro μ hμ hlt
    obtain ⟨p, hp, rfl⟩ := hμ_part μ hμ
    have hp23 : p ≠ [23] := by
      rintro rfl
      rw [Spectrum.eig_top.1] at hlt
      norm_num at hlt
    have := Spectrum.eig_le_second p hp hp23
    exact_mod_cast this
  · rw [heig_iff]
    have h2 : algebraMap ℝ ℂ (875 * (Nat.factorial 18 : ℝ)) =
        ((875 * (Nat.factorial 18 : ℚ) : ℚ) : ℂ) := by
      simp only [map_mul, map_ofNat, map_natCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    rw [h2]; exact hp9.2.2.2.2.1
  · rw [hfin_eq]
    have h2 : algebraMap ℝ ℂ (875 * (Nat.factorial 18 : ℝ)) =
        ((875 * (Nat.factorial 18 : ℚ) : ℚ) : ℂ) := by
      simp only [map_mul, map_ofNat, map_natCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    rw [h2]; exact hp9.2.2.2.2.2.1
  · intro μ hμ hlt
    obtain ⟨p, hp, rfl⟩ := hμ_part μ hμ
    have hp23 : p ≠ [23] := by
      rintro rfl
      rw [Spectrum.eig_top.1] at hlt
      have hval : (875 * (Nat.factorial 18 : ℚ) : ℚ) = 384142422343680000 * (175 / 12) := by
        rw [← Spectrum.eig_third.2]; ring
      have hcmp : (875 * (Nat.factorial 18 : ℚ) : ℚ) < 2355785416891146240000 := by
        rw [hval]; norm_num
      have hcmp' : (875 * (Nat.factorial 18 : ℝ)) < 2355785416891146240000 := by exact_mod_cast hcmp
      have hlt' : (2355785416891146240000 : ℝ) < 875 * (Nat.factorial 18 : ℝ) := by
        simpa using hlt
      linarith
    have hntied : p ∉ Spectrum.tied23 := by
      intro htied
      have heq := (Spectrum.eig_eq_second p hp).mpr htied
      rw [heq] at hlt
      push_cast at hlt
      exact lt_irrefl _ hlt
    have := (Spectrum.eig_third.1 p hp hp23 hntied).1
    exact_mod_cast this
  · rw [heig_iff]; simpa using hp9.2.2.2.2.2.2.1
  · rw [hfin_eq]; simpa using hp9.2.2.2.2.2.2.2
  · have h := congr_arg (Rat.cast (K := ℝ)) Spectrum.eig_third.2
    simpa using h

/-- **Proposition 9 (over `ℚ`):** The three largest rational eigenvalues of
`Cay(S_23, C(23, {19, 22, 23}))`, in order, with the exact dimensions of their eigenspaces. -/
theorem proposition_9_rat [DecidableRel cayley23Graph.Adj] :
    (∀ μ : ℚ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' μ →
      μ ≤ 2355785416891146240000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' 2355785416891146240000 ∧
    Module.finrank ℚ (Module.End.eigenspace (cayley23Graph.adjMatrix ℚ).toLin'
      2355785416891146240000) = 1 ∧
    (∀ μ : ℚ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' μ →
      μ < 2355785416891146240000 → μ ≤ 875 * (Nat.factorial 18 : ℚ)) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' (875 * (Nat.factorial 18 : ℚ)) ∧
    Module.finrank ℚ (Module.End.eigenspace (cayley23Graph.adjMatrix ℚ).toLin'
      (875 * (Nat.factorial 18 : ℚ))) = 159623 ∧
    (∀ μ : ℚ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' μ →
      μ < 875 * (Nat.factorial 18 : ℚ) → μ ≤ 384142422343680000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' 384142422343680000 ∧
    Module.finrank ℚ (Module.End.eigenspace (cayley23Graph.adjMatrix ℚ).toLin'
      384142422343680000) = (Spectrum.dim [20, 2, 1]) ^ 2 := by
  have hmap : (cayley23Graph.adjMatrix ℚ).map (Rat.castHom ℝ) = cayley23Graph.adjMatrix ℝ :=
    adjMatrix_map_ringHom cayley23Graph (Rat.castHom ℝ)
  have heig_iff : ∀ μ : ℚ,
      Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℚ).toLin' μ ↔
        Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' (μ : ℝ) := fun μ => by
    have := hasEigenvalue_map_iff (Rat.castHom ℝ) (cayley23Graph.adjMatrix ℚ) μ
    rw [hmap] at this
    exact this.symm
  have hfin_eq : ∀ μ : ℚ,
      Module.finrank ℚ (Module.End.eigenspace (cayley23Graph.adjMatrix ℚ).toLin' μ) =
        Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin' (μ : ℝ)) :=
    fun μ => by
      have := finrank_eigenspace_map (Rat.castHom ℝ) (cayley23Graph.adjMatrix ℚ) μ
      rw [hmap] at this
      exact this.symm
  have hp9r := proposition_9_real
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    have := hp9r.2.1 (μ : ℝ) ((heig_iff μ).mp hμ)
    exact_mod_cast this
  · rw [heig_iff]; exact hp9r.2.2.1
  · rw [hfin_eq]; exact hp9r.2.2.2.1
  · intro μ hμ hlt
    have := hp9r.2.2.2.2.1 (μ : ℝ) ((heig_iff μ).mp hμ) (by exact_mod_cast hlt)
    exact_mod_cast this
  · rw [heig_iff]
    have h2 : ((875 * (Nat.factorial 18 : ℚ) : ℚ) : ℝ) = 875 * (Nat.factorial 18 : ℝ) := by
      push_cast; rfl
    rw [h2]; exact hp9r.2.2.2.2.2.1
  · rw [hfin_eq]
    have h2 : ((875 * (Nat.factorial 18 : ℚ) : ℚ) : ℝ) = 875 * (Nat.factorial 18 : ℝ) := by
      push_cast; rfl
    rw [h2]; exact hp9r.2.2.2.2.2.2.1
  · intro μ hμ hlt
    have := hp9r.2.2.2.2.2.2.2.1 (μ : ℝ) ((heig_iff μ).mp hμ) (by exact_mod_cast hlt)
    exact_mod_cast this
  · rw [heig_iff]; exact hp9r.2.2.2.2.2.2.2.2.1
  · rw [hfin_eq]; exact hp9r.2.2.2.2.2.2.2.2.2.1

end Prop9

section Table1Irreps

/-- Every valid partition `l` of `n` determines a unique irreducible block `i` of `ℂ[S_n]` whose
character is `frobChar n n (betaVec n l)`, whose degree is `Spectrum.dim l`, and whose normalized
character at every `k`-cycle (`2 ≤ k ≤ n`) is `Spectrum.mnChi l n k`. -/
theorem exists_unique_irrep_of_partition {n : ℕ}
    (B : GroupAlgebraBlocks ℂ (Equiv.Perm (Fin n)))
    {l : List ℕ} (hl : IsPartition n l) :
    ∃! i : Fin B.r,
      (∀ g : Equiv.Perm (Fin n), (B.rep i).character g = (frobChar n n (betaVec n l) g : ℂ)) ∧
      B.d i = Spectrum.dim l ∧
      ∀ (k : ℕ), 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
        (B.d i : ℂ)⁻¹ * (B.rep i).character g = (Spectrum.mnChi l n k : ℂ) := by
  have hm := hl.length_le
  have hdim := frobChar_one_eq_dim hl hm
  have hortho := frobChar_orthonormal
    (betaVec_strictAnti hl) (betaVec_strictAnti hl) (betaVec_sum hl hm)
  have hnorm : (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ∑ g : Equiv.Perm (Fin n),
        (frobChar n n (betaVec n l) g : ℂ) * (frobChar n n (betaVec n l) g⁻¹ : ℂ) = 1 := by
    have hcast := congr_arg (Rat.cast (K := ℂ)) hortho
    simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum, ↓reduceIte,
      Rat.cast_one] at hcast
    have hinv : ∑ g : Equiv.Perm (Fin n),
          (frobChar n n (betaVec n l) g : ℂ) * (frobChar n n (betaVec n l) g⁻¹ : ℂ) =
        ∑ g : Equiv.Perm (Fin n),
          (frobChar n n (betaVec n l) g : ℂ) * (frobChar n n (betaVec n l) g : ℂ) :=
      Finset.sum_congr rfl fun g _ => by rw [frobChar_inv]
    rw [hinv, Fintype.card_perm, Fintype.card_fin]
    exact hcast
  obtain ⟨i, hi, huniq⟩ := B.virtual_character_is_irrep
    (frobChar_isVirtualCharacter B n (betaVec n l)) hnorm hdim.2
    (by exact_mod_cast hdim.1)
  have hdi : B.d i = Spectrum.dim l := by
    have h1 := hi 1
    rw [B.rep_character_one] at h1
    have h1' : (Spectrum.dim l : ℂ) = (B.d i : ℂ) := by
      rw [← h1]; exact_mod_cast hdim.1.symm
    exact_mod_cast h1'.symm
  refine ⟨i, ⟨fun g => (hi g).symm, hdi, fun k hk2 hkn g hg => ?_⟩, ?_⟩
  · rw [← hi g, hdi, frobChar_cycle_eq_mnCycle hl hm hk2 hkn hg, Spectrum.mnChi, Rat.cast_div]
    simp only [Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
    ring
  · intro j ⟨hj, _, _⟩
    exact huniq j fun g => (hj g).symm

private lemma isPartition_replicate_one (n : ℕ) : IsPartition n (List.replicate n 1) := by
  refine ⟨by simp, by intro x hx; rw [List.mem_replicate] at hx; omega, ?_⟩
  rw [List.pairwise_replicate]
  exact Or.inr le_rfl

private lemma isPartition_hook_2_2 {n : ℕ} (h4 : 4 ≤ n) :
    IsPartition n (2 :: 2 :: List.replicate (n - 4) 1) := by
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_replicate]
    refine ⟨fun x hx => ?_, fun x hx => ?_, Or.inr le_rfl⟩
    · simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega
    · rw [List.mem_replicate] at hx; omega

private lemma isPartition_hook_3 {n : ℕ} (h3 : 3 ≤ n) :
    IsPartition n (3 :: List.replicate (n - 3) 1) := by
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> omega
  · rw [List.pairwise_cons, List.pairwise_replicate]
    refine ⟨fun x hx => ?_, Or.inr le_rfl⟩
    rw [List.mem_replicate] at hx; omega

/-- Every valid partition `l` of `n` yields an actual adjacency eigenvalue
`cayleyEig (Spectrum.mnChi l) n I` of `cayleyCycleGraph n I` over `ℂ`, `ℝ`, and `ℚ`, with real
eigenspace dimension at least `(Spectrum.dim l) ^ 2`. -/
theorem cayleyCycleGraph_hasEigenvalue_of_partition {n : ℕ} {l : List ℕ}
    (hl : IsPartition n l) {I : Finset ℕ} (hI : I ⊆ Finset.Icc 2 n)
    [DecidableRel (cayleyCycleGraph n I).Adj] :
    Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℂ).toLin'
      (cayleyEig (Spectrum.mnChi l) n I : ℂ) ∧
    Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
      (cayleyEig (Spectrum.mnChi l) n I : ℝ) ∧
    Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℚ).toLin'
      (cayleyEig (Spectrum.mnChi l) n I) ∧
    (Spectrum.dim l) ^ 2 ≤
      Module.finrank ℝ (Module.End.eigenspace ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig (Spectrum.mnChi l) n I : ℝ)) := by
  classical
  obtain ⟨B⟩ := existsGroupAlgebraBlocks ℂ (Equiv.Perm (Fin n))
  obtain ⟨i, ⟨hi_char, hi_dim, _⟩, _⟩ := exists_unique_irrep_of_partition B hl
  have hS := cycleUnionFinset_isNormalGenSet hI
  have hbeig : B.blockEig (cycleUnionFinset n I) i = (cayleyEig (Spectrum.mnChi l) n I : ℂ) := by
    unfold GroupAlgebraBlocks.blockEig
    have hsum : ∑ s ∈ cycleUnionFinset n I, (B.rep i).character s =
        ∑ s ∈ cycleUnionFinset n I, (frobChar n n (betaVec n l) s : ℂ) :=
      Finset.sum_congr rfl fun s _ => hi_char s
    rw [hsum, hi_dim]
    exact sum_frobChar_cycleUnion hl hl.length_le hI
  have hadj_eq : (cayleyCycleGraph n I).adjMatrix ℂ =
      (SimpleGraph.mulCayley (cycleUnionFinset n I : Set (Equiv.Perm (Fin n)))).adjMatrix ℂ := by
    ext u v
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : (cayleyCycleGraph n I).Adj u v
    · rw [ite_eq_left h]
      exact (ite_eq_left (show (SimpleGraph.mulCayley
        (cycleUnionFinset n I : Set (Equiv.Perm (Fin n)))).Adj u v from h)).symm
    · rw [ite_eq_right h]
      exact (ite_eq_right (show ¬ (SimpleGraph.mulCayley
        (cycleUnionFinset n I : Set (Equiv.Perm (Fin n)))).Adj u v from h)).symm
  have hC_eig : Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℂ).toLin'
      (cayleyEig (Spectrum.mnChi l) n I : ℂ) := by
    rw [hadj_eq, B.cayley_hasEigenvalue_iff hS]
    exact ⟨i, hbeig⟩
  have hC_fin : (Spectrum.dim l) ^ 2 ≤
      Module.finrank ℂ (Module.End.eigenspace ((cayleyCycleGraph n I).adjMatrix ℂ).toLin'
        (cayleyEig (Spectrum.mnChi l) n I : ℂ)) := by
    rw [hadj_eq, B.cayley_eigenspace_finrank hS, ← hi_dim]
    exact Finset.single_le_sum (f := fun j : Fin B.r => (B.d j) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbeig⟩)
  have hmapRC : ((cayleyCycleGraph n I).adjMatrix ℝ).map (algebraMap ℝ ℂ) =
      (cayleyCycleGraph n I).adjMatrix ℂ :=
    adjMatrix_map_ringHom (cayleyCycleGraph n I) (algebraMap ℝ ℂ)
  have hcastRC : algebraMap ℝ ℂ (cayleyEig (Spectrum.mnChi l) n I : ℝ) =
      (cayleyEig (Spectrum.mnChi l) n I : ℂ) := by
    simp
  have hR_eig : Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
      (cayleyEig (Spectrum.mnChi l) n I : ℝ) := by
    have h := hasEigenvalue_map_iff (algebraMap ℝ ℂ) ((cayleyCycleGraph n I).adjMatrix ℝ)
      (cayleyEig (Spectrum.mnChi l) n I : ℝ)
    rw [hmapRC, hcastRC] at h
    exact h.mp hC_eig
  have hR_fin : (Spectrum.dim l) ^ 2 ≤
      Module.finrank ℝ (Module.End.eigenspace ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig (Spectrum.mnChi l) n I : ℝ)) := by
    have h := finrank_eigenspace_map (algebraMap ℝ ℂ) ((cayleyCycleGraph n I).adjMatrix ℝ)
      (cayleyEig (Spectrum.mnChi l) n I : ℝ)
    rw [hmapRC, hcastRC] at h
    omega
  have hmapQR : ((cayleyCycleGraph n I).adjMatrix ℚ).map (Rat.castHom ℝ) =
      (cayleyCycleGraph n I).adjMatrix ℝ :=
    adjMatrix_map_ringHom (cayleyCycleGraph n I) (Rat.castHom ℝ)
  have hQ_eig : Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℚ).toLin'
      (cayleyEig (Spectrum.mnChi l) n I) := by
    have h := hasEigenvalue_map_iff (Rat.castHom ℝ) ((cayleyCycleGraph n I).adjMatrix ℚ)
      (cayleyEig (Spectrum.mnChi l) n I)
    rw [hmapQR] at h
    exact h.mp hR_eig
  exact ⟨hC_eig, hR_eig, hQ_eig, hR_fin⟩

/-- **Table 1 Irreducible Character Realization (uniform for all `n ≥ 5`):**
for every `n ≥ 5` and every Wedderburn block decomposition `B` of `ℂ[S_n]`, each of the seven
closed forms `chiB`, `chiA`, `chiT`, `chiH`, `chiSgn`, `chiTc`, `chiHc` is the actual normalized
irreducible character `(B.d i)⁻¹ * (B.rep i).character g` of an irreducible block of `S_n` at
every `k`-cycle `g` (`2 ≤ k ≤ n`). -/
theorem table1_irreducible_characters {n : ℕ} (h5 : 5 ≤ n)
    (B : GroupAlgebraBlocks ℂ (Equiv.Perm (Fin n))) :
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiB n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiA n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiT n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiH n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiSgn n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiTc n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiHc n k : ℂ)) := by
  have hB : IsPartition n [n - 1, 1] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩
  have hA : IsPartition n [n - 3, 2, 1] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp; omega⟩
  have hT : IsPartition n [n - 2, 2] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩
  have hH : IsPartition n [n - 2, 1, 1] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩
  obtain ⟨iB, ⟨_, _, hBi⟩, _⟩ := exists_unique_irrep_of_partition B hB
  obtain ⟨iA, ⟨_, _, hAi⟩, _⟩ := exists_unique_irrep_of_partition B hA
  obtain ⟨iT, ⟨_, _, hTi⟩, _⟩ := exists_unique_irrep_of_partition B hT
  obtain ⟨iH, ⟨_, _, hHi⟩, _⟩ := exists_unique_irrep_of_partition B hH
  obtain ⟨iS, ⟨_, _, hSi⟩, _⟩ := exists_unique_irrep_of_partition B (isPartition_replicate_one n)
  obtain ⟨iTc, ⟨_, _, hTci⟩, _⟩ := exists_unique_irrep_of_partition B (isPartition_hook_2_2 (by omega))
  obtain ⟨iHc, ⟨_, _, hHci⟩, _⟩ := exists_unique_irrep_of_partition B (isPartition_hook_3 (by omega))
  refine ⟨⟨iB, fun k hk2 hkn g hg => ?_⟩, ⟨iA, fun k hk2 hkn g hg => ?_⟩,
    ⟨iT, fun k hk2 hkn g hg => ?_⟩, ⟨iH, fun k hk2 hkn g hg => ?_⟩,
    ⟨iS, fun k hk2 hkn g hg => ?_⟩, ⟨iTc, fun k hk2 hkn g hg => ?_⟩,
    ⟨iHc, fun k hk2 hkn g hg => ?_⟩⟩
  · rw [hBi k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).1]
  · rw [hAi k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).2.1]
  · rw [hTi k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).2.2.1]
  · rw [hHi k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).2.2.2.1]
  · rw [hSi k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).2.2.2.2.1]
  · rw [hTci k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).2.2.2.2.2.1]
  · rw [hHci k hk2 hkn g hg, (Table1Uniform.table1_all n h5 k hk2 hkn).2.2.2.2.2.2]

/-- **Table 1 Irreducible Character Realization (window `7 ≤ n ≤ 25`, `n` odd):**
specialization of `table1_irreducible_characters` to odd `7 ≤ n ≤ 25`. -/
theorem table1_irreducible_characters_window {n : ℕ} (h7 : 7 ≤ n) (_h25 : n ≤ 25) (_hodd : Odd n)
    (B : GroupAlgebraBlocks ℂ (Equiv.Perm (Fin n))) :
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiB n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiA n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiT n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiH n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiSgn n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiTc n k : ℂ)) ∧
    (∃ i : Fin B.r, ∀ k, 2 ≤ k → k ≤ n → ∀ g : Equiv.Perm (Fin n), g.cycleType = {k} →
      (B.d i : ℂ)⁻¹ * (B.rep i).character g = (chiHc n k : ℂ)) :=
  table1_irreducible_characters (by omega) B

private lemma table1_eig_of_eq {n : ℕ} {l : List ℕ} {χ : ℕ → ℕ → ℚ} {I : Finset ℕ}
    (hl : IsPartition n l) (hI : I ⊆ Finset.Icc 2 n)
    (hχ : ∀ k ∈ I, χ n k = Spectrum.mnChi l n k)
    [DecidableRel (cayleyCycleGraph n I).Adj] :
    cayleyEig χ n I = cayleyEig (Spectrum.mnChi l) n I ∧
    Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
      (cayleyEig χ n I : ℝ) := by
  have hEq : cayleyEig χ n I = cayleyEig (Spectrum.mnChi l) n I :=
    Finset.sum_congr rfl fun k hk => by rw [hχ k hk]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact (cayleyCycleGraph_hasEigenvalue_of_partition hl hI).2.1

/-- **Uniform Table 1 Cayley Graph Eigenvalue Realization (all `n ≥ 5`, `I ⊆ [2, n]`):**
for every `n ≥ 5` and every `I ⊆ Finset.Icc 2 n`, the normal Cayley graph `cayleyCycleGraph n I`
on `Equiv.Perm (Fin n)` is regular of degree `(cycleUnionFinset n I).card`, and all seven
closed-form Frobenius sums `cayleyEig chiB n I`, `cayleyEig chiA n I`, `cayleyEig chiT n I`,
`cayleyEig chiH n I`, `cayleyEig chiSgn n I`, `cayleyEig chiTc n I`, `cayleyEig chiHc n I`
equal their partition Murnaghan–Nakayama sums and are actual real eigenvalues of
`((cayleyCycleGraph n I).adjMatrix ℝ).toLin'`. -/
theorem cayleyCycleGraph_table1_eigenvalues (n : ℕ) (h5 : 5 ≤ n) (I : Finset ℕ)
    (hI : I ⊆ Finset.Icc 2 n) [DecidableRel (cayleyCycleGraph n I).Adj] :
    (cayleyCycleGraph n I).IsRegularOfDegree (cycleUnionFinset n I).card ∧
    (cayleyEig chiB n I = cayleyEig (Spectrum.mnChi [n - 1, 1]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiB n I : ℝ)) ∧
    (cayleyEig chiA n I = cayleyEig (Spectrum.mnChi [n - 3, 2, 1]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiA n I : ℝ)) ∧
    (cayleyEig chiT n I = cayleyEig (Spectrum.mnChi [n - 2, 2]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiT n I : ℝ)) ∧
    (cayleyEig chiH n I = cayleyEig (Spectrum.mnChi [n - 2, 1, 1]) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiH n I : ℝ)) ∧
    (cayleyEig chiSgn n I = cayleyEig (Spectrum.mnChi (List.replicate n 1)) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiSgn n I : ℝ)) ∧
    (cayleyEig chiTc n I =
        cayleyEig (Spectrum.mnChi (2 :: 2 :: List.replicate (n - 4) 1)) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiTc n I : ℝ)) ∧
    (cayleyEig chiHc n I =
        cayleyEig (Spectrum.mnChi (3 :: List.replicate (n - 3) 1)) n I ∧
      Module.End.HasEigenvalue ((cayleyCycleGraph n I).adjMatrix ℝ).toLin'
        (cayleyEig chiHc n I : ℝ)) := by
  have hreg := cayleyCycleGraph_isRegularOfDegree hI
  have hB : IsPartition n [n - 1, 1] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩
  have hA : IsPartition n [n - 3, 2, 1] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp; omega⟩
  have hT : IsPartition n [n - 2, 2] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega, by simp; omega⟩
  have hH : IsPartition n [n - 2, 1, 1] := ⟨by simp; omega, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp; omega⟩
  refine ⟨hreg,
    table1_eig_of_eq hB hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).1),
    table1_eig_of_eq hA hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).2.1),
    table1_eig_of_eq hT hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).2.2.1),
    table1_eig_of_eq hH hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).2.2.2.1),
    table1_eig_of_eq (isPartition_replicate_one n) hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).2.2.2.2.1),
    table1_eig_of_eq (isPartition_hook_2_2 (by omega)) hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).2.2.2.2.2.1),
    table1_eig_of_eq (isPartition_hook_3 (by omega)) hI (fun k hk =>
      (Table1Uniform.table1_all n h5 k (Finset.mem_Icc.mp (hI hk)).1 (Finset.mem_Icc.mp (hI hk)).2).2.2.2.2.2.2)⟩

end Table1Irreps

end CayleyGraphsSecondEigenvalue.MaxLeanProp9
