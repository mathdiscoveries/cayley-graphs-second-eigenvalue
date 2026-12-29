/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/
module

public import CayleyGraphsSecondEigenvalue.Basic
public import CayleyGraphsSecondEigenvalue.Supplement
public import CayleyGraphsSecondEigenvalue.Spectrum
public import CayleyGraphsSecondEigenvalue.Table1Uniform
public import CayleyGraphsSecondEigenvalue.MaxLeanProp9

/-!
# Lean statements of the nine main results (`CayleyGraphsSecondEigenvalue.PaperMaxLean`)

Umbrella module uniting Theorems 1–7 and Corollary 8 (`Basic`, `Supplement`, `Spectrum`,
`Table1Uniform`) with the unconditional pure-kernel proof of Proposition 9 (`MaxLeanProp9`,
`CayleySpectrum`, `CauchyFrobenius`, `SymmetricGroupCharacters`) for the actual normal Cayley graph
`Cay(S_23, C(23, {19, 22, 23}))` on `Equiv.Perm (Fin 23)` and the uniform Table 1
irreducible-character and Cayley-eigenvalue realization for all `n ≥ 5` (`Table1Uniform`,
`MaxLeanProp9`). Only the global ranking for general `n` and `I` (reducing the second largest
eigenvalue to the candidate partitions) cites Li, Xia and Zhou (Theorems 4.6(c) and 6.3(b)).
-/

@[expose] public section

namespace CayleyGraphsSecondEigenvalue.PaperMaxLean

open CayleyGraphsSecondEigenvalue.MaxLeanProp9
open CayleyGraphsSecondEigenvalue.SymmetricGroupCharacters
open CayleyGraphsSecondEigenvalue.Spectrum

/-- **Proposition 9 (`prop:spectrum23`, unconditional):** For `n = 23` and `I = {19, 22, 23}`,
the normal Cayley graph `cayley23Graph = Cay(S_23, C(23, {19, 22, 23}))` on `Equiv.Perm (Fin 23)`
is regular of degree `2355785416891146240000`; its full complex spectrum is indexed by all valid
partitions `p` of `23` via `cayleyEig (mnChi p) 23 {19, 22, 23}`; its largest real eigenvalue is
its degree `2355785416891146240000` (multiplicity `1`, attained among all partitions of `23`
uniquely by `[23]`); its exact second largest real eigenvalue is `875 * 18! = 5602076992512000000`
(multiplicity `159623`, attained among all partitions of `23` by exactly the four partitions
`[1^23]`, `[21, 1, 1]`, `[3, 1^20]`, `[2, 2, 1^19]` in `Spectrum.tied23`); and its exact third
largest real eigenvalue is `384142422343680000` (multiplicity `(dim [20, 2, 1])^2`, attained
uniquely by `[20, 2, 1]`, with ratio `175/12`). -/
theorem paper_proposition_9 [DecidableRel cayley23Graph.Adj] :
    cayley23Graph.IsRegularOfDegree 2355785416891146240000 ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℂ).toLin' μ ↔
      ∃ p : List ℕ, IsPartition 23 p ∧
        (cayleyEig (mnChi p) 23 {19, 22, 23} : ℂ) = μ) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ ≤ 2355785416891146240000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' 2355785416891146240000 ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      2355785416891146240000) = 1 ∧
    (∀ p : List ℕ, IsPartition 23 p →
      (cayleyEig (mnChi p) 23 {19, 22, 23} = 2355785416891146240000 ↔ p = [23])) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ < 2355785416891146240000 → μ ≤ 875 * (Nat.factorial 18 : ℝ)) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' (875 * (Nat.factorial 18 : ℝ)) ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      (875 * (Nat.factorial 18 : ℝ))) = 159623 ∧
    (∀ p : List ℕ, IsPartition 23 p →
      (cayleyEig (mnChi p) 23 {19, 22, 23} = 875 * (Nat.factorial 18 : ℚ) ↔
        p ∈ Spectrum.tied23)) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' μ →
      μ < 875 * (Nat.factorial 18 : ℝ) → μ ≤ 384142422343680000) ∧
    Module.End.HasEigenvalue (cayley23Graph.adjMatrix ℝ).toLin' 384142422343680000 ∧
    Module.finrank ℝ (Module.End.eigenspace (cayley23Graph.adjMatrix ℝ).toLin'
      384142422343680000) = (Spectrum.dim [20, 2, 1]) ^ 2 ∧
    (∀ p : List ℕ, IsPartition 23 p → p ≠ [23] → p ∉ Spectrum.tied23 →
      (cayleyEig (mnChi p) 23 {19, 22, 23} = 384142422343680000 ↔ p = [20, 2, 1])) ∧
    (875 * (Nat.factorial 18 : ℝ)) / 384142422343680000 = 175 / 12 := by
  have hp9 := proposition_9_real
  have hspec := cayley23_spectrum_complex
  refine ⟨hp9.1, ?_, hp9.2.1, hp9.2.2.1, hp9.2.2.2.1, ?_, hp9.2.2.2.2.1, hp9.2.2.2.2.2.1,
    hp9.2.2.2.2.2.2.1, ?_, hp9.2.2.2.2.2.2.2.1, hp9.2.2.2.2.2.2.2.2.1,
    hp9.2.2.2.2.2.2.2.2.2.1, ?_, hp9.2.2.2.2.2.2.2.2.2.2⟩
  · intro μ
    rw [hspec.1 μ]
    exact ⟨fun ⟨p, hp, hμ⟩ => ⟨p, Spectrum.parts_valid p hp, hμ⟩,
      fun ⟨p, hp, hμ⟩ => ⟨p, mem_parts23_of_isPartition hp, hμ⟩⟩
  · intro p hp
    have hmem := mem_parts23_of_isPartition hp
    constructor
    · intro heq
      by_contra hne
      exact ne_of_lt (Spectrum.eig_lt_top p hmem hne) heq
    · rintro rfl
      exact Spectrum.eig_top.1
  · intro p hp
    exact Spectrum.eig_eq_second p (mem_parts23_of_isPartition hp)
  · intro p hp hne1 hne2
    exact (Spectrum.eig_third.1 p (mem_parts23_of_isPartition hp) hne1 hne2).2

end CayleyGraphsSecondEigenvalue.PaperMaxLean
