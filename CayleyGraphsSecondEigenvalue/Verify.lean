/-
Copyright (c) 2026 Tyler B. Hughes. Released under the Apache 2.0 license.
Attribution: AI research agents built and directed by Tyler B. Hughes.
-/
module

import CayleyGraphsSecondEigenvalue

/-!
# Legacy Axiom Audit Entrypoint (`Basic`, `Supplement`, `Spectrum`: 116 theorems/lemmas)

Legacy axiom-printout file querying 116 public theorems and lemmas across the original
three modules (`Basic`, `Supplement`, and `Spectrum`; excluding public definitions and the
later representation-theory modules). For the current full eight-module theorem-and-lemma
audit (228 public theorems and lemmas across `PaperMaxLean`), see
`CayleyGraphsSecondEigenvalue/VerifyDraft4.lean`. Each axiom footprint printed below must
be a subset of `{propext, Classical.choice, Quot.sound}` (`allow_native_decide: false`).

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

#print axioms CayleyGraphsSecondEigenvalue.conjecture_4_1
#print axioms CayleyGraphsSecondEigenvalue.conjecture_4_1_identity
#print axioms CayleyGraphsSecondEigenvalue.F41_boundary
#print axioms CayleyGraphsSecondEigenvalue.F41_pos
#print axioms CayleyGraphsSecondEigenvalue.conjecture_4_1_singleton
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_false
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_integrality
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_differences
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_weighted_average
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_weak
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_tie_iff
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_tie_four_way
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_even_gap
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_even
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_lt
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_gt
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_classify_eq
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_counterexample_23
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_strict_le_21
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_unique_23
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_family
#print axioms CayleyGraphsSecondEigenvalue.familyN_strictMono
#print axioms CayleyGraphsSecondEigenvalue.conjecture_6_1_fails_infinitely_often
#print axioms CayleyGraphsSecondEigenvalue.F41_eq
#print axioms CayleyGraphsSecondEigenvalue.W_tie_int
#print axioms CayleyGraphsSecondEigenvalue.P_term
#print axioms CayleyGraphsSecondEigenvalue.V_noeven
#print axioms CayleyGraphsSecondEigenvalue.O_sub

-- Remaining public theorems and lemmas of `Basic.lean` in this legacy 116-declaration audit
-- (see `VerifyDraft4.lean` for the current 228-theorem/lemma audit across all eight modules).
#print axioms CayleyGraphsSecondEigenvalue.nz_facts
#print axioms CayleyGraphsSecondEigenvalue.cycleClassCard_eq
#print axioms CayleyGraphsSecondEigenvalue.cycleClassCard_pos
#print axioms CayleyGraphsSecondEigenvalue.factorial_four
#print axioms CayleyGraphsSecondEigenvalue.factorial_five
#print axioms CayleyGraphsSecondEigenvalue.cast_pred
#print axioms CayleyGraphsSecondEigenvalue.even_pred_of_odd
#print axioms CayleyGraphsSecondEigenvalue.cycleClassCard_pred
#print axioms CayleyGraphsSecondEigenvalue.cycleClassCard_self
#print axioms CayleyGraphsSecondEigenvalue.aux_F41_boundary
#print axioms CayleyGraphsSecondEigenvalue.aux_F41_pos
#print axioms CayleyGraphsSecondEigenvalue.aux_identity41
#print axioms CayleyGraphsSecondEigenvalue.aux_singleton41
#print axioms CayleyGraphsSecondEigenvalue.cycleClassCard_two
#print axioms CayleyGraphsSecondEigenvalue.mid_one_sub
#print axioms CayleyGraphsSecondEigenvalue.mid_H_sub_T
#print axioms CayleyGraphsSecondEigenvalue.two_one_sub
#print axioms CayleyGraphsSecondEigenvalue.two_T_sub_H
#print axioms CayleyGraphsSecondEigenvalue.term61
#print axioms CayleyGraphsSecondEigenvalue.bdry61
#print axioms CayleyGraphsSecondEigenvalue.sum_split61
#print axioms CayleyGraphsSecondEigenvalue.assemble61
#print axioms CayleyGraphsSecondEigenvalue.sum_filter_J
#print axioms CayleyGraphsSecondEigenvalue.delta_J
#print axioms CayleyGraphsSecondEigenvalue.aux_differences
#print axioms CayleyGraphsSecondEigenvalue.sum_int
#print axioms CayleyGraphsSecondEigenvalue.nat_of_int_nonneg
#print axioms CayleyGraphsSecondEigenvalue.cycleClassCard_int
#print axioms CayleyGraphsSecondEigenvalue.chiH_pos
#print axioms CayleyGraphsSecondEigenvalue.aux_integrality
#print axioms CayleyGraphsSecondEigenvalue.aux_weighted_average
#print axioms CayleyGraphsSecondEigenvalue.aux_weak
#print axioms CayleyGraphsSecondEigenvalue.noeven_two
#print axioms CayleyGraphsSecondEigenvalue.noeven_odd
#print axioms CayleyGraphsSecondEigenvalue.noeven_eigs
#print axioms CayleyGraphsSecondEigenvalue.sub_iff_noeven
#print axioms CayleyGraphsSecondEigenvalue.tie_of_S1
#print axioms CayleyGraphsSecondEigenvalue.aux_tie_iff
#print axioms CayleyGraphsSecondEigenvalue.aux_classify_even
#print axioms CayleyGraphsSecondEigenvalue.aux_classify_lt
#print axioms CayleyGraphsSecondEigenvalue.aux_classify_gt
#print axioms CayleyGraphsSecondEigenvalue.aux_even_gap
#print axioms CayleyGraphsSecondEigenvalue.eig23_sgn
#print axioms CayleyGraphsSecondEigenvalue.eig23_H
#print axioms CayleyGraphsSecondEigenvalue.eig23_Hc
#print axioms CayleyGraphsSecondEigenvalue.eig23_Tc
#print axioms CayleyGraphsSecondEigenvalue.aux_counterexample_23
#print axioms CayleyGraphsSecondEigenvalue.tieTerm_pos
#print axioms CayleyGraphsSecondEigenvalue.tail21
#print axioms CayleyGraphsSecondEigenvalue.tail23
#print axioms CayleyGraphsSecondEigenvalue.aux_strict_le_21
#print axioms CayleyGraphsSecondEigenvalue.aux_unique_23
#print axioms CayleyGraphsSecondEigenvalue.fact_ge
#print axioms CayleyGraphsSecondEigenvalue.familyN_facts
#print axioms CayleyGraphsSecondEigenvalue.aux_family

-- The supplement and the Murnaghan–Nakayama certificate
#print axioms CayleyGraphsSecondEigenvalue.Supplement.F41_two
#print axioms CayleyGraphsSecondEigenvalue.Supplement.F41_even
#print axioms CayleyGraphsSecondEigenvalue.Supplement.F41_odd
#print axioms CayleyGraphsSecondEigenvalue.Supplement.F41_three
#print axioms CayleyGraphsSecondEigenvalue.Supplement.conjecture_4_1_singleton_neg
#print axioms CayleyGraphsSecondEigenvalue.Supplement.conjecture_6_1_tie_zeros
#print axioms CayleyGraphsSecondEigenvalue.Supplement.conjecture_6_1_smallest_counterexample_23
#print axioms CayleyGraphsSecondEigenvalue.Supplement.admissible61_23_count
#print axioms CayleyGraphsSecondEigenvalue.Supplement.conjecture_6_1_unique_23_count
#print axioms CayleyGraphsSecondEigenvalue.Supplement.familyN_values
#print axioms CayleyGraphsSecondEigenvalue.Supplement.familyN_strictMono_even
#print axioms CayleyGraphsSecondEigenvalue.Supplement.conjecture_6_1_family_full
#print axioms CayleyGraphsSecondEigenvalue.Supplement.F41_closed_forms
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.table1_window
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.table1_window_nonvacuous
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.parts_valid
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.parts_chain
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.parts_nodup
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.parts_length
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.hook_exact
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.dim_sq_sum
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.eig_top
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.eig_lt_top
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.eig_le_second
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.eig_eq_second
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.tied23_facts
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.eig_third
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.tied23_closed_forms
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.spectrum23_certificate
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.parts_ground
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.dim_ground
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.mnCycle_ground
#print axioms CayleyGraphsSecondEigenvalue.Spectrum.mnCycle_mutant
