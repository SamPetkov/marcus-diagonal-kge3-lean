import Pillar1_EntropyLogConvexity
import Pillar2_ContractionPermanent
import BernsteinCertificates
import StrongModulusMarcus

/-!
# Axiom audit for the 54 theorems and eight additional lemmas

Check each dependency list against `propext`, `Classical.choice` and `Quot.sound`.
Explicit hypotheses remain in the signatures of the conditional results.
-/

open MarcusDiagonal

/-! ### Module 1: `Pillar1_EntropyLogConvexity` (7 theorems) -/
#print axioms MarcusDiagonal.pillar1_strictMono
#print axioms MarcusDiagonal.pillar1_deriv_strictMono
#print axioms MarcusDiagonal.pillar1_strictConvexOn
#print axioms MarcusDiagonal.pillar1_mono_add
#print axioms MarcusDiagonal.pillar1_strictMono_add
#print axioms MarcusDiagonal.pillar1_jensen_geomMean
#print axioms MarcusDiagonal.pillar1_tangent_lower_bound

/-! ### Module 2: `Pillar2_ContractionPermanent` (15 theorems) -/
#print axioms MarcusDiagonal.bessel_perm_submatrix_sum_le_one
#print axioms MarcusDiagonal.norm_perm_le_one_of_isContraction
#print axioms MarcusDiagonal.two_row_sum_identity
#print axioms MarcusDiagonal.two_row_sum_le
#print axioms MarcusDiagonal.laplace_two_row
#print axioms MarcusDiagonal.norm_perm_sq_le_two_row
#print axioms MarcusDiagonal.pillar2_contraction_perm_bound
#print axioms MarcusDiagonal.pillar2_gamma_k_bound
#print axioms MarcusDiagonal.pillar2_sharp_k3_sq
#print axioms MarcusDiagonal.pillar2_sharp_k3_contraction
#print axioms MarcusDiagonal.pillar2_k2_cauchy_schwarz
#print axioms MarcusDiagonal.pillar2_unified_bound
#print axioms MarcusDiagonal.twoBlockMatrix_permanent_eq
#print axioms MarcusDiagonal.pillar2_k2_two_block_perm
#print axioms MarcusDiagonal.holder_geomMean_sum

/-! ### Module 3: `BernsteinCertificates` (19 theorems) -/
#print axioms MarcusDiagonal.log_gt_series
#print axioms MarcusDiagonal.log_le_series_add_rem
#print axioms MarcusDiagonal.zhang_C2
#print axioms MarcusDiagonal.zhang_C3
#print axioms MarcusDiagonal.zhang_C4
#print axioms MarcusDiagonal.zhang_C12_exact_rational
#print axioms MarcusDiagonal.g_fn_lambda_gt
#print axioms MarcusDiagonal.zhang_C16
#print axioms MarcusDiagonal.zhang_C4_integrated
#print axioms MarcusDiagonal.endpoint_k4_pos
#print axioms MarcusDiagonal.endpoint_k5_pos
#print axioms MarcusDiagonal.endpoint_k6_pos
#print axioms MarcusDiagonal.endpoint_k3_pos
#print axioms MarcusDiagonal.scalar_gap_k4
#print axioms MarcusDiagonal.scalar_gap_k5
#print axioms MarcusDiagonal.scalar_gap_k6_inv_sqrt2
#print axioms MarcusDiagonal.scalar_gap_kge6
#print axioms MarcusDiagonal.scalar_gap_k3
#print axioms MarcusDiagonal.scalar_gap_all_kge3

/-! ### Module 4: `StrongModulusMarcus` (13 theorems + 8 key exported lemmas) -/
#print axioms MarcusDiagonal.exists_gram_factor
#print axioms MarcusDiagonal.posSemidef_perm_real_nonneg
#print axioms MarcusDiagonal.blockPermanentMatrix_posSemidef
#print axioms MarcusDiagonal.modulus_perm_ge_abs_perm
#print axioms MarcusDiagonal.zero_diag_reduction
#print axioms MarcusDiagonal.diag_normalize_block_diag
#print axioms MarcusDiagonal.exists_balance_params
#print axioms MarcusDiagonal.block_gaussian_lower_bound
#print axioms MarcusDiagonal.theoremB_normalized_strict_of_no_isolated
#print axioms MarcusDiagonal.theoremB_normalized_induction
#print axioms MarcusDiagonal.theoremB_strong_modulus_marcus
#print axioms MarcusDiagonal.theoremB_equality_iff
#print axioms MarcusDiagonal.perm_union_bound
#print axioms MarcusDiagonal.zhang_lemmaA1_mono
#print axioms MarcusDiagonal.zhang_lemmaA1_bounds
#print axioms MarcusDiagonal.zhang_lemma22_nonstrict
#print axioms MarcusDiagonal.zhang_lemma13_step2
#print axioms MarcusDiagonal.critic_lemma13_step3_nonstrict
#print axioms MarcusDiagonal.theoremC_normalized_strong_induction
#print axioms MarcusDiagonal.theoremC_k2_nonneg_blockperm
#print axioms MarcusDiagonal.theoremC_equality_iff
