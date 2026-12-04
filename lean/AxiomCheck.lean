/-
  Axiom & zero-sorry audit script for all flagship theorems of DigitalPrimes.
  Run with `lake env lean AxiomCheck.lean`.
-/
import DigitalPrimes

#print axioms DigitalPrimes.bulk_additive_iff_witness
#print axioms DigitalPrimes.additive_bulk_structure
#print axioms DigitalPrimes.word_nonadditive_len_ge_two
#print axioms DigitalPrimes.word_nonadditive_len_one_ge_three
#print axioms DigitalPrimes.word_binary_len_one_additive_iff
#print axioms DigitalPrimes.coboundary_K01_K10
#print axioms DigitalPrimes.fourCorner_product_identity
#print axioms DigitalPrimes.fourCorner_highBlock_truncation
#print axioms DigitalPrimes.fourCorner_affine_twist_cancellation
#print axioms DigitalPrimes.fourCorner_highBlock_twist_vanishes
#print axioms DigitalPrimes.perm_exists_exceedance
#print axioms DigitalPrimes.perm_exists_spread_ge_two
#print axioms DigitalPrimes.shiftL_common_translation
#print axioms DigitalPrimes.shiftL_id
#print axioms DigitalPrimes.permutation_filter_degree_bound
#print axioms DigitalPrimes.fixed_band_separation
#print axioms DigitalPrimes.lemma51_recurrence
#print axioms DigitalPrimes.quadPolar_explicit
#print axioms DigitalPrimes.quadPolar_symm
#print axioms DigitalPrimes.quadPolar_alternating
#print axioms DigitalPrimes.scaledDigitVar_sum_zero
#print axioms DigitalPrimes.scaledDigitVar_sq_sum
#print axioms DigitalPrimes.selberg_squared_majorant
#print axioms DigitalPrimes.missing_digit_threshold_q19
#print axioms DigitalPrimes.missing_digit_threshold_q18_fails
#print axioms DigitalPrimes.l1_obstruction_det_eq_neg54
#print axioms DigitalPrimes.vaughan_identity_exact
#print axioms DigitalPrimes.mobius_identity_exact
#print axioms DigitalPrimes.vaughan_lambda_typeII_bound
#print axioms DigitalPrimes.crossChar_reciprocal_shift_identity
