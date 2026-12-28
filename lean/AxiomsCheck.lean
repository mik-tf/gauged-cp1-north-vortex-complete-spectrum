import GaugedCp1Spectrum

/-!
# Axiom Audit for GaugedCp1Spectrum

Confirms that 44 selected declarations in GaugedCp1Spectrum (across
OrderedField, PartnerChannel, ScalarChannels, and SpectralGapAssembly)
depend ONLY on the standard Lean 4 kernel axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms GaugedCp1Spectrum.add_zero
#print axioms GaugedCp1Spectrum.add_right_neg
#print axioms GaugedCp1Spectrum.mul_one
#print axioms GaugedCp1Spectrum.right_distrib
#print axioms GaugedCp1Spectrum.mul_zero
#print axioms GaugedCp1Spectrum.zero_mul
#print axioms GaugedCp1Spectrum.neg_neg
#print axioms GaugedCp1Spectrum.neg_add
#print axioms GaugedCp1Spectrum.sub_self
#print axioms GaugedCp1Spectrum.neg_mul
#print axioms GaugedCp1Spectrum.mul_neg
#print axioms GaugedCp1Spectrum.div_self
#print axioms GaugedCp1Spectrum.mul_div_cancel
#print axioms GaugedCp1Spectrum.div_mul_cancel
#print axioms GaugedCp1Spectrum.add_le_add
#print axioms GaugedCp1Spectrum.lt_trans
#print axioms GaugedCp1Spectrum.sq_nonneg
#print axioms GaugedCp1Spectrum.sq_pos_of_ne_zero
#print axioms GaugedCp1Spectrum.zero_lt_one
#print axioms GaugedCp1Spectrum.inv_pos
#print axioms GaugedCp1Spectrum.div_pos
#print axioms GaugedCp1Spectrum.ofNatF_pos
#print axioms GaugedCp1Spectrum.rat_lt_rat

#print axioms GaugedCp1Spectrum.partner_diff_nonpos_id
#print axioms GaugedCp1Spectrum.partner_diff_pos_id
#print axioms GaugedCp1Spectrum.partner_diff_nonpos_nonneg
#print axioms GaugedCp1Spectrum.partner_diff_pos_ge_sq
#print axioms GaugedCp1Spectrum.partner_all_k_diff_nonneg
#print axioms GaugedCp1Spectrum.bogomolny_integrand_identity
#print axioms GaugedCp1Spectrum.partner_all_k_integrand_pos
#print axioms GaugedCp1Spectrum.vt_counterexample_lt_three_quarters

#print axioms GaugedCp1Spectrum.completing_square_two_mul_le
#print axioms GaugedCp1Spectrum.scalar_nonzero_k_coercive
#print axioms GaugedCp1Spectrum.codim1_inner_moment_lt_one
#print axioms GaugedCp1Spectrum.exp_four_thirds_taylor_gt_seven_halves
#print axioms GaugedCp1Spectrum.F_taubes_u_two_sevenths
#print axioms GaugedCp1Spectrum.F_taubes_u_antitone
#print axioms GaugedCp1Spectrum.codim1_outer_moment_lt_one
#print axioms GaugedCp1Spectrum.codim1_shifted_form_pos

#print axioms GaugedCp1Spectrum.certified_rational_enclosures
#print axioms GaugedCp1Spectrum.concavity_tail_deriv_pos
#print axioms GaugedCp1Spectrum.scalar_k0_bracket_and_gap
#print axioms GaugedCp1Spectrum.gauged_cp1_all_channel_assembly
#print axioms GaugedCp1Spectrum.consistency_witness_nonempty
