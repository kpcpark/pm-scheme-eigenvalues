import PMScheme

/-!
Axiom audit script for `PMScheme`.
Verifies that all 69 principal theorems across the 6 implementation modules and
the barrel summary depend exclusively on the standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- PMScheme.Base (18)
#print axioms PMScheme.A_op_isSymmetric
#print axioms PMScheme.W_le_zero_eq_span_ones
#print axioms PMScheme.permAction_indB
#print axioms PMScheme.A_op_comm_permAction
#print axioms PMScheme.L0_A_op_indB
#print axioms PMScheme.L0_A_op_W1
#print axioms PMScheme.L0_W1_ne_bot
#print axioms PMScheme.L0_finrank_W1
#print axioms PMScheme.A_op_mapsTo_W_le
#print axioms PMScheme.A_op_mapsTo_W_ge
#print axioms PMScheme.A_op_mapsTo_W_layer
#print axioms PMScheme.A_op_idPart
#print axioms PMScheme.L1_flip_gap_W1
#print axioms PMScheme.L1_flip_gap_Wge1
#print axioms PMScheme.L4_one_part_peeling_bilinear
#print axioms PMScheme.L4_flip_abs_bound
#print axioms PMScheme.L4_reduce_r1_ge_3_to_2
#print axioms PMScheme.L8_subset_avg_bilinear

-- PMScheme.SingleCycle (14)
#print axioms PMScheme.A_flip0_isSymmetric
#print axioms PMScheme.A_flip0_lower_bound
#print axioms PMScheme.A_op_singleCycle_eq_comp
#print axioms PMScheme.A_flip0_comm_A_sub0
#print axioms PMScheme.L6_singleCycle
#print axioms PMScheme.L6_alternating_layer
#print axioms PMScheme.A_flip0_mapsTo_W_le
#print axioms PMScheme.A_sub0_mapsTo_W_le_one
#print axioms PMScheme.L5_singleCycle_bounds
#print axioms PMScheme.L5_singleCycle_abs_Wge1
#print axioms PMScheme.L5_pieceA_n_sub_one_le_omegaW1
#print axioms PMScheme.L5_pieceA_n_sub_two_abs
#print axioms PMScheme.L5_n5_311_bound
#print axioms PMScheme.L5_n6_411_bounds

-- PMScheme.Localization (13)
#print axioms PMScheme.L7_master_localization
#print axioms PMScheme.omegaW2_2_eq
#print axioms PMScheme.omegaW2_11_eq
#print axioms PMScheme.L7_W2_eig_eq
#print axioms PMScheme.L7_W2_bounds
#print axioms PMScheme.L7_W3_eig_eq
#print axioms PMScheme.L7_W3_bounds
#print axioms PMScheme.L7_W3_n5_eig_eq
#print axioms PMScheme.L7_W3_n5_bounds
#print axioms PMScheme.L7_n5_221_bounds
#print axioms PMScheme.L7_n5_r1_eq_2_C5
#print axioms PMScheme.L7_n6_222_W2
#print axioms PMScheme.L7_n6_r1_eq_2_asymmetric

-- PMScheme.GarlandAndJohnson (10)
#print axioms PMScheme.L9_garland_step
#print axioms PMScheme.L9_P0_step
#print axioms PMScheme.L9_P0_two_top
#print axioms PMScheme.L9_cubic_decay
#print axioms PMScheme.L9_P0_eq_zero
#print axioms PMScheme.L10_flip_gap_W_ge_top
#print axioms PMScheme.L10_flip_W_layer_gap
#print axioms PMScheme.L10_flip_gap_W_ge_4
#print axioms PMScheme.L10_flip_gap_W_ge_3_n6
#print axioms PMScheme.L11_q00_bound

-- PMScheme.Conjecture61 (5)
#print axioms PMScheme.L2_preserving_flip_exists
#print axioms PMScheme.L3_laplacian_comparison
#print axioms PMScheme.valency_gt_four_flip
#print axioms PMScheme.theorem_T1_conjecture_6_1
#print axioms PMScheme.theorem_T1_flip_gap_exact

-- PMScheme.Conjecture13 & Barrel (9)
#print axioms PMScheme.C_bound_le_B_val
#print axioms PMScheme.cert_I1
#print axioms PMScheme.cert_I2
#print axioms PMScheme.cert_I3
#print axioms PMScheme.cert_I4_W2_abs_le_B
#print axioms PMScheme.cert_I5_W3_abs_le_B
#print axioms PMScheme.theorem_T2_sec6_abs_value
#print axioms PMScheme.theorem_T2_conjecture_1_3
#print axioms PMScheme.main_pm_scheme_summary
