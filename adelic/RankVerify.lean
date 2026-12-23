module

import RankReal

open FloorProduct

#print Rank.test
#print Rank.finiteMap
#print Rank.realMap
#print Rank.ProjectionEstimates
#print Rank.RealProjection

-- RankColumns.lean
#check FloorProduct.Rank.degree_mono
#print axioms FloorProduct.Rank.degree_mono
#check FloorProduct.Rank.degree_add
#print axioms FloorProduct.Rank.degree_add
#check FloorProduct.Rank.le_degree
#print axioms FloorProduct.Rank.le_degree
#check FloorProduct.Rank.term_mem
#print axioms FloorProduct.Rank.term_mem
#check FloorProduct.Rank.mixed_mem
#print axioms FloorProduct.Rank.mixed_mem
#check FloorProduct.Rank.piece_le
#print axioms FloorProduct.Rank.piece_le
#check FloorProduct.Rank.piece_shift
#print axioms FloorProduct.Rank.piece_shift
#check FloorProduct.Rank.powers_cast
#print axioms FloorProduct.Rank.powers_cast
#check FloorProduct.Rank.cleared_ratio
#print axioms FloorProduct.Rank.cleared_ratio
#check FloorProduct.Rank.cleared_first
#print axioms FloorProduct.Rank.cleared_first

-- RankTest.lean
#check FloorProduct.Rank.monomial_germ
#print axioms FloorProduct.Rank.monomial_germ
#check FloorProduct.Rank.ordinary_germ
#print axioms FloorProduct.Rank.ordinary_germ
#check FloorProduct.Rank.first_mem
#print axioms FloorProduct.Rank.first_mem
#check FloorProduct.Rank.same_real
#print axioms FloorProduct.Rank.same_real
#check FloorProduct.Rank.same_finite
#print axioms FloorProduct.Rank.same_finite

-- RankGrowth.lean
#check FloorProduct.Rank.count_zero
#print axioms FloorProduct.Rank.count_zero
#check FloorProduct.Rank.count_nonneg
#print axioms FloorProduct.Rank.count_nonneg
#check FloorProduct.Rank.count_pos
#print axioms FloorProduct.Rank.count_pos
#check FloorProduct.Rank.shell_count
#print axioms FloorProduct.Rank.shell_count
#check FloorProduct.Rank.shell_bound
#print axioms FloorProduct.Rank.shell_bound
#check FloorProduct.Rank.sum_shift
#print axioms FloorProduct.Rank.sum_shift
#check FloorProduct.Rank.sum_shift_bounds
#print axioms FloorProduct.Rank.sum_shift_bounds
#check FloorProduct.Rank.stride_pos
#print axioms FloorProduct.Rank.stride_pos
#check FloorProduct.Rank.count_lower
#print axioms FloorProduct.Rank.count_lower
#check FloorProduct.Rank.relative_error
#print axioms FloorProduct.Rank.relative_error
#check FloorProduct.Rank.stride_top
#print axioms FloorProduct.Rank.stride_top

-- RankPieces.lean
#check FloorProduct.Rank.dim_test
#print axioms FloorProduct.Rank.dim_test
#check FloorProduct.Rank.low_test
#print axioms FloorProduct.Rank.low_test
#check FloorProduct.Rank.high_test
#print axioms FloorProduct.Rank.high_test
#check FloorProduct.Rank.top_bound
#print axioms FloorProduct.Rank.top_bound

-- RankComparison.lean
#check FloorProduct.Rank.shifts_bounds
#print axioms FloorProduct.Rank.shifts_bounds
#check FloorProduct.Rank.sum_shifts
#print axioms FloorProduct.Rank.sum_shifts
#check FloorProduct.Rank.dimension_bounds
#print axioms FloorProduct.Rank.dimension_bounds
#check FloorProduct.Rank.excess_bounds
#print axioms FloorProduct.Rank.excess_bounds
#check FloorProduct.Rank.rank_estimates
#print axioms FloorProduct.Rank.rank_estimates

-- RankTriangle.lean
#check FloorProduct.Rank.leading
#print axioms FloorProduct.Rank.leading
#check FloorProduct.Rank.first_expand
#print axioms FloorProduct.Rank.first_expand
#check FloorProduct.Rank.span_rows
#print axioms FloorProduct.Rank.span_rows

-- RankProjection.lean
#check FloorProduct.Rank.finite_dimension
#print axioms FloorProduct.Rank.finite_dimension
#check FloorProduct.Rank.low_card
#print axioms FloorProduct.Rank.low_card
#check FloorProduct.Rank.low_surjects
#print axioms FloorProduct.Rank.low_surjects
#check FloorProduct.Rank.real_dimension
#print axioms FloorProduct.Rank.real_dimension

-- RankBounds.lean
#check FloorProduct.Rank.sum_count
#print axioms FloorProduct.Rank.sum_count
#check FloorProduct.Rank.finite_of_kernel
#print axioms FloorProduct.Rank.finite_of_kernel
#check FloorProduct.Rank.real_of_kernel
#print axioms FloorProduct.Rank.real_of_kernel
#check FloorProduct.Rank.of_projections
#print axioms FloorProduct.Rank.of_projections
#check FloorProduct.Rank.projection_bound
#print axioms FloorProduct.Rank.projection_bound

-- RankFree.lean
#check FloorProduct.Rank.fromList_zero
#print axioms FloorProduct.Rank.fromList_zero
#check FloorProduct.Rank.eval_mono
#print axioms FloorProduct.Rank.eval_mono
#check FloorProduct.Rank.finite_kernel
#print axioms FloorProduct.Rank.finite_kernel
#check FloorProduct.Rank.kernel_eq_bot
#print axioms FloorProduct.Rank.kernel_eq_bot
#check FloorProduct.Rank.free_ranks
#print axioms FloorProduct.Rank.free_ranks
#check FloorProduct.Rank.free_bound
#print axioms FloorProduct.Rank.free_bound

-- RankConcrete.lean
#check FloorProduct.finite_of_projections
#print axioms FloorProduct.finite_of_projections

-- RankPivot.lean
#check FloorProduct.Rank.orthogonality
#print axioms FloorProduct.Rank.orthogonality
#check FloorProduct.Rank.pivot_sum
#print axioms FloorProduct.Rank.pivot_sum
#check FloorProduct.Rank.primitive_injective
#print axioms FloorProduct.Rank.primitive_injective
#check FloorProduct.Rank.complementary_zero
#print axioms FloorProduct.Rank.complementary_zero
#check FloorProduct.Rank.primitive_divides
#print axioms FloorProduct.Rank.primitive_divides

-- RankDegree.lean
#check FloorProduct.Rank.arc_leading
#print axioms FloorProduct.Rank.arc_leading
#check FloorProduct.Rank.arc_degree
#print axioms FloorProduct.Rank.arc_degree
#check FloorProduct.Rank.degree_support
#print axioms FloorProduct.Rank.degree_support
#check FloorProduct.Rank.degree_list
#print axioms FloorProduct.Rank.degree_list
#check FloorProduct.Rank.multiple_mem
#print axioms FloorProduct.Rank.multiple_mem

-- RankElimination.lean
#check FloorProduct.Rank.mem_flag
#print axioms FloorProduct.Rank.mem_flag
#check FloorProduct.Rank.finite_kernel_bound
#print axioms FloorProduct.Rank.finite_kernel_bound

-- RankGcd.lean
#check FloorProduct.Rank.mem_available
#print axioms FloorProduct.Rank.mem_available
#check FloorProduct.Rank.degree_of_dvd
#print axioms FloorProduct.Rank.degree_of_dvd
#check FloorProduct.Rank.top_column
#print axioms FloorProduct.Rank.top_column
#check FloorProduct.Rank.delete_divisor
#print axioms FloorProduct.Rank.delete_divisor
#check FloorProduct.Rank.pivot_factors
#print axioms FloorProduct.Rank.pivot_factors

-- RankFinite.lean
#check FloorProduct.Rank.finite_projection
#print axioms FloorProduct.Rank.finite_projection

-- RankJet.lean
#check FloorProduct.Rank.projections
#print axioms FloorProduct.Rank.projections
#check FloorProduct.finite_of_real_projection
#print axioms FloorProduct.finite_of_real_projection

-- RankDouble.lean
#check FloorProduct.Rank.double_bound
#print axioms FloorProduct.Rank.double_bound

-- RankIdeal.lean
#check FloorProduct.Rank.deg_mul
#print axioms FloorProduct.Rank.deg_mul
#check FloorProduct.Rank.deg_le_of_dvd
#print axioms FloorProduct.Rank.deg_le_of_dvd
#check FloorProduct.Rank.mem_cut
#print axioms FloorProduct.Rank.mem_cut
#check FloorProduct.Rank.cut_span
#print axioms FloorProduct.Rank.cut_span
#check FloorProduct.Rank.dim_cut
#print axioms FloorProduct.Rank.dim_cut

-- RankIdealBound.lean
#check FloorProduct.Rank.ideal_bound
#print axioms FloorProduct.Rank.ideal_bound

-- RankCleared.lean
#check FloorProduct.Rank.cleared_array
#print axioms FloorProduct.Rank.cleared_array

-- RankLifts.lean
#check FloorProduct.Rank.cofactor_lift
#print axioms FloorProduct.Rank.cofactor_lift
#check FloorProduct.Rank.lift_factors
#print axioms FloorProduct.Rank.lift_factors

-- RankShift.lean
#check FloorProduct.Rank.undo_centre
#print axioms FloorProduct.Rank.undo_centre
#check FloorProduct.Rank.undo_mono
#print axioms FloorProduct.Rank.undo_mono
#check FloorProduct.Rank.arc_centre
#print axioms FloorProduct.Rank.arc_centre
#check FloorProduct.Rank.centred_coeff
#print axioms FloorProduct.Rank.centred_coeff
#check FloorProduct.Rank.centre_degree
#print axioms FloorProduct.Rank.centre_degree
#check FloorProduct.Rank.jet_ne
#print axioms FloorProduct.Rank.jet_ne
#check FloorProduct.Rank.jet_mul_ne
#print axioms FloorProduct.Rank.jet_mul_ne

-- RankJetFlag.lean
#check FloorProduct.Rank.mem_before
#print axioms FloorProduct.Rank.mem_before
#check FloorProduct.Rank.parts_le
#print axioms FloorProduct.Rank.parts_le
#check FloorProduct.Rank.lift_into_part
#print axioms FloorProduct.Rank.lift_into_part
#check FloorProduct.Rank.image_dim
#print axioms FloorProduct.Rank.image_dim

-- RankJetEval.lean
#check FloorProduct.Rank.evaluate_X
#print axioms FloorProduct.Rank.evaluate_X
#check FloorProduct.Rank.evaluate_C
#print axioms FloorProduct.Rank.evaluate_C
#check FloorProduct.Rank.jet_eval
#print axioms FloorProduct.Rank.jet_eval
#check FloorProduct.Rank.Zstar_first
#print axioms FloorProduct.Rank.Zstar_first
#check FloorProduct.Rank.jets_kernel
#print axioms FloorProduct.Rank.jets_kernel

-- RankTransport.lean
#check FloorProduct.Rank.orthogonal_eval
#print axioms FloorProduct.Rank.orthogonal_eval
#check FloorProduct.Rank.transform_rows
#print axioms FloorProduct.Rank.transform_rows
#check FloorProduct.Rank.transform_eval
#print axioms FloorProduct.Rank.transform_eval
#check FloorProduct.Rank.kills_kernel
#print axioms FloorProduct.Rank.kills_kernel

-- RankJetAggregate.lean
#check FloorProduct.Rank.part_bound
#print axioms FloorProduct.Rank.part_bound
#check FloorProduct.Rank.all_parts
#print axioms FloorProduct.Rank.all_parts

-- RankOptimal.lean
#check FloorProduct.Rank.optimal_pivot
#print axioms FloorProduct.Rank.optimal_pivot

-- RankReal.lean
#check FloorProduct.Rank.real_projection
#print axioms FloorProduct.Rank.real_projection
#check FloorProduct.Rank.estimates
#print axioms FloorProduct.Rank.estimates
#check FloorProduct.Rank.block_bound
#print axioms FloorProduct.Rank.block_bound
#check FloorProduct.finite_estimates
#print axioms FloorProduct.finite_estimates
